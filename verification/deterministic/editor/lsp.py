"""Small synchronous stdio client for the Lean version pinned by this project."""
import json
import os
import signal
import subprocess
from time import monotonic_ns


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


class Server:
    def __init__(self, command, cwd, env, log):
        self.count = self.serial = 0
        self.notifications = []
        self.child = subprocess.Popen(command, cwd=cwd, env=env, start_new_session=True,
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log)

    def send(self, **fields):
        data = json.dumps({"jsonrpc": "2.0", **fields}, ensure_ascii=False).encode()
        ensure(len(data) <= 2**22, "oversized request")
        self.child.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        self.child.stdin.flush()

    def receive(self):
        self.count += 1
        ensure(self.count <= 4096, "message limit")
        size = None
        for _ in range(10):
            line = self.child.stdout.readline(1025)
            ensure(line.endswith(b"\r\n") and len(line) <= 1024, "malformed header or EOF")
            if line == b"\r\n":
                break
            key, value = line.split(b":", 1)
            if key.lower() == b"content-length":
                ensure(size is None, "duplicate length")
                size = int(value)
        else:
            raise ValueError("header limit")
        ensure(size and 0 < size <= 2**22, "bad response size")
        obj = json.loads(self.child.stdout.read(size))
        ensure(obj["jsonrpc"] == "2.0", "unexpected RPC protocol")
        return obj

    def ask(self, rpc_name, **params):
        self.serial += 1
        self.send(id=self.serial, method=rpc_name, params=params)
        while True:
            packet = self.receive()
            if "method" in packet:
                if "id" in packet:
                    self.send(id=packet["id"], error={"code": -32601, "message": "unsupported"})
                else:
                    self.notifications.append(packet)
                continue
            ensure(packet["id"] == self.serial and "result" in packet and "error" not in packet,
                   f"{rpc_name} failed {str(packet)[:500]}")
            return packet["result"]

    def start(self, work):
        info = self.ask("initialize", processId=os.getpid(), rootUri=work.as_uri(),
                        capabilities={"lean": {"incrementalDiagnosticSupport": False},
                                      "textDocument": {"publishDiagnostics": {"versionSupport": True}}},
                        initializationOptions={"hasWidgets": True})
        self.send(method="initialized", params={})
        return info

    def close(self):
        self.ask("shutdown")
        self.send(method="exit", params={})
        self.child.stdin.close()
        ensure(self.child.wait(timeout=12) == 0, "unsuccessful shutdown")

    def abort(self):
        if self.child.poll() is None:
            os.killpg(self.child.pid, signal.SIGTERM)
            try:
                self.child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(self.child.pid, signal.SIGKILL)
                self.child.wait(timeout=3)

    def observe(self, uri, version, payload, hover, goal, session):
        """One in-flight version. Never reconnect a replaced worker or resubmit a request."""
        doc = {"uri": uri}
        request = dict(doc, version=version)
        start = monotonic_ns()
        if version == 1:
            self.send(method="textDocument/didOpen",
                      params={"dependencyBuildMode": "never",
                              "textDocument": dict(request, languageId="lean4", text=payload)})
        else:
            self.send(method="textDocument/didChange",
                      params={"textDocument": request, "contentChanges": payload})
        ack = self.ask("textDocument/waitForDiagnostics", **request)
        ready = monotonic_ns()
        pubs, progress = [], []
        for data in self.notifications:
            args = data.get("params", {})
            if data["method"] == "textDocument/publishDiagnostics":
                # Closing an earlier document can asynchronously clear its own diagnostics.
                if args["uri"] == uri or args["diagnostics"]:
                    pubs.append(args)
            elif data["method"] == "$/lean/fileProgress" and args["textDocument"]["uri"] == uri:
                progress.append(args)
        self.notifications.clear()
        symbol = self.ask("textDocument/hover", textDocument=doc, position=hover)
        query = dict(textDocument=doc, position=goal)
        if session is None:
            session = self.ask("$/lean/rpc/connect", **doc)["sessionId"]
        # An RPC on the original session must work after the edit. Keep no remote refs.
        result = self.ask("$/lean/rpc/call", **query, sessionId=session,
                          method="Lean.Widget.getInteractiveGoals", params=query)
        goals = self.ask("$/lean/plainGoal", **query) if goal != hover else None
        return session, dict(wait=request, reply=ack, publications=pubs, progress=progress,
                             symbol=symbol, hover=hover, position=goal, goals=goals,
                             interactiveGoalCount=len(result["goals"]) if result else 0,
                             connected=version == 1, waitedNs=ready-start, queryNs=monotonic_ns()-ready)
