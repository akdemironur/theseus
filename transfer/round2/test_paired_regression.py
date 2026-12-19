"""Diagnostic controls only. Run next to paired_regression.py."""
import unittest
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import paired_regression as R


class Paired(unittest.TestCase):
    def test_reductions(self):
        for key, (draw, answer, loc) in R.CASES.items():
            baseline = R.render("paired", R.Draw(*draw))
            self.assertEqual(answer, 1 + draw[3] % 9)
            self.assertIn(draw[1], (0, 1))
            short = R.minimum(draw, answer)
            rows = [(baseline, loc), (short, "6:28")]
            if key in R.SMALL:
                smaller, point = R.SMALL[key]
                self.assertEqual(smaller[:3], draw[:3])
                self.assertLess(sum(smaller), sum(draw))
                self.assertEqual(smaller[3:], [answer-1, 0])
                rows.append((R.render("paired", R.Draw(*smaller)), point))
            else:
                self.assertFalse(any(draw))
            for src, pos in rows:
                line, column = [int(n) for n in pos.split(":")]
                selected = src.splitlines()[line-1]
                self.assertIn(".unfunded()", selected[:column-1])
                self.assertTrue(selected[column-1:].endswith(".current();"))
                self.assertTrue(selected[column-1:].startswith(("a.", "chosen")))
                self.assertIn(f".submit({answer});", src)
            self.assertLess(len(short.splitlines()), len(baseline.splitlines()))
            with self.assertRaisesRegex(ValueError, "unfunded"):
                R.minimum(draw, answer+1)

    def test_diagnostics(self):
        loc = "PairedStream27.cpp:6:28"
        err = "error: unsolved goals\ncase «" + loc + "»\n"
        expr = 'atLoc := "' + loc + '" } "_ZNK9BandLatch7currentEv"'
        old = err + "⊢ Local book.provider.ledger program\n" + expr
        wrong = ("error: 'change' tactic failed, pattern\n  5 = 6\nis not definitionally equal to target\n"
                 "  Framework.Automatic.Local resources.provider.ledger program\n" + expr)
        repaired = err + "⊢ 5 = 6\n"
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            for name, status, text in (("Caller", "unresolved obligation", old),
                                       ("Wrong", "unexpected control outcome", wrong),
                                       ("Wrong", "matched control", repaired)):
                row = dict(status=status, residuals=int(text != wrong), stage="proof")

                def verify(message, item=row):
                    (folder / "proof.log").write_text(message)
                    R.diagnosis(name, item, folder, loc, 5, text == repaired)
                verify(text)
                changed = (text.replace("5 = 6", "5 = 7") if name == "Wrong" else text.replace("Local", "Run"))
                for invalid in (text + "\nerror: other", text.replace(loc, "moved"), changed):
                    with self.assertRaises(ValueError):
                        verify(invalid)
                for invalid in (dict(stage="audit"), dict(status="pass"), dict(residuals=3)):
                    with self.assertRaises(ValueError):
                        verify(text, dict(row, **invalid))


if __name__ == "__main__":
    unittest.main()
