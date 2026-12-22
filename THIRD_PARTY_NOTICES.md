# Third-party notices

Theseus is licensed under the [Apache License 2.0](LICENSE). The following
components retain their respective licenses and copyright notices.

## Lean and proof libraries

The native executable uses the Lean runtime. The SDK includes compiled Lean
modules. The [Lake manifest](lake-manifest.json) identifies the source revisions
of the proof libraries.

| Component | Source | Notices and license |
| --- | --- | --- |
| Lean 4.37.1 | [lean4](https://github.com/leanprover/lean4/tree/v4.37.1) | [License](licenses/Lean.txt) and [bundled component notices](licenses/Lean-dependencies.txt) |
| Iris-Lean | [iris-lean](https://github.com/leanprover-community/iris-lean) | [Apache-2.0](licenses/iris.txt) |
| Batteries | [batteries](https://github.com/leanprover-community/batteries) | [Apache-2.0](licenses/batteries.txt) |
| Qq | [quote4](https://github.com/leanprover-community/quote4) | [Apache-2.0](licenses/Qq.txt) |

The Iris-Lean project provides the following notice.

> Iris-Lean — Copyright (c) 2022–2026 The Iris-Lean Contributors.
> Prior per-file copyright notices are preserved in this repository's git history (tag `copyright-notices`).

## C++ source distributions

The repository includes [ring-span-lite](https://github.com/martinmoene/ring-span-lite)
under the [Boost Software License 1.0](licenses/Boost-1.0.txt).
The original header carries the following notices.

> Copyright (c) 2015 Arthur O'Dwyer
>
> Copyright 2017-2019 by Martin Moene

The [Dart example](https://github.com/akdemironur/theseus/blob/master/examples/dart/SOURCES.md)
and its downloadable archive include five headers from the Dart SDK.
They retain their original notices,
[BSD license](https://github.com/akdemironur/theseus/blob/master/examples/dart/platform/LICENSE)
and [list of authors](https://github.com/akdemironur/theseus/blob/master/examples/dart/platform/AUTHORS).
