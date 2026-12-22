# Dart VM source files

The five headers in `platform/` come from
[the Dart SDK before the fix](https://github.com/dart-lang/sdk/tree/eb5906ef0147badf04839f47343d4c82772882cc/runtime/platform).
The example builds a small C++ caller of [`Utils::IsPowerOfTwo`](platform/utils.h#L32)
on x86-64 Linux. It does not build the Dart VM.

[Dart's correction](https://github.com/dart-lang/sdk/commit/e174a4c18e170bd4b58e4894e14be493066a805c)
also changed the unit test for zero. Of the five headers, only
[`utils.h`](https://github.com/dart-lang/sdk/blob/e174a4c18e170bd4b58e4894e14be493066a805c/runtime/platform/utils.h#L31-L34)
changed. To compare your version, run `sha256sum platform/utils.h`.

| Revision | SHA-256 of `platform/utils.h` |
| --- | --- |
| Before | `cded136d84de4dd89854ca50e217d34ff06ef36301fcb050ba6a5b7f2e1e740d` |
| After | `1c5b53ba87a32470ea189aed12dfc481fafe13ba879442236c5452c0a7a9b1b3` |

Dart's [license](platform/LICENSE) and [author list](platform/AUTHORS)
come from the [revision that moved them into the SDK tree](https://github.com/dart-lang/sdk/commit/ffa9d874c4bf123646467eab8844f51bb77fc7e4).
