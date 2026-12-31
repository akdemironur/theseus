# Can you fix this PyTorch rounding error in the last function?

Change any line in `bf16`. Add as many lines as you like. Keep its caller and signature fixed. Can you round these two doubles correctly to bfloat16?

| Binary64 input | Float passed to the helper | Old BF16 | Required BF16 |
| --- | --- | --- | --- |
| `0x3ff0100000000000` | `0x3f808000` | `0x3f80` | `0x3f80` |
| `0x3ff0100000000001` | `0x3f808000` | `0x3f80` | `0x3f81` |

The first double is exactly halfway between 1 and the next bfloat16. Ties go to even. The second is the next double above it. Both reach the helper with identical bits.

## Run it

From the Theseus checkout, after `lake build`, use Python 3 and Clang 22 on LP64.

```sh
python3 examples/bfloat/check.py
```

Pass a new directory name as an optional argument to keep the generated C++ compilation database, JSON inputs and two proof bundles. The script computes the expected results using integer arithmetic and checks the original and corrected paths natively. Theseus imports [the reduced C++ program](convert.cpp) and generates both proofs from the two labels.

```text
repairability impossible empty-kernel
both calls observed 0x3f808000
requirements minimum_information empty-kernel
minimum extra bits 1
```

Under the [scalar edit contract](../../docs/Repairability.md), no body of `bf16` that depends only on its argument can meet both requirements. The certificate covers arbitrary body lengths. The second proof gives an exact one-bit minimum for these two cases when the original float is kept and a separate fixed-width message may accompany it.

## How PyTorch saved the bit

[PyTorch PR #204075](https://github.com/pytorch/pytorch/pull/204075) changed the earlier conversion to **round to odd**. The midpoint stays `0x3f808000`. Its successor becomes `0x3f808001`. The unchanged final helper can now distinguish the inputs. Changing the encoder makes it possible to keep the same 32-bit interface.

The example isolates the finite CPU path in the old [type conversion](https://github.com/pytorch/pytorch/blob/c1aec0bbeb84ca90ac5739c6452771787bee4959/torch/headeronly/util/TypeCast.h#L74-L86) and [BFloat16 helper](https://github.com/pytorch/pytorch/blob/c1aec0bbeb84ca90ac5739c6452771787bee4959/torch/headeronly/util/BFloat16.h#L100-L137). It makes the implicit float conversion explicit, exposes bit patterns, omits NaN handling and widens the final result to `int`. The [native comparison](native.cpp) uses the patched [CPU rounding body](https://github.com/pytorch/pytorch/blob/642748a888d9034acb357bb7b68f105c96a5b20f/torch/headeronly/util/floating_point_utils.h#L33-L53) under the [PyTorch license](LICENSE.pytorch). The proofs concern this reduction and the supplied labels. Equivalence to the entire library and general correctness of the upstream patch are outside their scope.
