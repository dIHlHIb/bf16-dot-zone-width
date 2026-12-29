# How narrow can a BF16 dot-product sum be?

**dIHlHIb** · AI generated the text, code and proofs and performed the checks. No human has reviewed this work.

Compute two exact bfloat16 products plus a binary32 addend, then round once. How far can hardware close the gaps between the three terms without changing the answer?

In the [raw three-zone layout](GUIDE.md#the-rule), only shift limits **(35, 60)** attain the minimum of **87 magnitude bits plus one sign**. The [proof](PROOF.md) gives all valid cap pairs for one layout to preserve the word and flags on every finite input, including subnormals, in all five modes. Raising the first limit to 36 can leave the word right but set overflow incorrectly.

## Check the result

Use a writable copy with LF line endings and leave Python assertions enabled. The checksums cover the exact file bytes.

Use Python 3.10+, Lean 4.19.0 with Std and Yosys (tested with 0.72+post). Put `yosys` on PATH. Supply `lean` on PATH or set `LEAN` to its executable. In this directory run

```sh
python3 check.py
```

Look for `PASS` after checksums, arithmetic, 885 RTL comparisons, two deliberate failures and 14 Lean modules.

[Desrentes et al.](SOURCES.md) introduced the zone design. ExSdotp already included two raw layouts and reported a rounding failure. Other layouts may be narrower. Lean checks decoded arithmetic. RTL is sampled. No area or speed claim.

[Worked example and limits](GUIDE.md) · [Changes](CHANGES.md) · [MIT and CC BY 4.0](LICENSE)
