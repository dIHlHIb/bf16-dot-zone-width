# A worked example and the width calculation

## A borrow that changes the rounded word

Consider the following hexadecimal inputs to a single rounding of ab + cd + e. Each output shows the binary32 word followed by the flag mask, both in hexadecimal. Here 01 means inexact.

| a | b | c | d | e | Correct nearest-even | First cap one place short |
|---|---|---|---|---|---|---|
| 0001 | 7f00 | a6e0 | 26e0 | 8dc00000 | 3c800000 / 01 | 3c7fffff / 01 |

The first product is the least BF16 subnormal times 2¹²⁷, giving X = 2⁻⁶. The other product and the addend subtract 73·2⁻¹⁰⁴ in total. The spacing immediately below X is 2⁻³⁰. The exact answer therefore rounds to X, with inexact set.

A common hardware technique is to remove empty columns before adding the three terms. Here the two smaller terms have the same nominal exponent, 101 positions below the first. Reducing that separation to 34 multiplies their combined correction by 2⁶⁷. The correction now amounts to **73/128 of the step below X**, beyond the midpoint. With 35 positions it is 73/256 of that step. A subtractive borrow moved the leading one down. Budgeting for 24 significant bits before that move can lose the next rounding bit.

## The rule

Use unnormalized products with two integer positions. Give the addend a leading zero so it has the same binary point. Sort the three signed terms by descending nominal exponent. Let u and v be the two consecutive nonnegative exponent gaps. Keep the first term fixed. Place the second and third terms the following distances to its right, measuring both from the first term.

    c = min(u, A)
    t = min(c + v, B)

Add all three as signed integers, restore the physical exponent of the zone containing the leading bit and round once. The [proof](PROOF.md) defines the positions and recovery exactly. For nonnegative integer caps A ≤ B the following conditions are **necessary and sufficient for one layout to give the correct binary32 word and flags on every finite input in all five modes**.

    A ≥ 35
    B ≥ min(A, 254) + 25
    B ≥ min(A, 370) + 9.

The common coefficient has 25 positions. Two positions above the leading slot absorb carries. The contiguous magnitude span is B+27. Its unique minimum uses **A=35 and B=60**. Increasing A alone to 36 at the same B breaks correctness. The second term can then move one place closer to the third, reversing the sign of a tiny correction. In one witness only the overflow flag reveals the error.

At the minimum, exponent recovery needs just one conditional adjustment. In the 87-bit magnitude, if bits 86 through 25 are all zero and u+v exceeds 60, use the physical exponent of the last term. Otherwise use the first. The [decoder proof](Decode.lean) explains why the middle exponent never needs a separate correction.

## What is being counted?

| Raw layout | A | B | Magnitude positions | Result |
|---|---:|---:|---:|---|
| Uniform w=32, one round position per zone | 34 | 67 | 102 | Fails above |
| Same with one extra position at each internal boundary | 35 | 69 | 104 | Sufficient |
| Uniform w=33, one round position per zone | 35 | 69 | 105 | Sufficient |
| Asymmetric caps, no low padding | 35 | 60 | 87 | Minimum in this model |

The first three rows include their layout padding. For example a raw product uses 16 coefficient bits and a raw addend uses 25 including the spare high bit. Widening both to 32 by appending zeros and including the unused terminal round position adds eight physically redundant low columns. **The change from 104 to 87 removes eight padding positions and nine from the useful span.** Synthesis may already remove padding. The earlier extended row has a useful span of 96. No area, energy or frequency reduction follows from these counts.

The model fixes raw exponent keys, two constant caps, contiguous lossless placement of each coefficient, one signed sum with two carry positions, and the stated leading-bit recovery. It has no separate residual or cancellation signals. The compressed numeric sum may differ from the exact sum. The guarantee concerns the rounded value and flags. Other encodings, normalized inputs, separate product accumulation, additional predicates and multiple additions are outside the minimum. For example a normalized implementation can change the width again.

## What the replay covers

The [single command in the README](README.md) verifies [SHA256SUMS](SHA256SUMS), runs arithmetic and RTL checks and rebuilds the proofs. Run it from a writable copy with assertions enabled. A missing tool, changed file, failed test or proof error stops the run with a nonzero exit code.

* [check.py](check.py) forms a direct integer sum and a separate compressed sum using zone boundaries and prefix minima. The two paths share a rounding routine. Explicit expected outputs check the four printed witnesses, exact cancellation, both tininess thresholds and all 32 input sign patterns for each of two zero-product cases in all five modes.
* The script classifies all 128,778 pairs with 0 ≤ A ≤ B ≤ 506, the largest possible nominal exponent gap. For every pair violating an inequality it runs the corresponding witness. That gives 17,150, 5,800 and 900 failures respectively, including all 1,890 alternatives to (35,60) through B=60. Separately, 28,280 mode comparisons sample seven sufficient layouts.
* [zone87.sv](zone87.sv) is a combinational example with no pipeline or handshake. [test_rtl.py](test_rtl.py) uses Yosys to compare 885 results, counting 520 finite tests, 45 explicit zero or special cases and the 320 zero-product comparisons above. The counts include repeated inputs. Two more runs deliberately set A to 34 and 36 with B fixed at 60. The first changes the nearest word. The second changes only the overflow flag. Both predicted failures must be observed. Tested with Yosys 0.72+post, ce77108c5.
* [The verifier](verify.py) builds all 14 Lean modules from source, one worker at a time, with warnings as errors. It checks four axiom reports against `propext`, `Classical.choice` and `Quot.sound`. It uses a fresh local `.check-*` directory and removes its objects and the empty directory on success.

[Reversal.lean](Reversal.lean) proves `Zones.criterion` and `Zones.minimum`. [Inputs.lean](Inputs.lean) describes decoded factors, including either product sign, in any sorted order. [Bounds.lean](Bounds.lean) defines the scaled sum, recovery rule and signed thresholds. [Suffices.lean](Suffices.lean) joins the two cases. [Decode.lean](Decode.lean) proves `simple_correct`. Lean proves threshold comparisons on decoded inputs. The [written proof](PROOF.md) connects those comparisons to words and flags. The raw-bit decoder and RTL have simulation evidence only.

## Modes and flags

Modes 0 through 4 are nearest ties even, toward zero, down, up and nearest ties away. The five flags, most significant first, are invalid, divide-by-zero, overflow, underflow and inexact. The example follows the [published ExSdotp study's operation policy](https://github.com/dIHlHIb/exsdotp-directed-rounding/blob/main/REPRODUCE.md). It keeps the sign of unanimous zero terms. Other exact zeros are negative only when rounding down. A signaling NaN or a zero times infinity raises invalid. A quiet NaN takes precedence over an otherwise invalid pair of opposite infinities. Without a NaN those opposite infinities raise invalid. NaN results are canonical. Remaining infinities preserve their sign. Nonfinite handling is separate from the theorem.

## Credit and limits

[Earlier work and the exact interpretation of the zone formulas](SOURCES.md) give the source locations and the differences from prior designs. The uniform layout is a stated reading of published equations. We have not tested the authors' implementation. The public ExSdotp code includes both raw w=32 layouts, including the extra-column workaround, and its documentation reports a failure for the first. The first three inputs in [check.py](check.py) witness entire ranges of rejected caps. The fourth is a reused regression. We claim no priority for individual vectors, realignment, exact fused dot products or verification in Lean. The contribution here is the necessary and sufficient condition on the two caps, the minimum and the simplified recovery rule.
