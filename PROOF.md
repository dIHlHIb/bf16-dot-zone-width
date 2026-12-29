# How far may the last two terms move?

AI derived and wrote this note. It has had no human review.

## Arithmetic model

Take two exact products of finite bfloat16 operands and one finite binary32 addend. Include subnormals in both formats. Apply any sign changes before summing. For a nonzero scalar let f be its fraction as an integer, F its exponent field, and h=max(1,F)−127. Its magnitude is (f + [F>0]·2ᵐ)·2^(h−m) for m=7 or 23. Use the **nominal** exponent E of the high position in a slot with two integer positions. A term is a signed integer q times 2^(E−24).

| Term | E | magnitude of q |
|---|---|---|
| product | h₁+h₂+1 | 512 times the product of the two integer significands |
| addend | h+1 | its integer significand |

For nonzero terms, 0 < |q| < 2²⁵. A product has −251 ≤ E ≤ 255. Unless E=−251 it has at least one normal factor, hence |q| ≥ 2¹⁶. If E≥130 then both factors are normal and |q| ≥ 2²³. An addend has −125 ≤ E ≤ 128 and |q| ≥ 2²³ unless E=−125. Zero terms go last with E=−251, including on ties. Keep original signs for the exact-zero rule.

Sort by decreasing E and call the terms X,Y,Z, with exponents H, H−u, H−u−v. Equal keys may be permuted. For integer caps 0 ≤ A ≤ B set

    c = min(u,A)          t = min(c+v,B)
    Y' = Y·2^(u−c)        Z' = Z·2^(u+v−t)
    S = X+Y+Z             T = X+Y'+Z'.

This is the prefix minimum of Desrentes et al. with the first position taken as origin. No bit of any shifted coefficient is discarded. Sum once. For T≠0 restore the exponent by this rule, in order.

1. If |T| < 2^(H+1−B) use T·2^(t−u−v).
2. Otherwise if |T| < 2^(H+2−A) use T·2^(c−u).
3. Otherwise use T.

Call this value R, taking R=0 at T=0. These tests are the leading-one zone decoder with 2,1,0 carry columns. More explicitly, a leading-one index counted from 0 at weight 2^(H+2) enters the second zone at A+1 and the third at B+2. The two thresholds coincide with those comparisons, including equality on the upper side. When zones merge the corresponding shifts back are equal. This definition allows even extremely small caps for the lower bound. It does not require the zones to be wide enough to isolate each term.

The model reserves the slot down to H−B−24 even when a format limit prevents using that last position. Retaining columns H+2 through H−B−24 costs B+27 magnitude positions, plus a sign in two's complement. Three magnitudes each below 2^(H+1) fit. This count fixes the raw common slot, two upper carry columns, lossless positioning and contiguous sum. It excludes exponent logic, multipliers, sorting, restoration and rounding.

## Theorem

Fix the caps. The following two conditions are equivalent.

1. For every finite input and every one of the five modes, rounding R gives the word and flags of rounding S.
2. All three inequalities hold.

       A ≥ 35,     B ≥ min(A,254)+25,     B ≥ min(A,370)+9.

Thus the unique least-span pair is (35,60), with 87 magnitude positions. Indeed A≥35 forces B≥60, and at B=60 the second inequality forces A≤35. Both ends of the reserved span matter at the optimum. Two products of 1.9921875 and 1.9921875 and an addend of 1.5 have H=1 and reach column H+2. With those products and an addend of (1+2⁻²³)·2⁻⁶⁰, the addend is 60 positions below H with an odd coefficient. For a uniform design with one extra position to the right of each w-bit zone, A=w+2 and B=2w+3, the smallest w is 33. The three identical zones also retain an unused final zero position, giving 105 magnitude positions at w=33. The result concerns the specified raw shift and recovery rule. Side information or recoding can change the answer.

### What must be preserved

Compare S and R with every signed decision boundary, preserving equality as well as order. These include zero, all finite binary32 values, the virtual next magnitude 2¹²⁸, the midpoints of consecutive magnitudes through that endpoint and the extra tininess thresholds below. Agreement suffices for nearest ties even, nearest ties away, toward zero, down and up. Equalities detect exactness, and on overflow set inexact even for an exact unbounded value. Overflow tests whether rounding with unbounded exponent would exceed the largest finite magnitude. For inward rounding this happens at 2¹²⁸, for outward just above max finite and for nearest at the last midpoint. Values above the virtual endpoint always overflow. Signed zero for a nonzero input follows the sign. At exact zero keep a unanimous sign of three zeros and otherwise use minus only for rounding down.

The underflow flag requires inexactness and tininess after rounding to 24 bits with unrestricted exponent. Write N=2⁻¹²⁶ and D=2⁻¹⁴⁹. Below N the last unbounded step is D/2. An inward result is tiny below N, an outward result at or below N−D/2, and a nearest result below N−D/4. At the last midpoint both nearest modes go to N. The stored subnormal is rounded from the original magnitude. No second rounding enters the test.

Every boundary has magnitude ≤2¹²⁸ and is on the 2⁻¹⁵¹ grid. At magnitude ≥2^j it is also on the 2^(j−24) grid, for integer j. Indeed a normal binade has spacing 2^(j−23) at its base, and a midpoint halves it. Below the normal range use the absolute grid for j≤−127. At a power of two the finer grid strictly below it introduces no exception.

For the machine proof multiply all values by 2²⁷⁵. The slot exponent becomes n=E+251, and a term becomes q·2ⁿ. The three boundary facts above become the conditions in `Fence` in [Bounds.lean](Bounds.lean), with absolute cap 2⁴⁰³ and grid step 2¹²⁴. The proof compares against every integer meeting those conditions, a superset of the required boundaries. Exponents in the Lean threshold tests saturate at zero. A strict magnitude test below a positive fraction of one scaled unit is equivalent to a test below one for integer magnitudes. Both shift-back divisions are exact even for bad caps. Every summand in the packed integer is a multiple of 2^(H+251−t), and 0 ≤ u−c ≤ u+v−t ≤ H+251−t. The last inequality uses H−u−v ≥ −251.

For [`Product` in Inputs.lean](Inputs.lean), a nonzero product uses its two decoded factors, each with index i=h+126 and integer significand a. A zero product has already been assigned n=q=0. Choose i=j=a=b=0 in that case, even if one raw factor was nonzero. This represents the same zero term and satisfies n=i+j. The signed-zero rule uses the original signs separately.

We repeatedly use a simple observation. If a prefix P and each nearby boundary lie on a grid of step Q, perturbing P by less than Q only needs the sign of the perturbation, including zero. For a boundary off that grid it suffices that both perturbed magnitudes stay strictly larger than its magnitude on the same side of zero.

### A large first gap, u ≥ 35

Then c≥35. Both tails Y+Z and Y'+Z' have magnitude strictly below 2^(H+2−35)=Q=2^(H−33). Since H≥−251+35, X is nonzero and |X|≥2^(H−24). Hence both sums have the sign of X and magnitude greater than 2^(H−25), above both recovery thresholds. If H≥130, |X|≥2^(H−1), so both are beyond 2¹²⁸. Otherwise X is on the Q grid. If H=−125 every boundary is on it. In the remaining cases |X|≥2^(H−8), so both magnitudes exceed 2^(H−9), where every boundary is on the Q grid.

It remains to preserve the sign of the tail for H≤129. A common shift preserves it. If the last gap shrinks, the new gap is B−c. Zero Z is harmless. For nonzero Z a shortened gap implies v>0. Then H−u>−251, so Y cannot be zero. The following cases exhaust the placements.

* If either lower term is the addend then H−u≥−125. Thus u≤254 and B−c≥25. Even after shifting, the last term has magnitude strictly below the smallest possible nonzero middle magnitude, 2^(H−c−24) in shifted coordinates. The same dominance held before shifting.
* If both are products then X is the addend, H≤128 and u+v≤379. For A≥370 the last gap cannot shrink because B≥379. Otherwise B−c≥9. A positive original gap implies H−u>−251, hence the middle magnitude is at least 2^(H−u−8). Again it dominates before and after the change.

### A small first gap, u ≤ 34

Here c=u. If t=u+v the sums and exponents are identical. Otherwise t=B, H≥−251+B+1 and only Z moves. The prefix P=X+Y lies on the Q=2^(H−58) grid. Each version of the last term is strictly smaller in magnitude than 2^(H+1−B) ≤ Q/2. If P=0, the third-zone test recovers Z exactly, including zero. Otherwise the packed magnitude exceeds Q/2, so the last zone is never selected and R=T. Both sums have the same sign and Z keeps its sign.

For H=−125 all boundaries are on this Q grid. Otherwise |X|≥2^(H−8). For u≤9, a nonzero prefix is a multiple of 2^(H−33). For u≥10, |Y|<2^(H−9), so |P|>2^(H−9). Thus both perturbed magnitudes exceed 2^(H−34). Boundaries there are on the Q grid. This completes sufficiency, including cancellation, arbitrary ties in the sort and the exact-zero case.

### A single exponent correction

If u≤A there is no shift of Y to undo, and the possible shift of Z is max(0,u+v−B). If u>A and A≥35, the large-gap bound puts the leading bit above both zone thresholds. In either case only the third-zone comparison can require correction. At (35,60) its threshold is 2^(H−59), exactly 2²⁵ in units of the bottom packed column 2^(H−84). If the magnitude is smaller and u+v>60, changing the exponent of this column to H−u−v−24 restores the last term. This is the rule of [Decode.lean](Decode.lean) and the example RTL.

### Three obstructions

Use the following inputs as raw BF16 words a,b,c,d and a binary32 word e. There is no product negation control. Each row witnesses an entire range of bad caps, with the preceding inequalities assumed.

| failed condition | a | b | c | d | e | mode |
|---|---|---|---|---|---|---|
| first | 0001 | 7f00 | a6e0 | 26e0 | 8dc00000 | nearest even |
| second | 5f80 | 5f80 | 18c0 | 18c0 | 80000001 | toward zero |
| third | 8001 | 0500 | 00c0 | 00c0 | 7f000000 | up |

1. X=2⁻⁶ at H=2. The two negatives have equal nominal exponent −99, with total magnitude (49/16+3/2)·2⁻¹⁰⁰=(73/16)·2⁻¹⁰⁰. This is strictly below 2⁻³¹, half a step to the predecessor of X. The first shift multiplies that magnitude by 2^(101−A) when A≤34. Even at 34 it exceeds 2⁻³¹. Restoring a positive packed result can only reduce it. A nonpositive one also misses X.
2. X=2¹²⁸ at H=129, Y=−2⁻¹⁴⁹ and Z=(9/4)·2⁻¹⁵⁶ give gaps 254,30. The exact tail is negative. If B<c+25 the compressed gap is at most 24. The positive product then outweighs Y since at gap 24 the ratio is 9/8. Neither decoder threshold is reached (c≥35). Toward zero both answers are maximum finite but **only the compressed one overflows**.
3. X=2¹²⁷ at H=128. Y=−2⁻²⁵⁰ has nominal exponent −242 and Z=(9/4)·2⁻²⁵² has nominal exponent −251. The gaps are 370,9. The negative tail becomes positive at every shortened last gap, since the ratio of the positive to negative magnitudes rises from 9/16 to at least 9/8. Again c≥35. Upward rounding changes the word.

The obstruction for the first cap is a borrow across a power of two. The other two are reversals of a signed correction. Ignoring flags would remove the stated second witness at u=254.


The entries below are hexadecimal. Mask 01 denotes inexact and 05 denotes overflow together with inexact.

| Caps A,B | Test | Exact word / flags | Compressed word / flags |
|---|---|---|---|
| 34,67 | first | 3c800000 / 01 | 3c7fffff / 01 |
| 35,59 | second | 7f7fffff / 01 | 7f7fffff / 05 |
| 370,378 | third | 7f000000 / 01 | 7f000001 / 01 |

The second and third examples deliberately straddle a decision boundary with a correction far smaller than one unit in the last place. Their effect is independent of any estimate of average roundoff.
