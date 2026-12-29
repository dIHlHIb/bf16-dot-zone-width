"""Replay the BF16 zone theorem, arithmetic and RTL. AI-written, no human review."""
from itertools import product
from random import Random
import subprocess
import sys
from time import monotonic

sys.dont_write_bytecode = True
import verify

# Scale by 2^275, so even the low padding positions are integral.
UNIT = 275
MODES = ("RNE", "RTZ", "RDN", "RUP", "RMM")
CASES = (
    ("0001 7f00 a6e0 26e0 8dc00000", (34, 67), "RNE"),
    ("5f80 5f80 18c0 18c0 80000001", (35, 59), "RTZ"),
    ("8001 0500 00c0 00c0 7f000000", (370, 378), "RUP"),
    ("0001 7f00 a97f 297f 92ffffff", (34, 67), "RNE"),
)


def decode(w, m):
    assert 0 <= w < 1 << (m+9)
    e = w >> m & 255
    assert e < 255
    n = w % (1 << m) + (bool(e) << m)
    return (-n if w >> (m+8) else n), max(1, e) - 127


def terms(words):
    (a, i), (b, j), (c, k), (d, l) = [decode(w, 7) for w in words[:4]]
    e, m = decode(words[4], 23)
    ts = [(i+j+1, (a*b) << 9), (k+l+1, (c*d) << 9), (m+1, e)]
    return sorted(((h if q else -251, q) for h, q in ts),
                  key=lambda x: (x[0], x[1] != 0), reverse=True)


def fixed(words):
    # Direct lattice sum. Keep factor units separate, no slot conversion.
    d = [decode(w, 7) for w in words[:4]]
    a, e = decode(words[4], 23)
    s = a << (UNIT + e - 23)
    for (a, e), (b, f) in (d[:2], d[2:]):
        s += (a*b) << (UNIT + e + f - 14)
    return s


def zones(ts, A, B):
    # Literal zone placement and leading-one selection via prefix minima.
    assert 0 <= A <= B
    width = B + 27
    anchor = []
    total = 0
    for (e, q), col in zip(ts, (2, A+2, B+2)):
        anchor.append(min(e+col, anchor[-1]) if anchor else e+col)
        distance = anchor[-1] - e
        total += q << (width-distance-25)
    if total == 0:
        return 0
    lz = width - abs(total).bit_length()
    assert lz >= 0
    h = anchor[2 if lz >= B+2 else 1 if lz >= A+1 else 0]
    power = UNIT + h - width + 1
    if power < 0:
        assert total % (1 << -power) == 0
        return total >> -power
    return total << power


def round32(s, mode, words):
    if not s:
        a, b, c, d, e = words
        signs = ((a ^ b) >> 15, (c ^ d) >> 15, e >> 31)
        zero_ab = (a & 0x7fff) == 0 or (b & 0x7fff) == 0
        zero_cd = (c & 0x7fff) == 0 or (d & 0x7fff) == 0
        if zero_ab and zero_cd and (e & 0x7fffffff) == 0 and len(set(signs)) == 1:
            return signs[0] << 31, 0
        return int(mode == "RDN") << 31, 0
    neg = s < 0
    sign = int(neg) << 31
    v = abs(s)
    away = (mode == "RDN" and neg) or (mode == "RUP" and not neg)
    nearest = mode in ("RMM", "RNE")
    top = v.bit_length() - 1
    scale = max(top-23, UNIT-149)
    step = 1 << scale
    q, r = divmod(v, step)
    if (away and r) or (nearest and
            (2*r > step or (2*r == step and (mode == "RMM" or q % 2)))):
        q += 1
    encoded = q + ((scale - (UNIT-149)) << 23)
    if encoded >= 0x7f800000:
        return sign | (0x7f800000 if nearest or away else 0x7f7fffff), 5
    n, half = 1 << (UNIT-126), 1 << (UNIT-150)
    tiny = v <= n-half if away else v < n-(half//2 if nearest else 0)
    return sign | encoded, (3 if tiny else 1) if r else 0


def safe(A, B):
    return A >= 35 and B >= max(min(A, 254)+25, min(A, 370)+9)


def raw(s):
    return tuple(int(x, 16) for x in s.split())


def show(r):
    return "%08x/%02x" % r


def zero_vectors():
    # Generate signs separately from the word decoder. Cover both operand
    # orders of zero times a nonzero factor as well as five zero words.
    for a, b, c, d, e in product(range(2), repeat=5):
        signs = a << 15, b << 15, c << 15, d << 15, e << 31
        same = (a != b) == (c != d) == e
        for magnitudes in [(0, 0, 0, 0, 0), (0, 0x3f80, 0x3f80, 0, 0)]:
            w = tuple(s | m for s, m in zip(signs, magnitudes))
            for i in range(5):
                negative = e if same else int(i == 2)
                yield w, i, (negative << 31, 0)


def boundaries():
    for w, i, expected in zero_vectors():
        assert fixed(w) == zones(terms(w), 35, 60) == 0
        assert round32(0, MODES[i], w) == expected, (w, MODES[i])
    # Exact cancellation and the two after-rounding tininess boundaries.
    # Each listed result is independent of the common rounding routine.
    for text, outputs in [
        ("3f80 3f80 bf80 3f80 80000000",
         "00000000/00 00000000/00 80000000/00 00000000/00 00000000/00"),
        ("9a00 1a00 0000 0000 00800000",
         "00800000/03 007fffff/03 007fffff/03 00800000/03 00800000/03"),
        ("9a00 1980 0000 0000 00800000",
         "00800000/01 007fffff/03 007fffff/03 00800000/01 00800000/01"),
    ]:
        w = raw(text)
        for s in (fixed(w), zones(terms(w), 35, 60)):
            assert [show(round32(s, m, w)) for m in MODES] == outputs.split(), text
    print("Zero signs, cancellation and tininess thresholds passed")


def witnesses():
    expected = [("3c800000/01", "3c7fffff/01"),
                ("7f7fffff/01", "7f7fffff/05"),
                ("7f000000/01", "7f000001/01"),
                ("3c800000/01", "3c7fffff/01")]
    controls = []
    for (s, caps, mode), outputs in zip(CASES, expected, strict=True):
        w = raw(s)
        ts = terms(w)
        r = round32(fixed(w), mode, w)
        bad = round32(zones(ts, *caps), mode, w)
        assert (show(r), show(bad)) == outputs
        controls.append((w, ts, mode, r))
        print(s, mode, caps, show(r), "vs", show(bad))
        for ok in ((35, 60), (35, 69), (254, 279), (370, 379)):
            assert all(round32(zones(ts, *ok), m, w) == round32(fixed(w), m, w) for m in MODES)
    # 506 is the largest physical separation of two nominal exponents.
    # Pick a witness solely from the violated inequality.
    failures = [0, 0, 0]
    for B in range(507):
        for A in range(B + 1):
            if safe(A, B):
                assert B > 60 or (A, B) == (35, 60)
                continue
            i = 0 if A < 35 else 1 if B < min(A, 254) + 25 else 2
            w, ts, m, r = controls[i]
            assert round32(zones(ts, A, B), m, w) != r, (A, B, i)
            failures[i] += 1
    assert failures == [17150, 5800, 900]
    print("rejected layouts per obstruction", *failures)


def sample():
    # Include exact cancellations, adjacent gaps and the tininess boundary.
    rng = Random(779)
    cases = [raw(s) for s, _, _ in CASES]
    cases += [raw(s) for s in (
        "9a00 1a00 0000 0000 00800000", "9a00 1980 0000 0000 00800000",
        "7f7f 7f7f ff7f 7f7f 00000001", "0001 0001 8001 0001 00000000")]
    for i in range(800):
        a,b,c,d = [rng.getrandbits(1)<<15 | rng.randrange(0x7f80) for _ in range(4)]
        e = (rng.getrandbits(1)<<31) | rng.randrange(0x7f800000)
        if i % 4 == 0:
            c,d = a^0x8000,b
        if i % 4 == 1:
            e = rng.choice([1,0x80000001,0x00800000,0x7f7fffff])
        cases.append((a,b,c,d,e))
    count = 0
    for w in cases:
        ts = terms(w)
        s = fixed(w)
        for A,B in ((35,60),(35,69),(36,61),(250,275),(260,279),(300,309),(370,379)):
            t = zones(ts, A, B)
            for m in MODES:
                assert round32(t, m, w) == round32(s, m, w), (w,A,B,m)
                count += 1
    assert count == 28280
    print("finite comparisons", count)


if __name__ == "__main__":
    start = monotonic()
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify.sources()
    boundaries()
    witnesses()
    sample()
    sys.stdout.flush()
    subprocess.run([sys.executable, "-B", "test_rtl.py"], cwd=verify.ROOT, check=True)
    verify.proofs()
    print(f"PASS  bf16-dot-zone-width  {monotonic() - start:.2f} s")
