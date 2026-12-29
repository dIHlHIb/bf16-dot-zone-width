"""Compare Yosys evaluations to an exact fixed-point sum. AI-written, no human review."""
from random import Random
from pathlib import Path
from shutil import which
from subprocess import run
import re
from check import MODES, CASES, raw, fixed, round32, zero_vectors


def cases():
    for s, _, _ in CASES:
        yield raw(s)
    for s in (
        "9a00 1a00 0000 0000 00800000", "9a00 1980 0000 0000 00800000",
        "7f7f 7f7f ff7f 7f7f 00000001", "0001 0001 8001 0001 00000000",
        "7f7f 7f7f 7f7f 7f7f 7f7fffff", "0001 0001 0000 0000 00000000",
        "8001 0001 0000 0000 00000000", "0001 0001 0000 0000 80000001",
        "3f80 3f80 bf80 3f80 7f7fffff", "3f80 3f80 bf80 3f80 00800001",
        "3f80 3f80 0001 0001 bf800000", "3f80 3f80 0001 0001 bf7fffff",
        "3f80 3f80 8001 0001 bf7fffff", "3f80 3f80 8001 0001 3f800001",
        "3f80 3f80 3380 3f80 00000000", "3f80 3f80 b300 3f80 00000000",
        "ff7f 7f7f 8001 0001 80000001", "2180 1280 2180 1280 00000001",
        "0080 0080 0080 0080 00000001", "0001 3f80 8001 3f80 00000001"):
        yield raw(s)
    rng = Random(35060)
    for i in range(80):
        a,b,c,d = [rng.getrandbits(1)<<15 | rng.randrange(0x7f80) for _ in range(4)]
        e = (rng.getrandbits(1)<<31) | rng.randrange(0x7f800000)
        if i % 4 == 1:
            c,d = a^0x8000,b
        if i % 4 == 2:
            e = rng.choice([1,0x80000001,0x00800000,0x7f7fffff])
        yield a,b,c,d,e


# These expected outputs use the explicit special-case convention in GUIDE.md.
SPECIAL = [
    ("0000 0000 0000 0000 00000000",0,0),
    ("8000 0000 8000 0000 80000000",0x80000000,0),
    ("7f80 0000 7fc0 3f80 7fc00000",0x7fc00000,16),
    ("7f80 bf80 7f80 3f80 7fc00000",0x7fc00000,0),
    ("7f80 bf80 7f80 3f80 00000000",0x7fc00000,16),
    ("ff80 3f80 0000 3f80 00000000",0xff800000,0),
    ("3f80 7f81 0000 3f80 00000000",0x7fc00000,16),
    ("0000 3f80 0000 3f80 7f800001",0x7fc00000,16),
    ("0000 3f80 0000 3f80 7f800000",0x7f800000,0),
]


def vectors():
    for w in cases():
        for i, mode in enumerate(MODES):
            yield w, i, round32(fixed(w),mode,w)
    for s,r,f in SPECIAL:
        for i in range(5):
            yield raw(s),i,(r,f)


def evaluate(tests, first=None):
    commands = ["read_verilog -sv zone87.sv"]
    if first is not None:
        commands.append(f"chparam -set FIRST_CAP {first} zone87")
    commands.extend(["prep -top zone87", "check -assert"])
    for (a,b,c,d,e),i,_ in tests:
        commands.append(f"eval -set a 16'h{a:x} -set b 16'h{b:x} -set c 16'h{c:x} "
                        f"-set d 16'h{d:x} -set e 32'h{e:x} -set mode {i} -show result")
    p = run(["yosys","-Q","-T","-s","-"], cwd=Path(__file__).parent, check=True,
            input="\n".join(commands)+"\n", capture_output=True,text=True)
    outs = re.findall(r"Eval result: \\result = 37'([01]{37})\.",p.stdout)
    if len(outs)!=len(tests):
        raise ValueError((len(outs),len(tests),p.stdout[-500:]))
    for row,bits in zip(tests,outs):
        got=int(bits[:-5],2),int(bits[-5:],2)
        if row[2]!=got:
            raise ValueError((row,got))


def main():
    if not which("yosys"):
        raise SystemExit("Put Yosys on PATH to check zone87.sv.")
    tests = list(vectors())
    zeros = list(zero_vectors())
    if (len(tests), len(zeros)) != (565, 320):
        raise ValueError("Unexpected number of RTL tests")
    evaluate(tests)
    evaluate(zeros)
    print(len(tests) + len(zeros), "RTL word and flag comparisons passed")
    for cap,case,error in [(34,0,(0x3c7fffff,1)),(36,1,(0x7f7fffff,5))]:
        text,_,mode = CASES[case]
        words = raw(text)
        if error == round32(fixed(words),mode,words):
            raise ValueError("Fault would be invisible")
        evaluate([(words,MODES.index(mode),error)],cap)
        print("Observed predicted error at first cap",cap)


if __name__ == "__main__":
    main()
