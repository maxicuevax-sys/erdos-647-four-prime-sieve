"""Optional comparison. Fetch two pinned public Lean sources as text only."""
from collections import Counter
from pathlib import Path
from re import MULTILINE, findall, search
from urllib.request import urlopen
from sieve import Q, PRIMES, sieve

BASE = "https://raw.githubusercontent.com/fjordmindlabs/math/cafed67b9b71e29a39f3dc231531ff23d6225084/erdos647-sparse/Erdos647Sparse/"


def source(name):
    with urlopen(BASE + name, timeout=25) as response:
        return response.read().decode("utf-8")


def baseline():
    pairs = {int(i): (int(a), int(b)) for i, a, b in findall(
        r"\|\s*(\d+)\s*=>\s*\((\d+),\s*(\d+)\)",
        source("Rung4Checker.lean").split("def pairAt", 1)[1].split("| _", 1)[0])}
    mask = int(search(r"def mask27k : Nat := (0x[0-9a-fA-F]+)",
                      source("Masks13.lean")).group(1), 16)
    if set(pairs) != set(range(41)) or mask.bit_length() > 41*667:
        raise ValueError("Unexpected layout")
    data = Path(__file__).with_name("Mask647.lean").read_text(encoding="utf-8")
    if (f"def pairs : List (Nat × Nat) := {[pairs[i] for i in range(41)]}" not in data.splitlines()
            or int(search(r"def mask : Nat := (0x[0-9a-fA-F]+)\s*$", data, MULTILINE).group(1), 16) != mask):
        raise ValueError("Lean inputs differ from the pinned sources")
    rows = {pairs[i//667] + (i%667//29, i%29)
            for i in range(41*667) if mask >> i & 1}
    old = {r for r in range(Q) if tuple(r % p for p in PRIMES) in rows}
    if len(old) != 4431 or len(rows) != len(old):
        raise ValueError("Unexpected baseline")
    return old


if __name__ == "__main__":
    old = baseline()
    live, rules = sieve()
    if not live < old or len(live) != 4374:
        raise ValueError("Comparison failed")
    shifts = Counter()
    print("n_mod_Q,s,h,d")
    for r in sorted(old-live):
        s,h,d,_,_ = next(rule for rule in rules if (r-rule[0]) % rule[1] == 0)
        shifts[s] += 1
        print(r,s,h,d,sep=",")
    print("Removed:", len(old-live), "by shift:", sorted(shifts.items()))
