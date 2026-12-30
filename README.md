# Erdős–Selfridge #647 · A four-prime sieve

**Maximiliano Cuevas** · [Read the three-page note](note.pdf) · [Problem statement](https://www.erdosproblems.com/647)

**Partial result.** If an integer $n>24$ satisfies $m+\tau(m)\le n+2$ for every positive $m<n$, then $360360\mid n$ and $n\bmod 215441$ belongs to [this list of 4,374 residues](survivors.csv). The list uses **n itself**, before any division by 360360.

This removes [57 of the 4,431 entries](removed.csv) in the four-prime filter of [Eero Tölö, Fjordmind Labs](https://github.com/fjordmindlabs/math/tree/cafed67b9b71e29a39f3dc231531ff23d6225084/erdos647-sparse). It leaves the existence question open. The improvement concerns that specific list. We make no priority claim and do not extend the range of numerical searches.

## How the test works

Write $n-s=du$. If $u$ does not divide $d$, the divisors of $d$ and those same divisors multiplied by $u$ are disjoint. Thus $2\tau(d)>s+2$ forces $u\mid d$ for a candidate. Check just those finitely many $u$ against $360360\mid s+du$. This replaces the size cutoff $n>s+d^2$.

For example, if $n\equiv220\pmod{215441}$ then $d=220\cdot215441$ divides $n-220$ on the base grid. Twice its divisor count is 384, exceeding 222. None of the 192 possible cofactors gives a multiple of 360360 after adding 220.

The test is exhaustive **only** for forced divisors of $360360\cdot215441$ with the strict inequality above. A surviving residue need not contain any solution.

## Reproduce

Python 3.9 or newer, standard library only. The first two commands run offline.

```sh
python sieve.py
python verify.py
python compare.py
```

* [sieve.py](sieve.py) generates the [117 rules](rules.csv). For a row with shift s and modulus h, remove every remaining n congruent to s modulo h. The last column is the number removed at that step.
* [verify.py](verify.py) checks each row and all 2,568 exceptional cofactors. It independently enumerates all divisors of the full modulus and checks equality of the two survivor sets. It also verifies the base reduction in Section 2.
* [compare.py](compare.py) downloads two public Lean files at the pinned revision as text and decodes the original mask. It never executes downloaded code. The first shifts removing the 57 entries are 36, 45, 84, 108, 130, 132, 168 and 220, with respective counts 5, 9, 5, 4, 1, 4, 28 and 1.

## Lean verification

Use Lean 4.22.0 and Mathlib v4.22.0. In a Mathlib project, put this repository in a subdirectory. From the Mathlib project root run the following commands in a POSIX shell (keep the ./ prefix for relative CSV paths).

```sh
lake env bash
cd erdos-647-four-prime-sieve
export LEAN_PATH="$LEAN_PATH:$PWD"
lean -o FourPrime647.olean ./FourPrime647.lean
lean -o Mask647.olean ./Mask647.lean
lean -s 65536 ./Count647.lean
```

[FourPrime647.lean](FourPrime647.lean) proves the divisor lemma, base divisibility and single-row implication. [Count647.lean](Count647.lean) proves the following facts.

* `candidate` and `excluded` connect the original inequality to the survivor list and exclude every removed class. `fast_eq` justifies enumerating divisor pairs.
* `totals`, `distinct_classes`, `included` and `removed_iff` certify a difference of 57 distinct classes between lists of 4,431 and 4,374. `breakdown` checks the eight first-shift counts.
* `files` checks the survivor and witness CSVs. `rule_file` checks the 117-row input and each removal count. `checked` verifies all 2,568 cofactor checks.
* `exact_filter` proves equivalence with testing every divisor of the full modulus and every positive compatible shift. `full_modulus` and `base_table` check the modulus divisor count and the auxiliary table.

**Trust and inputs.** The original proof uses only `propext`, `Classical.choice` and `Quot.sound`. The finite checks use `native_decide`, adding `Lean.ofReduceBool` and trust in Lean's compiler. The files print their axiom dependencies. Lean decodes [the local pair table and mask](Mask647.lean) offline. The correspondence of these inputs to the external revision is a provenance check performed by `compare.py`. No theorem assumes that the earlier filter was sound.

**Disclosure.** OpenAI GPT-6.3 Astra in Codex developed the refinement, drafted the [note](note.tex), adapted the formal proof and ran the computational checks under the author's direction.
