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

Lean 4.22.0 and Mathlib v4.22.0 are pinned. From a clean checkout run

```sh
lake exe cache get Mathlib/NumberTheory/ArithmeticFunction.lean Mathlib/Data/Nat/ModEq.lean
lake build Count647
```

Allow several minutes and several GB of memory. Keep the CSV files in LF format. The proof reads them at build time. After editing a CSV, rebuild from a clean checkout to avoid stale build products.

* [FourPrime647](FourPrime647.lean) proves the divisor lemma, base reduction and single-row implication. [Div647](Div647.lean) checks all 117 rows, including the 2,568 exceptional cofactors, by factoring divisors over pairwise coprime components.
* [Data647](Data647.lean) records explicit lists. [Bits647](Bits647.lean) checks two exact integer equalities. Packing the survivors by residue gives the complement of the crossed classes. Packing the survivors and removed entries by the earlier filter's indices reproduces [its mask](Mask647.lean).
* [Link647](Link647.lean) proves that these periodic bit patterns encode congruences and that every candidate belongs to the survivor list. [Compare647](Compare647.lean) proves both directions of the decoding, distinctness, the exact set difference and exclusion of every removed class.
* [Audit647](Audit647.lean) proves `exact_filter` by a second enumeration of all divisors of the full modulus with their divisor counts. It quantifies over all positive compatible shifts.
* [Count647](Count647.lean) checks the three CSVs, the shift breakdown and the auxiliary table. For the per-row counts, split the bits into 18 lanes by index modulo 18. Each shifted lane is a base-$2^{18}$ number with digits 0 or 1. Its residue modulo $2^{18}-1$ equals the sum of its digits because there are at most 11,969 of them. The main cardinality theorem counts distinct list entries independently of this diagnostic.

### Strict audit

The finite certificates use `decide +kernel`. The only transitive axioms in the public theorem set are `propext`, `Classical.choice` and `Quot.sound`. The correspondence of the two external inputs with the upstream revision is checked separately by `compare.py`.

To repeat the audit on POSIX, use clean checkouts of [rolottr's tools](https://github.com/rolottr/reverse-engineering-erdos/tree/f5590b8432727faac2acb987435c513479e80b78) and [Lean4Checker](https://github.com/leanprover/lean4checker/tree/0531c5e62c6bbc21af6c8b4adc2a16d201bf8b65) at those commits. Run `sh audit.sh /path/to/reverse-engineering-erdos /path/to/lean4checker`. The script lists all 41 public theorem roots. For Lean 4.22 the checker runs from its official source with a 64 MiB worker stack. The audit covers this partial result only. No comparison to an upstream solution statement is requested, so the expected fidelity line is `statement fidelity: not checked`.

**Disclosure.** OpenAI GPT-6.3 Astra in Codex developed the refinement, drafted the [note](note.tex), adapted the formal proof and ran the computational checks under the author's direction.
