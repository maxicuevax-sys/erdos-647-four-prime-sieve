import Mathlib.Data.Nat.ModEq
import Div647
import Bits647

namespace FourPrime647
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 220000

def hit (r : ℕ) (w : Row) := r % w.h == w.s % w.h
def keep (r : ℕ) := !(rows.any (hit r))

theorem period_step {h : ℕ} (hd : h ∣ 215441) :
    period h = (1 ||| (period h <<< h)) % 2^215441 := by
  have test : (products [17,19,23,29]).all (fun j =>
      period j == (1 ||| (period j <<< j)) % 2^215441) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp test h (products_mem (by decide) hd))

theorem period_bit {h i : ℕ} (hd : h ∣ 215441) (hi : i < 215441) :
    (period h).testBit i = true ↔ i % h = 0 := by
  have hp := Nat.pos_of_dvd_of_pos hd (by decide)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [period_step hd, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
    have one : Nat.testBit 1 i = decide (0 = i) := Nat.testBit_two_pow (n := 0) (m := i)
    rw [one]
    by_cases b : h ≤ i
    · have iz : 0 ≠ i := by omega
      simp only [decide_eq_true hi, Bool.true_and, decide_eq_false iz, Bool.false_or,
        decide_eq_true b, ih (i-h) (by omega) (by omega)]
      exact (Nat.mod_eq_sub_mod b).symm ▸ Iff.rfl
    · simp [hi, show ¬i ≥ h from b, Nat.mod_eq_of_lt (lt_of_not_ge b), eq_comm]

theorem stripe_bit {h i s : ℕ} (hd : h ∣ 215441) (hi : i < 215441) :
    (stripe s h).testBit i = true ↔ i % h = s % h := by
  rw [stripe, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    period_bit hd (by omega), ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨ha,hb⟩
    have e := (Nat.modEq_iff_dvd' ha).mpr hb
    exact e.symm.trans (Nat.mod_mod s h)
  · intro he
    have ha : s%h ≤ i := he ▸ Nat.mod_le i h
    exact ⟨ha, (Nat.modEq_iff_dvd' ha).mp ((Nat.mod_mod s h).trans he.symm)⟩

theorem pack_bit (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (pack f xs).testBit i = true ↔ ∃ r ∈ xs, f r = i := by
  induction xs with
  | nil => simp [pack]
  | cons a l ih =>
    simp [pack, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih]

theorem cross_bit {i : ℕ} (hi : i < 215441) (l : List Row)
    (sub : l ⊆ rows) : (cross l).testBit i = true ↔ l.any (hit i) = true := by
  induction l with
  | nil => simp [cross]
  | cons w l ih =>
    have hd := (valid_row (sub List.mem_cons_self)).2.2.2.1
    rw [cross, Nat.testBit_or, List.any_cons, Bool.or_eq_true, Bool.or_eq_true,
      stripe_bit hd hi, ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))]
    simp [hit]

theorem inB (i : ℕ) : B.testBit i = true ↔ i ∈ live := by
  simpa only [B,id,exists_eq_right] using pack_bit id live i

theorem live_iff {i : ℕ} (hi : i < 215441) : i ∈ live ↔ keep i = true := by
  rw [← inB, ← coverage, Nat.testBit_xor]
  have ho : ones.testBit i = true := by
    rw [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  have hc := cross_bit hi rows (fun _ h => h)
  rw [ho, show (cross rows).testBit i = rows.any (hit i) from Bool.eq_iff_iff.mpr hc]
  simp [keep]

theorem prior_info {r : ℕ} (hr : r ∈ prior) :
    r < 215441 ∧ pairs.idxOf (r%17,r%19) < 41 := by
  simpa [okSlot] using List.all_eq_true.mp origin.2 r hr

theorem live_lt {r : ℕ} (hr : r ∈ live) : r < 215441 :=
  (prior_info (List.mem_append_left _ hr)).1

theorem candidate {n : ℕ} (hn : 24 < n) (hs : IsSolution n) :
    n % 215441 ∈ live := by
  have base := dvd360360_of_solution hn hs
  have lb := Nat.le_of_dvd (show 0 < n by omega) base
  apply (live_iff (Nat.mod_lt _ (by decide))).mpr
  simp only [keep, Bool.not_eq_true', List.any_eq_false]
  intro w hw
  obtain ⟨hp, hl, hd, hq, hdv, _, _, _, ht, budget, cert⟩ := valid_row hw
  intro hh
  have eq : n % w.h = w.s % w.h := by
    simpa only [hit, beq_iff_eq, Nat.mod_mod_of_dvd n hq] using hh
  have div : w.h ∣ n-w.s := (Nat.modEq_iff_dvd' (by omega : w.s ≤ n)).mp eq.symm
  have g := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left 360360 w.s) base)
    (Nat.gcd_dvd_right 360360 w.s)
  exact sieve_row hn hs hp hl hd (dvd_trans hdv (Nat.lcm_dvd g div))
    (by rw [ht]; exact budget) cert
end FourPrime647
