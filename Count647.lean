import Mathlib.Data.Nat.ModEq
import FourPrime647
import Mask647

namespace FourPrime647
set_option maxHeartbeats 4000000

-- Every divisor of d < b² occurs in a pair with a member below b.
def small (b d : ℕ) := (Finset.range b).filter (fun i => i ∣ d)
def fast (b d : ℕ) := small b d ∪ (small b d).image (fun i => d / i)

theorem fast_eq {b d : ℕ} (hd : 0 < d) (hb : d < b * b) :
    fast b d = d.divisors := by
  ext i
  simp only [fast, small, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro (⟨_, h⟩ | ⟨j, ⟨_, h⟩, rfl⟩)
    · exact ⟨h, hd.ne'⟩
    · exact ⟨⟨j, (Nat.div_mul_cancel h).symm⟩, hd.ne'⟩
  · rintro ⟨h, _⟩
    by_cases hi : i < b
    · exact Or.inl ⟨hi, h⟩
    obtain ⟨j, hj⟩ := h
    have hjl : j < b := by
      by_contra! hj'
      exact hb.not_ge (hj.symm ▸ Nat.mul_le_mul (le_of_not_gt hi) hj' : b * b ≤ d)
    refine Or.inr ⟨j, ⟨hjl, ⟨i, by rw [hj, Nat.mul_comm]⟩⟩, ?_⟩
    have jp : 0 < j := Nat.pos_of_ne_zero (by intro hz; simp [hj, hz] at hd)
    rw [hj, Nat.mul_div_cancel _ jp]

structure Row where
  s : ℕ
  h : ℕ
  d : ℕ
  t : ℕ
  count : ℕ

def rows : List Row := (((include_str "rules.csv").replace "\r" "").splitOn "\n").filterMap
  fun line => match (line.splitOn ",").mapM String.toNat? with
  | some [s,h,d,t,c] => some ⟨s,h,d,t,c⟩
  | _ => none

def valid (w : Row) : Bool :=
  let ds := fast 7001 w.d
  decide (0 < w.s ∧ w.s < 360360 ∧ 0 < w.d ∧ w.d < 7001*7001 ∧
    w.h ∣ 215441 ∧ w.d ∣ Nat.lcm (Nat.gcd 360360 w.s) w.h ∧
    w.d ∣ 77636318760 ∧ Nat.gcd w.d 360360 ∣ w.s ∧ Nat.gcd w.d 215441 = w.h ∧
    ds.card = w.t ∧ w.s + 2 < 2 * w.t ∧ ∀ u ∈ ds, ¬ 360360 ∣ w.s+w.d*u)

def hit (r : ℕ) (w : Row) := r % w.h == w.s % w.h
def keep (r : ℕ) := !(rows.any (hit r))
def live := (List.range 215441).filter keep

theorem checked : rows.all valid = true := by native_decide

theorem candidate {n : ℕ} (hn : 24 < n) (hs : IsSolution n) :
    n % 215441 ∈ live := by
  have base := dvd360360_of_solution hn hs
  have lb := Nat.le_of_dvd (show 0 < n by omega) base
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  simp only [keep, Bool.not_eq_true', List.any_eq_false]
  intro w hw
  have ok := List.all_eq_true.mp checked w hw
  unfold valid at ok
  dsimp only at ok
  obtain ⟨hp, hl, hd, hb, hq, hdv, _, _, _, ht, budget, cert⟩ := of_decide_eq_true ok
  rw [fast_eq hd hb] at ht cert
  intro hh
  have eq : n % w.h = w.s % w.h := by
    simpa only [hit, beq_iff_eq, Nat.mod_mod_of_dvd n hq] using hh
  have div : w.h ∣ n-w.s := Nat.modEq_iff_dvd' (by omega : w.s ≤ n) |>.mp eq.symm
  have g := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left 360360 w.s) base)
    (Nat.gcd_dvd_right 360360 w.s)
  exact sieve_row hn hs hp hl hd (dvd_trans hdv (Nat.lcm_dvd g div))
    (by unfold tau; rw [ht]; exact budget) cert

-- pairAt is indexed from zero. The last coordinate varies fastest.
def old (r : ℕ) : Bool :=
  let i := pairs.idxOf (r % 17, r % 19)
  i < 41 && mask.testBit (667*i + 29*(r % 23) + r % 29)

def prior := (List.range 215441).filter old
def removed := prior.filter (fun r => !keep r)

theorem removed_iff (r : ℕ) : r ∈ removed ↔ r ∈ prior ∧ r ∉ live := by
  simp only [removed, prior, live, List.mem_filter, Bool.not_eq_true']
  by_cases h : keep r <;> simp [h]
  tauto

theorem excluded {n : ℕ} (hn : 24 < n) (hr : n % 215441 ∈ removed) :
    ¬ IsSolution n := fun hs => ((removed_iff _).mp hr).2 (candidate hn hs)

theorem totals : prior.length = 4431 ∧ live.length = 4374 ∧
    removed.length = 57 ∧ rows.length = 117 ∧ (rows.map Row.t).sum = 2568 := by
  native_decide

theorem distinct_classes : prior.Nodup ∧ live.Nodup ∧ removed.Nodup :=
  ⟨List.nodup_range.filter _, List.nodup_range.filter _,
   (List.nodup_range.filter _).filter _⟩

theorem included : live ⊆ prior := by
  have test : live.all old = true := by native_decide
  intro r hr
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp hr).1, List.all_eq_true.mp test r hr⟩

def firstHit (r : ℕ) := rows.find? (hit r)
def shifts := [36,45,84,108,130,132,168,220]
def byShift (s : ℕ) :=
  (removed.filter fun r => (firstHit r).any fun w => w.s == s).length

theorem breakdown : shifts.map byShift = [5,9,5,4,1,4,28,1] := by native_decide

def witnessLine (r : ℕ) : String :=
  match firstHit r with
  | none => "missing witness"
  | some w => s!"{r},{w.s},{w.h},{w.d}"

def linesOf (s : String) := ((s.replace "\r" "").trim.splitOn "\n")

theorem files :
    linesOf (include_str "survivors.csv") = "n_mod_215441" :: live.map toString ∧
    linesOf (include_str "removed.csv") = "n_mod_215441,shift,h,d" :: removed.map witnessLine := by
  native_decide

#print axioms candidate
#print axioms excluded
#print axioms totals
#print axioms distinct_classes
#print axioms included
#print axioms breakdown
#print axioms files

-- Validate the last column and the full input order, including skipped lines.
def countsOK : List Row → List ℕ → Bool
  | [], rs => rs.length == 4374
  | w :: ws, rs =>
    let next := rs.filter fun r => !(hit r w)
    rs.length == next.length + w.count && countsOK ws next

def rowLine (w : Row) := s!"{w.s},{w.h},{w.d},{w.t},{w.count}"

theorem rule_file :
    linesOf (include_str "rules.csv") = "shift,h,d,tau_d,newly_excluded" :: rows.map rowLine ∧
    countsOK rows (List.range 215441) = true ∧
    (rows.map Row.count).sum = 211067 ∧ pairs.length = 41 ∧ pairs.Nodup ∧
    mask < 2^(41*667) := by native_decide
#print axioms rule_file

-- Independent search over all forced divisors, with no bound on s assumed.
def pool := fast 279000 77636318760
def subCount (d : ℕ) := (pool.filter fun i => i ∣ d).card

theorem pool_eq : pool = Nat.divisors 77636318760 := fast_eq (by decide) (by decide)

theorem sub_eq {d : ℕ} (hd : d ∣ 77636318760) : subCount d = tau d := by
  have dp := Nat.pos_of_dvd_of_pos hd (by decide)
  unfold subCount tau
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  rw [pool_eq, Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, dp.ne'⟩, fun h => ⟨⟨dvd_trans h.1 hd, by decide⟩, h.1⟩⟩

def audit (d : ℕ) : Bool :=
  let a := Nat.gcd d 360360
  let h := Nat.gcd d 215441
  let t := 2 * subCount d
  (List.range (t/a + 1)).all fun k =>
    let s := a*k
    if 0 < s ∧ s+2 < t then live.all (fun r => r%h != s%h) else true

theorem audited : ∀ d ∈ pool, audit d = true := by native_decide

def Pass (r : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ 360360 * 215441 → ∀ s : ℕ, 0 < s → Nat.gcd d 360360 ∣ s →
    r % Nat.gcd d 215441 = s % Nat.gcd d 215441 → 2 * tau d ≤ s+2

theorem exact_filter (r : ℕ) : r ∈ live ↔ r < 215441 ∧ Pass r := by
  constructor
  · intro hr
    refine ⟨List.mem_range.mp (List.mem_filter.mp hr).1, ?_⟩
    intro d hd s hs ha hh
    by_contra! bad
    have test := audited d (by rw [pool_eq]; exact Nat.mem_divisors.mpr ⟨hd, by decide⟩)
    unfold audit at test
    dsimp only at test
    rw [sub_eq hd] at test
    obtain ⟨k, rfl⟩ := ha
    have ap : 0 < Nat.gcd d 360360 := Nat.gcd_pos_of_pos_right _ (by decide)
    have hk := (Nat.le_div_iff_mul_le ap).mpr (show k * Nat.gcd d 360360 ≤ 2 * tau d by
      rw [Nat.mul_comm]; omega)
    have val := List.all_eq_true.mp test k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [if_pos ⟨hs, bad⟩] at val
    simpa [hh] using List.all_eq_true.mp val r hr
  · rintro ⟨hr, pass⟩
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hr, ?_⟩
    simp only [keep, Bool.not_eq_true', List.any_eq_false]
    intro w hw hitw
    have ok := List.all_eq_true.mp checked w hw
    unfold valid at ok
    dsimp only at ok
    obtain ⟨hp, _, hd, hb, _, _, hdv, ha, hg, ht, budget, _⟩ := of_decide_eq_true ok
    have he := pass w.d hdv w.s hp ha (by rw [hg]; exact beq_iff_eq.mp hitw)
    rw [fast_eq hd hb] at ht
    unfold tau at he
    rw [ht] at he
    omega

#print axioms exact_filter
theorem full_modulus : tau (360360 * 215441) = 3072 := by
  change tau 77636318760 = 3072
  unfold tau
  rw [← pool_eq]
  native_decide

-- Recompute the auxiliary table in Section 2 in the order used in the note.
def stages : List (ℕ × ℕ) :=
  [(1,2),(2,3),(6,2),(12,5),(60,2),(120,3),(360,7),(2520,11),(27720,13)]

def leastShift (m r : ℕ) : ℕ :=
  ((List.range 24).map (· + 1) |>.find? fun s =>
    decide (s ≤ r ∧ s+2 < 2 * tau (Nat.gcd m (r-s)))).getD 0

def table := stages.map fun (a,p) =>
  (List.range (p-1)).map fun i => leastShift (a*p) (a*(i+1))

def exceptions := stages.flatMap fun (a,p) =>
  (List.range (p-1)).flatMap fun i =>
    let r := a*(i+1)
    let s := leastShift (a*p) r
    let d := Nat.gcd (a*p) (r-s)
    (List.range d).filterMap fun j =>
      let u := j+1
      let n := s+d*u
      if u ∣ d ∧ 24 < n ∧ n % (a*p) = r then some (n,s,tau (n-s)) else none

theorem base_table : table = [[1],[2,1],[2],[2,4,1,3],[4],[3,6],[3,6,2,5,1,4],
    [1,2,3,4,5,6,18,8,9,10],[4,8,12,3,20,24,2,6,10,1,5,9]] ∧
    exceptions.mergeSort (fun x y => x.1 ≤ y.1) =
      [(38,2,9),(48,3,6),(84,4,10),(204,4,12),(228,3,9)] := by native_decide

#print axioms full_modulus
#print axioms base_table
end FourPrime647
