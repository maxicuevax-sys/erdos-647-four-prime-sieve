import Link647

namespace FourPrime647
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

-- Enumerate all divisors of a product with their divisor counts.
def catalogue : List ℕ → List (ℕ × ℕ)
  | [] => [(1,1)]
  | a :: l => (smallDs a).flatMap fun b =>
      (catalogue l).map fun p => (b*p.1, tau b*p.2)

theorem catalogue_mem {l : List ℕ} (hp : 0 < l.prod) (hc : separated l)
    {u : ℕ} (h : u ∣ l.prod) : (u,tau u) ∈ catalogue l := by
  induction l generalizing u with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at h
    subst u
    decide
  | cons a l ih =>
    rw [List.prod_cons] at h hp
    obtain ⟨b,c,hb,hc',rfl⟩ := Nat.dvd_mul.mp h
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at hp)
    have hl : 0 < l.prod := Nat.pos_of_ne_zero (by intro e; simp [e] at hp)
    change a.Coprime l.prod ∧ separated l at hc
    refine List.mem_flatMap.mpr ⟨b, factor_mem ha hb, List.mem_map.mpr
      ⟨(c,tau c),ih hl hc.2 hc',?_⟩⟩
    exact Prod.ext rfl ((hc.1.of_dvd_left hb).of_dvd_right hc').card_divisors_mul.symm

def audit (p : ℕ × ℕ) : Bool :=
  let a := Nat.gcd p.1 360360
  let h := Nat.gcd p.1 215441
  let t := 2 * p.2
  (List.range (t/a + 1)).all fun k =>
    let s := a*k
    if 0 < s ∧ s+2 < t then ((cross rows ^^^ ones) &&& stripe s h) == 0 else true

theorem audited : (catalogue powers).all audit = true := by decide +kernel

def Pass (r : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ 360360 * 215441 → ∀ s : ℕ, 0 < s → Nat.gcd d 360360 ∣ s →
    r % Nat.gcd d 215441 = s % Nat.gcd d 215441 → 2 * tau d ≤ s+2

theorem exact_filter (r : ℕ) : r ∈ live ↔ r < 215441 ∧ Pass r := by
  constructor
  · intro hr
    refine ⟨live_lt hr, ?_⟩
    intro d hd s hs ha hh
    by_contra! bad
    have mem := catalogue_mem (l := powers) (by decide) (sep_ok (by decide +kernel)) hd
    have test := List.all_eq_true.mp audited _ mem
    unfold audit at test
    dsimp only at test
    obtain ⟨k, rfl⟩ := ha
    have ap : 0 < Nat.gcd d 360360 := Nat.gcd_pos_of_pos_right _ (by decide)
    have hk := (Nat.le_div_iff_mul_le ap).mpr (show k * Nat.gcd d 360360 ≤ 2 * tau d by
      rw [Nat.mul_comm]; omega)
    have val := List.all_eq_true.mp test k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [if_pos ⟨hs, bad⟩, beq_iff_eq, coverage] at val
    have bit := congrArg (fun n : ℕ => n.testBit r) val
    dsimp only at bit
    rw [Nat.testBit_and, (inB r).mpr hr, (stripe_bit (Nat.gcd_dvd_right d 215441) (live_lt hr)).mpr hh] at bit
    simp at bit
  · rintro ⟨hr, pass⟩
    apply (live_iff hr).mpr
    simp only [keep, Bool.not_eq_true', List.any_eq_false]
    intro w hw hitw
    obtain ⟨hp, _, _, _, _, hdv, ha, hg, ht, budget, _⟩ := valid_row hw
    have he := pass w.d hdv w.s hp ha (by rw [hg]; exact beq_iff_eq.mp hitw)
    rw [ht] at he
    omega
end FourPrime647
