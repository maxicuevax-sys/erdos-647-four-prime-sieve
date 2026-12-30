import Mathlib.NumberTheory.ArithmeticFunction
import FourPrime647
import Data647

namespace FourPrime647
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

-- Each branching factor is at most 29.
def powers : List ℕ := [8,9,5,7,11,13,17,19,23,29]
def parts (d : ℕ) := powers.map (Nat.gcd d)
def separated : List ℕ → Prop
  | [] => True
  | a :: l => a.Coprime l.prod ∧ separated l

def sep : List ℕ → Bool
  | [] => true
  | a :: l => Nat.gcd a l.prod == 1 && sep l

theorem sep_ok {l : List ℕ} (h : sep l = true) : separated l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [sep, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih h.2⟩

def mult (l : List ℕ) := (l.map tau).prod

theorem tau_prod {l : List ℕ} (h : separated l) : tau l.prod = mult l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    change a.Coprime l.prod ∧ separated l at h
    change tau (a*l.prod) = tau a * mult l
    rw [← ih h.2]
    exact h.1.card_divisors_mul

def smallDs (a : ℕ) := (List.range (a+1)).filter fun b => decide (b ∣ a)
def products : List ℕ → List ℕ
  | [] => [1]
  | a :: l => (smallDs a).flatMap fun b => (products l).map (b * ·)

theorem factor_mem {a b : ℕ} (ha : 0 < a) (h : b ∣ a) : b ∈ smallDs a :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd ha h)),
    decide_eq_true h⟩

theorem products_mem {l : List ℕ} (hp : 0 < l.prod) {u : ℕ} (h : u ∣ l.prod) :
    u ∈ products l := by
  induction l generalizing u with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at h
    simp [products,h]
  | cons a l ih =>
    rw [List.prod_cons] at h hp
    obtain ⟨b,c,hb,hc,he⟩ := Nat.dvd_mul.mp h
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at hp)
    have hl : 0 < l.prod := Nat.pos_of_ne_zero (by intro e; simp [e] at hp)
    exact List.mem_flatMap.mpr ⟨b, factor_mem ha hb, List.mem_map.mpr ⟨c,ih hl hc,he⟩⟩

def valid (w : Row) : Bool :=
  let l := parts w.d
  decide (0 < w.s ∧ w.s < 360360 ∧ 0 < w.d ∧ w.h ∣ 215441 ∧
    w.d ∣ Nat.lcm (Nat.gcd 360360 w.s) w.h ∧
    w.d ∣ 77636318760 ∧ Nat.gcd w.d 360360 ∣ w.s ∧ Nat.gcd w.d 215441 = w.h ∧
    l.prod = w.d ∧ sep l = true ∧ mult l = w.t ∧ w.s+2 < 2*w.t ∧
    ((products l).all fun u => (w.s+w.d*u)%360360 != 0) = true)

theorem checked : rows.all valid = true := by decide +kernel

theorem valid_row {w : Row} (hw : w ∈ rows) :
    0 < w.s ∧ w.s < 360360 ∧ 0 < w.d ∧ w.h ∣ 215441 ∧
    w.d ∣ Nat.lcm (Nat.gcd 360360 w.s) w.h ∧
    w.d ∣ 77636318760 ∧ Nat.gcd w.d 360360 ∣ w.s ∧ Nat.gcd w.d 215441 = w.h ∧
    tau w.d = w.t ∧ w.s+2 < 2*w.t ∧ ∀ u ∈ w.d.divisors, ¬360360 ∣ w.s+w.d*u := by
  have ok := List.all_eq_true.mp checked w hw
  unfold valid at ok
  dsimp only at ok
  obtain ⟨a,b,c,e,f,g,h,i,j,k,m,n,o⟩ := of_decide_eq_true ok
  refine ⟨a,b,c,e,f,g,h,i,?_,n,?_⟩
  · exact (congrArg tau j.symm).trans ((tau_prod (sep_ok k)).trans m)
  · intro u hu hbad
    have hu' := products_mem (j.symm ▸ c : 0 < (parts w.d).prod)
      (show u ∣ (parts w.d).prod by rw [j]; exact Nat.dvd_of_mem_divisors hu)
    have := List.all_eq_true.mp o _ hu'
    simp [Nat.mod_eq_zero_of_dvd hbad] at this

theorem full_modulus : tau (360360 * 215441) = 3072 := by
  change tau powers.prod = 3072
  rw [tau_prod (sep_ok (by decide +kernel : sep powers = true))]
  decide +kernel

end FourPrime647
