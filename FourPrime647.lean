import Mathlib.NumberTheory.Divisors

namespace FourPrime647
set_option maxHeartbeats 2000000

def tau (m : ℕ) := m.divisors.card
def IsSolution (n : ℕ) : Prop := ∀ m < n, m + tau m ≤ n + 2

theorem divisor_pair {D u : ℕ} (hD : 0 < D) (hu : 0 < u) (h : ¬ u ∣ D) :
    2 * tau D ≤ tau (D * u) := by
  classical
  let S := D.divisors
  let U := S.image (fun a => u * a)
  have hinj : Function.Injective (fun a : ℕ => u * a) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hu hab
  have hc : U.card = S.card := Finset.card_image_of_injective _ hinj
  have hd : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact h (dvd_trans (dvd_mul_right u a) (Nat.dvd_of_mem_divisors hx))
  have hsub : S ∪ U ⊆ (D * u).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, Nat.ne_of_gt (Nat.mul_pos hD hu)⟩
    rcases Finset.mem_union.mp hx with hs | ht
    · exact dvd_trans (Nat.dvd_of_mem_divisors hs) (dvd_mul_right D u)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      simpa [Nat.mul_comm D u] using Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors ha)
  have hb := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hc] at hb
  simpa [tau, S, two_mul] using hb

private theorem exclude38 : ¬ IsSolution 38 := by
  intro h
  have hh := h 36 (by decide)
  have : tau 36 = 9 := by decide
  omega

private theorem exclude36 : ¬ IsSolution 36 := by
  intro h
  have hh := h 35 (by decide)
  have : tau 35 = 4 := by decide
  omega

private theorem exclude168 : ¬ IsSolution 168 := by
  intro h
  have hh := h 162 (by decide)
  have : tau 162 = 10 := by decide
  omega

private theorem reject {n M r j D : ℕ} (hn : 24 < n) (hs : IsSolution n)
    (hr : n % M = r) (hD : D ∣ n-j) (hd : 0 < D) (hj : 0 < j ∧ j ≤ 24)
    (hb : j+2 < 2*tau D)
    (ht : ∀ a : Fin (D+1), a.val ∣ D → (D*a.val+j)%M=r →
        D*a.val+j ≤ 24 ∨ D*a.val+j = 36 ∨ D*a.val+j = 168 ∨ D*a.val+j = 38) : False := by
  obtain ⟨u, heq⟩ := hD
  have hu : 0 < u := by
    by_contra! hz
    have : u = 0 := by omega
    simp [this] at heq
    omega
  have hsol := hs (n-j) (by omega)
  by_cases h : u ∣ D
  · have hle := Nat.le_of_dvd hd h
    have hn' : D*u+j=n := by omega
    have exceptional : D*u+j ≤ 24 ∨ D*u+j = 36 ∨ D*u+j = 168 ∨ D*u+j = 38 :=
      ht ⟨u, by omega⟩ h (by simpa only [hn'] using hr)
    rw [hn'] at exceptional
    rcases exceptional with small | bad | bad | bad
    · omega
    · exact exclude36 (bad ▸ hs)
    · exact exclude168 (bad ▸ hs)
    · exact exclude38 (bad ▸ hs)
  · have H := divisor_pair hd hu h
    rw [← heq] at H
    omega

/-- All solutions above 24 are multiples of 2520. -/
theorem dvd2520_of_solution {n : ℕ} (hn : 24 < n) (hs : IsSolution n) : 2520 ∣ n := by
  have h2 : 2 ∣ n := by
    by_contra hbad
    exact reject (j := 1) (D := 2) (M := 2) (r := 1) hn hs (by omega)
      (by omega) (by decide) (by decide) (by decide) (by decide)
  have h6 : 6 ∣ n := by
    by_contra hbad
    by_cases hr : n % 6 = 2
    · exact reject (j := 2) (D := 6) hn hs hr (by omega)
        (by decide) (by decide) (by decide) (by decide)
    exact reject (j := 1) (D := 3) (M := 6) (r := 4) hn hs (by omega)
      (by omega) (by decide) (by decide) (by decide) (by decide)
  have h12 : 12 ∣ n := by
    by_contra hbad
    by_cases hr6 : n % 12 = 6
    · exact reject (j := 2) (D := 4) hn hs hr6 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  have h24 : 24 ∣ n := by
    by_contra hbad
    by_cases hr12 : n % 24 = 12
    · exact reject (j := 4) (D := 8) hn hs hr12 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  have h72 : 72 ∣ n := by
    by_contra hbad
    by_cases hr24 : n % 72 = 24
    · exact reject (j := 6) (D := 18) hn hs hr24 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr48 : n % 72 = 48
    · exact reject (j := 3) (D := 9) hn hs hr48 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  have h360 : 360 ∣ n := by
    by_contra hbad
    by_cases hr72 : n % 360 = 72
    · exact reject (j := 2) (D := 10) hn hs hr72 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr144 : n % 360 = 144
    · exact reject (j := 4) (D := 10) hn hs hr144 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr216 : n % 360 = 216
    · exact reject (j := 1) (D := 5) hn hs hr216 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr288 : n % 360 = 288
    · exact reject (j := 3) (D := 15) hn hs hr288 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  have h2520 : 2520 ∣ n := by
    by_contra hbad
    by_cases hr360 : n % 2520 = 360
    · exact reject (j := 3) (D := 21) hn hs hr360 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr720 : n % 2520 = 720
    · exact reject (j := 6) (D := 42) hn hs hr720 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr1080 : n % 2520 = 1080
    · exact reject (j := 2) (D := 14) hn hs hr1080 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr1440 : n % 2520 = 1440
    · exact reject (j := 5) (D := 35) hn hs hr1440 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr1800 : n % 2520 = 1800
    · exact reject (j := 1) (D := 7) hn hs hr1800 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr2160 : n % 2520 = 2160
    · exact reject (j := 4) (D := 14) hn hs hr2160 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  exact h2520

#print axioms divisor_pair
#print axioms dvd2520_of_solution
set_option maxRecDepth 8192 in
/-- Adding the two remaining prime factors to the certified base. -/
theorem dvd360360_of_solution {n : ℕ} (hn : 24 < n) (hs : IsSolution n) : 360360 ∣ n := by
  have h2520 := dvd2520_of_solution hn hs
  have h27720 : 27720 ∣ n := by
    by_contra hbad
    by_cases hr2520 : n % 27720 = 2520
    · exact reject (j := 1) (D := 11) hn hs hr2520 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr5040 : n % 27720 = 5040
    · exact reject (j := 2) (D := 22) hn hs hr5040 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr7560 : n % 27720 = 7560
    · exact reject (j := 3) (D := 33) hn hs hr7560 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr10080 : n % 27720 = 10080
    · exact reject (j := 4) (D := 22) hn hs hr10080 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr12600 : n % 27720 = 12600
    · exact reject (j := 5) (D := 55) hn hs hr12600 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr15120 : n % 27720 = 15120
    · exact reject (j := 6) (D := 66) hn hs hr15120 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr17640 : n % 27720 = 17640
    · exact reject (j := 18) (D := 198) hn hs hr17640 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr20160 : n % 27720 = 20160
    · exact reject (j := 8) (D := 44) hn hs hr20160 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr22680 : n % 27720 = 22680
    · exact reject (j := 9) (D := 99) hn hs hr22680 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr25200 : n % 27720 = 25200
    · exact reject (j := 10) (D := 110) hn hs hr25200 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  have h360360 : 360360 ∣ n := by
    by_contra hbad
    by_cases hr27720 : n % 360360 = 27720
    · exact reject (j := 4) (D := 26) hn hs hr27720 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr55440 : n % 360360 = 55440
    · exact reject (j := 8) (D := 52) hn hs hr55440 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr83160 : n % 360360 = 83160
    · exact reject (j := 12) (D := 78) hn hs hr83160 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr110880 : n % 360360 = 110880
    · exact reject (j := 3) (D := 39) hn hs hr110880 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr138600 : n % 360360 = 138600
    · exact reject (j := 20) (D := 260) hn hs hr138600 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr166320 : n % 360360 = 166320
    · exact reject (j := 24) (D := 312) hn hs hr166320 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr194040 : n % 360360 = 194040
    · exact reject (j := 2) (D := 26) hn hs hr194040 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr221760 : n % 360360 = 221760
    · exact reject (j := 6) (D := 78) hn hs hr221760 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr249480 : n % 360360 = 249480
    · exact reject (j := 10) (D := 130) hn hs hr249480 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr277200 : n % 360360 = 277200
    · exact reject (j := 1) (D := 13) hn hs hr277200 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr304920 : n % 360360 = 304920
    · exact reject (j := 5) (D := 65) hn hs hr304920 (by omega) (by decide) (by decide) (by decide) (by decide)
    by_cases hr332640 : n % 360360 = 332640
    · exact reject (j := 9) (D := 117) hn hs hr332640 (by omega) (by decide) (by decide) (by decide) (by decide)
    omega
  exact h360360

#print axioms dvd360360_of_solution

theorem sieve_row {n s d : ℕ} (hn : 24 < n) (hs : IsSolution n)
    (hpos : 0 < s) (hlt : s < 360360) (hd : 0 < d) (hit : d ∣ n-s)
    (budget : s+2 < 2*tau d)
    (cert : ∀ u ∈ d.divisors, ¬ 360360 ∣ s+d*u) : False := by
  have hL := dvd360360_of_solution hn hs
  have hle := Nat.le_of_dvd (show 0 < n by omega) hL
  obtain ⟨u, hu⟩ := hit
  have up : 0 < u := by
    by_contra! hz
    rw [show u = 0 by omega, mul_zero] at hu
    omega
  have he : s + d*u = n := by omega
  have hdiv : ¬ u ∣ d := fun h => cert u (Nat.mem_divisors.mpr ⟨h,hd.ne'⟩) (he.symm ▸ hL)
  have h := divisor_pair hd up hdiv
  rw [← hu] at h
  have hb := hs (n-s) (by omega)
  omega

#print axioms sieve_row
end FourPrime647
