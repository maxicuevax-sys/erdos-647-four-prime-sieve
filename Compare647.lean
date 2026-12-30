import Link647
namespace FourPrime647
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def old (r : ℕ) := pairs.idxOf (r%17,r%19) < 41 && mask.testBit (slot r)

theorem sameIdx {α : Type} [BEq α] [LawfulBEq α] {x y : α} {l : List α}
    (h : l.idxOf x < l.length) (e : l.idxOf x = l.idxOf y) : x = y := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hx : a = x <;> by_cases hy : a = y <;>
      simp [List.idxOf_cons, *] at e h ⊢ <;> first | omega | exact ih h e | grind

theorem prior_iff (r : ℕ) : r ∈ prior ↔ r < 215441 ∧ old r = true := by
  simp only [old, Bool.and_eq_true, decide_eq_true_eq, ← origin.1, pack_bit]
  constructor
  · intro hr
    exact ⟨(prior_info hr).1, (prior_info hr).2, r, hr, rfl⟩
  · rintro ⟨hr, hi, s, hs, eq⟩
    obtain ⟨hs',hj⟩ := prior_info hs
    have plen : pairs.length = 41 := by decide
    let i := pairs.idxOf (r%17,r%19)
    let j := pairs.idxOf (s%17,s%19)
    change 667*j + 29*(s%23) + s%29 = 667*i + 29*(r%23) + r%29 at eq
    have ij : i = j := by omega
    have he : (r%17,r%19) = (s%17,s%19) := by
      exact sameIdx (l := pairs) (by rw [plen]; exact hi) ij
    have hm : r ≡ s [MOD (17*19)*(23*29)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
        ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
            ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩,
         (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
            ⟨show r%23=s%23 by omega, show r%29=s%29 by omega⟩⟩
    have res : r % 215441 = s % 215441 := hm
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs'] at res
    exact res.symm ▸ hs

theorem increasing (l : List ℕ) (h : inc l = true) : l.Pairwise (· < ·) := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: xs =>
    rw [inc, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := increasing (b::xs) h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp tail).1 y h')

theorem disjoint_live {r : ℕ} (hr : r ∈ removed) : r ∉ live := by
  have check : removed.all (fun x => rows.any (hit x)) = true := by decide +kernel
  intro hl
  have t := (live_iff (live_lt hl)).mp hl
  simp [keep, List.all_eq_true.mp check r hr] at t

theorem included : live ⊆ prior := fun _ h => List.mem_append_left _ h

theorem removed_iff (r : ℕ) : r ∈ removed ↔ r ∈ prior ∧ r ∉ live := by
  rw [prior, List.mem_append]
  exact ⟨fun h => ⟨Or.inr h,disjoint_live h⟩,fun h => h.1.resolve_left h.2⟩

theorem excluded {n : ℕ} (hn : 24 < n) (hr : n % 215441 ∈ removed) :
    ¬ IsSolution n := fun hs => disjoint_live hr (candidate hn hs)

theorem distinct_classes : prior.Nodup ∧ live.Nodup ∧ removed.Nodup := by
  have a : live.Nodup := (increasing _ sizes.2.2.2.1).imp (fun h => ne_of_lt h)
  have b : removed.Nodup := (increasing _ sizes.2.2.2.2).imp (fun h => ne_of_lt h)
  exact ⟨List.nodup_append.mpr ⟨a,b,fun a h b' h' eq => disjoint_live h' (eq ▸ h)⟩,a,b⟩

theorem totals : prior.length = 4431 ∧ live.length = 4374 ∧
    removed.length = 57 ∧ rows.length = 117 ∧ (rows.map Row.t).sum = 2568 ∧
    (rows.map Row.count).sum = 211067 :=
  ⟨sizes.2.2.1,sizes.1,sizes.2.1,by decide +kernel⟩

end FourPrime647
