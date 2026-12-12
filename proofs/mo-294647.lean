import OMAStatements.S_mo_294647
import Mathlib

-- Problem: mo-294647
-- Upstream: https://mathoverflow.net/questions/294647
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_294647
open OMA.S_mo_294647

variable {n : ℕ} {s : Fin n → Bool} {k : ℤ}

lemma crossing (hk : 0 < k) (t : ℕ) (ht : t ≤ n) (h : k ≤ walkPos s t) :
    hits s k := by
  induction t with
  | zero =>
    simp [walkPos] at h
    omega
  | succ t ih =>
    by_cases hprev : k ≤ walkPos s t
    · exact ih (by omega) hprev
    have inc : walkPos s (t + 1) = walkPos s t + stepVal (s ⟨t, ht⟩) := by
      let j : Fin n := ⟨t, ht⟩
      have e : (∑ i : Fin n, if i = j then stepVal (s j) else 0) = stepVal (s j) := by
        simp
      change _ = _ + stepVal (s j)
      rw [← e]
      unfold walkPos
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp [j]
      · have ne : i.val ≠ t := fun he => hi (Fin.ext he)
        simp [hi, show (i.val < t + 1) = (i.val < t) by apply propext; omega]
    refine ⟨t + 1, ht, ?_⟩
    unfold stepVal at inc
    split at inc <;> omega

def flipAfter (s : Fin n → Bool) (t : ℕ) (i : Fin n) : Bool :=
  if i.val < t then s i else !(s i)

lemma prefixEq (s : Fin n → Bool) {u t : ℕ} (hu : u ≤ t) :
    walkPos (flipAfter s t) u = walkPos s u := by
  unfold walkPos
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < u
  · simp [flipAfter, hi.trans_le hu]
  · simp [hi]

lemma endpoint (s : Fin n → Bool) (t : ℕ) :
    walkPos (flipAfter s t) n + walkPos s n = 2 * walkPos s t := by
  unfold walkPos
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < t
  · simp [i.isLt, flipAfter, hi, two_mul]
  · simp only [i.isLt, if_true, flipAfter, hi, if_false]
    cases s i <;> norm_num [stepVal]

open Classical in
noncomputable def first (h : hits s k) : ℕ := Nat.find h

lemma firstSpec (h : hits s k) : first h ≤ n ∧ walkPos s (first h) = k := by
  classical
  exact Nat.find_spec h

lemma minimal (h : hits s k) {u : ℕ} (hu : u ≤ n) (e : walkPos s u = k) :
    first h ≤ u := by
  classical
  exact Nat.find_min' h ⟨hu, e⟩

noncomputable def reflectWalk (h : hits s k) := flipAfter s (first h)

lemma again (h : hits s k) : hits (reflectWalk h) k :=
  ⟨first h, (firstSpec h).1, (prefixEq s le_rfl).trans (firstSpec h).2⟩

lemma twice (h : hits s k) (g : hits (reflectWalk h) k) :
    reflectWalk g = s := by
  have le : first g ≤ first h :=
    minimal g (firstSpec h).1 ((prefixEq s le_rfl).trans (firstSpec h).2)
  have eq : first g = first h := le.antisymm
    (minimal h (firstSpec g).1 ((prefixEq s le).symm.trans (firstSpec g).2))
  change flipAfter (reflectWalk h) (first g) = s
  rw [eq]
  unfold reflectWalk
  funext i
  by_cases hi : i.val < first h <;> simp [flipAfter, hi]

lemma finish (h : hits s k) : walkPos (reflectWalk h) n + walkPos s n = 2 * k := by
  exact (endpoint s (first h)).trans (by rw [(firstSpec h).2])

end OMA.Aux_mo_294647

open OMA.S_mo_294647 OMA.Aux_mo_294647 in
theorem OMA.solution : type_of% @OMA.S_mo_294647.main := by
  intro n k m hk hm
  have reach (s : Fin n → Bool) (e : walkPos s n = 2 * k - m) : hits s k :=
    crossing hk n le_rfl (by omega)
  apply Nat.card_congr
  refine {
    toFun := fun s => ⟨reflectWalk s.property.1, ?_⟩
    invFun := fun s => ⟨reflectWalk (reach s s.property), again _, ?_⟩
    left_inv := fun s => Subtype.ext (twice s.property.1 _)
    right_inv := fun s => Subtype.ext (twice (reach s s.property) _)
  }
  · have := finish s.property.1
    have := s.property.2
    omega
  · have := finish (reach s s.property)
    have := s.property
    omega
