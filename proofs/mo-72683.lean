import OMAStatements.S_mo_72683
import Mathlib

-- Problem: mo-72683
-- Upstream: https://mathoverflow.net/questions/72683
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_72683

theorem OMA.solution : type_of% @OMA.S_mo_72683.main := by
  intro n x t d ht
  have tel (f : ℝ → ℝ) (s : Finset (Fin n))
      (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
      f (x + ∑ i ∈ s, d i) - f x =
        ∑ i ∈ s, (f (jumpPathLeft x t d (t i) + d i) - f (jumpPathLeft x t d (t i))) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s h ih =>
      have ha : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
      have down : ∀ j, j < a → j ∈ s := by
        intro j hj
        exact (Finset.mem_insert.mp (hs a (Finset.mem_insert_self _ _) j hj)).resolve_left hj.ne
      have he : Finset.univ.filter (fun j => t j < t a) = s := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht.lt_iff_lt]
        exact ⟨down j, h j⟩
      have hl : jumpPathLeft x t d (t a) = x + ∑ i ∈ s, d i := by
        unfold jumpPathLeft
        rw [he]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hl,
        ← ih (fun i hi j hj => down j (hj.trans (h i hi))), add_comm (d a), ← add_assoc]
      ring
  have total (f : ℝ → ℝ) (T : ℝ) :=
    tel f (Finset.univ.filter (fun i => t i ≤ T))
      (fun i hi j hj => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ht hj).le.trans (Finset.mem_filter.mp hi).2⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have he : Finset.univ.filter (fun i => t i ≤ t k) =
        insert k (Finset.univ.filter (fun i => t i < t k)) := by
      ext i
      simp [ht.le_iff_le, ht.lt_iff_lt, le_iff_eq_or_lt]
    unfold jumpPath jumpPathLeft
    rw [he, Finset.sum_insert (by simp)]
    ring
  · intro f g T
    unfold jumpPath jumpMeasureInt
    rw [total f T, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro T
    unfold jumpPath jumpMeasureInt
    rw [total Real.exp T, ← Finset.sum_add_distrib]
    constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;> rw [Real.exp_add] <;> ring
