import OMAStatements.S_maximal_ef1_allocation_three_agents_conflict_graphs
import Mathlib
-- ID: maximal-ef1-allocation-three-agents-conflict-graphs
-- UTC: 2026-12-24T10:52:39Z
-- SHA: 592e224141eea711bf376e76db770abc839ff1aa
-- Model: GPT-6
-- Missing step: handle free goods compatible only with envied bundles.
open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

theorem OMA.partial_1 {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 v A ∧
      ∀ u, (∀ i, u ∉ A i) → ∀ k, (∀ i, ∑ h ∈ A k, v i h ≤ ∑ h ∈ A i, v i h) →
        ∃ w ∈ A k, G.Adj u w := by
  classical
  let S := Finset.univ.filter (fun A : Fin 3 → Finset (Fin m) => IsFeasible G A ∧ IsEF1 v A)
  have hn : S.Nonempty := by
    exact ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ IsFeasible, IsEF1]⟩⟩
  obtain ⟨A, ha, opt⟩ := Finset.exists_max_image S (fun A => ∑ i, (A i).card) hn
  obtain ⟨f,e⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨A, f, e, ?_⟩
  intro u hu k hk
  by_contra! h
  let B := Function.update A k (insert u (A k))
  have bk : B k = insert u (A k) := Function.update_self ..
  have bo : ∀ i, i ≠ k → B i = A i := fun i hi => Function.update_of_ne hi .. 
  have sub : ∀ i, A i ⊆ B i := by
    intro i
    by_cases hi : i = k
    · subst i
      rw [bk]
      exact Finset.subset_insert ..
    · rw [bo i hi]
  have bf : IsFeasible G B := by
    constructor
    · intro i j hij
      by_cases hi : i = k
      · subst i
        rw [bk, bo j hij.symm]
        exact Finset.disjoint_insert_left.mpr ⟨hu j, f.1 _ _ hij⟩
      rw [bo i hi]
      by_cases hj : j = k
      · subst j
        rw [bk]
        exact Finset.disjoint_insert_right.mpr ⟨hu i, f.1 _ _ hij⟩
      rw [bo j hj]
      exact f.1 i j hij
    · intro i
      by_cases hi : i = k
      · subst i
        rw [bk]
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · exact G.loopless.irrefl _
        · exact h _ hy
        · exact fun a => h _ hxx a.symm
        · exact f.2 _ _ hxx _ hy
      rw [bo i hi]
      exact f.2 i
  have be : IsEF1 v B := by
    intro i j
    have le : ∑ x ∈ A i, v i x ≤ ∑ x ∈ B i, v i x :=
      Finset.sum_le_sum_of_subset_of_nonneg (sub i) (fun x _ _ => hv i x)
    by_cases hj : j = k
    · subst j
      rw [bk]
      exact Or.inr ⟨u, Finset.mem_insert_self .., by rw [Finset.erase_insert (hu k)]; exact (hk i).trans le⟩
    rw [bo j hj]
    rcases e i j with z | ⟨x,hx,l⟩
    · exact Or.inl z
    exact Or.inr ⟨x,hx,l.trans le⟩
  apply (opt B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bf, be⟩)).not_gt
  apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (sub i))
  exact ⟨k, Finset.mem_univ _, by simp [bk, hu k]⟩
#print axioms OMA.partial_1
