import OMAStatements.S_mo_268310
import Mathlib

-- Problem: mo-268310
-- Upstream: https://mathoverflow.net/questions/268310
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal Ordinal OMA.S_mo_268310

theorem OMA.solution : type_of% @OMA.S_mo_268310.main := by
  intro α hα
  have hc : ℵ₀ < ((#α) ^ ℵ₀).ord.cof :=
    lt_cof_ord_power le_rfl (one_lt_aleph0.trans_le hα)
  have he : #(CountableSubsets α) = (#α) ^ ℵ₀ := by
    apply le_antisymm
    · have h := mk_bounded_set_le α ℵ₀
      rw [max_eq_left hα] at h
      exact le_trans (mk_subtype_le_of_subset fun _ hs => le_of_eq hs) h
    · have hp : #(ℕ × α) ≤ #α := by
        rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_nat, aleph0_mul_eq hα]
      obtain ⟨e⟩ := hp
      let g (f : ℕ → α) (n : ℕ) := e (n, f n)
      have hg (f : ℕ → α) : Function.Injective (g f) := by
        intro i j hij
        exact congrArg Prod.fst (e.injective hij)
      let F : (ℕ → α) → CountableSubsets α := fun f =>
        ⟨Set.range (g f), (mk_range_eq _ (hg f)).trans mk_nat⟩
      have hF : Function.Injective F := by
        intro f k h
        have hr : Set.range (g f) = Set.range (g k) := congrArg Subtype.val h
        funext n
        have hn : g f n ∈ Set.range (g k) := hr ▸ Set.mem_range_self n
        obtain ⟨m, hm⟩ := hn
        have hm' : (m, k m) = (n, f n) := e.injective hm
        obtain ⟨rfl, hk⟩ := Prod.mk.inj hm'
        exact hk.symm
      simpa only [mk_arrow, Cardinal.lift_id, mk_nat] using mk_le_of_injective hF
  refine ⟨he, hc, ?_, ?_, ?_⟩
  · change ¬ #(Set.univ : Set (CountableSubsets α)) < (#α) ^ ℵ₀
    rw [mk_univ, he]
    exact lt_irrefl _
  · intro X Y hXY hY
    exact (mk_le_mk_of_subset hXY).trans_lt hY
  · intro f hf
    have ht := hc.trans_le (cof_ord_le _)
    apply (mk_iUnion_le f).trans_lt
    rw [mk_nat]
    exact Cardinal.mul_lt_of_lt ht.le ht
      (Cardinal.iSup_lt_of_lt_cof_ord (by rwa [mk_nat]) hf)
