import OMAStatements.S_mo_474120
import Mathlib

-- Problem: mo-474120
-- Upstream: https://mathoverflow.net/questions/474120
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_474120.main := by
  intro F _ _ _ f hf
  let p : F[X] := X ^ Fintype.card F - X
  let d := EuclideanDomain.gcd f p
  have hm : p.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hs : p.Splits := by
    unfold p
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hdp : d ∣ p := EuclideanDomain.gcd_dvd_right _ _
  have he : (∃ a : F, f.eval a = 0) ↔ 1 ≤ d.natDegree := by
    constructor
    · rintro ⟨a, ha⟩
      have hd : X - C a ∣ d := by
        apply EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr ha)
        simp [dvd_iff_isRoot, IsRoot, p, FiniteField.pow_card]
      simpa using natDegree_le_of_dvd hd (ne_zero_of_dvd_ne_zero hf hdf)
    · intro h
      obtain ⟨a, ha⟩ := (hs.of_dvd hm.ne_zero hdp).exists_eval_eq_zero
        (ne_of_gt (natDegree_pos_iff_degree_pos.mp h))
      exact ⟨a, dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans hdf)⟩
  exact ⟨he, he.trans ⟨not_isUnit_of_natDegree_pos d,
    fun h => natDegree_pos_of_not_isUnit_of_dvd_monic hm h hdp⟩⟩
