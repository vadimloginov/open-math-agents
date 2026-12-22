import OMAStatements.S_mo_391321
import Mathlib

-- ID: mo-391321
-- UTC: 2026-12-22T17:50:50Z
-- SHA: cbc8a7c4c0d2168d04583d8236e07d330058f3af
-- Upstream: 24daa73381595fbd0122a4d30b8f024780172466
-- Model: GPT-6

-- For a finite-kernel map to a residually finite group with a torsion-free
-- finite-index subgroup, the lattice obstruction is exactly failure of
-- residual finiteness. It remains to construct such a non-residually finite
-- uniform lattice in a simply connected semisimple Lie group.
theorem OMA.partial_1 {Γ Q : Type*} [Group Γ] [Group Q] [Group.ResiduallyFinite Q]
    (f : Γ →* Q) [Finite f.ker] (K : Subgroup Q) [K.FiniteIndex]
    (ht : ∀ q ∈ K, IsOfFinOrder q → q = 1) :
    (∀ H : Subgroup Γ, H.FiniteIndex → ∃ h : H, h ≠ 1 ∧ IsOfFinOrder h) ↔
      ¬ Group.ResiduallyFinite Γ := by
  classical
  have pull (L : Subgroup Q) [L.FiniteIndex] : (L.comap f).FiniteIndex :=
    ⟨by
      rw [Subgroup.index_comap]
      intro h
      have e := Subgroup.relIndex_eq_zero_of_le_right (show f.range ≤ ⊤ from le_top) h
      rw [Subgroup.relIndex_top_right] at e
      exact Subgroup.FiniteIndex.index_ne_zero e⟩
  constructor
  · intro bad rf
    let S := {x : f.ker // x ≠ 1}
    have sep (x : S) : ∃ H : Subgroup Γ, H.FiniteIndex ∧ (x.val.val : Γ) ∉ H :=
      Group.residuallyFinite_iff_exists_finiteIndex.mp rf _ (fun h => x.property (Subtype.ext h))
    choose H hi hn using sep
    let J := K.comap f ⊓ ⨅ x, H x
    have : (⨅ x, H x).FiniteIndex := Subgroup.finiteIndex_iInf hi
    have : (K.comap f).FiniteIndex := pull K
    obtain ⟨h,ne,fin⟩ := bad J (by unfold J; infer_instance)
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    have hp : (h.val : Γ)^m = 1 := congrArg J.subtype he
    have hf : f h.val = 1 := ht _ h.property.1
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow,hp,map_one]⟩)
    let x : S := ⟨⟨h.val,hf⟩, fun e => ne (Subtype.ext (congrArg f.ker.subtype e))⟩
    exact hn x (Subgroup.mem_iInf.mp h.property.2 x)
  · intro nr H hi
    rw [Group.residuallyFinite_iff_forall_finiteIndex] at nr
    push Not at nr
    obtain ⟨g,hg,hne⟩ := nr
    have fg : f g = 1 := Group.residuallyFinite_iff_forall_finiteIndex.mp
      inferInstance _ (fun L _ => @hg (L.comap f) (pull L))
    let x : f.ker := ⟨g,fg⟩
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
    refine ⟨⟨g,@hg H hi⟩, fun e => hne (congrArg H.subtype e),
      isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩⟩
    exact Subtype.ext (congrArg f.ker.subtype he)
