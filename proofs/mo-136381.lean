import OMAStatements.S_mo_136381
import Mathlib

-- Problem: mo-136381
-- Upstream: https://mathoverflow.net/questions/136381
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_136381.main := by
  intro G _ N H _ h
  have hn : H ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
  let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hn)
  let f : SemidirectProduct N H φ →* ↥(N ⊔ H) :=
    (SemidirectProduct.monoidHomSubgroup hn).codRestrict (N ⊔ H) fun x =>
      Subgroup.mem_sup_of_normal_left.mpr ⟨_, x.left.property, _, x.right.property, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply SemidirectProduct.equivProd.injective
      exact Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr h)
        (a₁ := (a.left, a.right)) (a₂ := (b.left, b.right)) (congrArg Subtype.val hab)
    · intro x
      obtain ⟨n, hn', y, hy, he⟩ := Subgroup.mem_sup_of_normal_left.mp x.property
      exact ⟨⟨⟨n, hn'⟩, ⟨y, hy⟩⟩, Subtype.ext he⟩
  exact ⟨φ, MulEquiv.ofBijective f hf, fun _ _ => rfl, fun _ _ => rfl⟩
