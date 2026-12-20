import OMAStatements.S_mo_321695
import Mathlib

-- Problem: mo-321695
-- Upstream: https://mathoverflow.net/questions/321695
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_321695 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321695.main) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let r : SL2Zp 3 →* SpecialLinearGroup (Fin 2) (ZMod 3) :=
    SpecialLinearGroup.map PadicInt.toZMod
  let H := r.ker
  have : H.FiniteIndex := by unfold H; infer_instance
  have hn : (-1 : SL2Zp 3) ∉ H := by
    intro he
    change r (-1) = 1 at he
    have e := congrArg (fun a : SpecialLinearGroup (Fin 2) (ZMod 3) =>
      (a : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) he
    simp [r, SpecialLinearGroup.map_apply_coe] at e
    revert e
    decide
  let ρ := (pi 3 1).comp (incl 3)
  have hc : ρ (-1) = 1 := by
    have hi : incl 3 (-1) = -1 := by
      apply Subtype.ext
      ext i j
      simp [incl, SpecialLinearGroup.map_apply_coe, Matrix.one_apply, apply_ite]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change f.val (g * incl 3 (-1)) = f.val g
    rw [hi, mul_neg_one, ← neg_one_mul g]
    have hb : (-1 : G 3) ∈ Borel 3 := by simp [OMA.S_mo_321695.Borel]
    rw [f.property.2 _ hb, show chi 3 1 (-1) = 1 by simp [chi], one_mul]
  let L := H ⊔ ρ.ker
  have hl : H < L := by
    refine lt_of_le_not_ge le_sup_left fun he => hn (he ?_)
    exact (show ρ.ker ≤ L from le_sup_right) hc
  have eq : (Representation.invariants (ρ.comp H.subtype)) = (Representation.invariants (ρ.comp L.subtype)) := by
    ext f
    rw [Representation.mem_invariants, Representation.mem_invariants]
    constructor
    · intro hf x
      let S : Subgroup (SL2Zp 3) :=
        { carrier := {g | ρ g f = f}
          one_mem' := by simp
          mul_mem' := by
            intro a b ha hb
            change ρ a f = f at ha
            change ρ b f = f at hb
            change ρ (a * b) f = f
            rw [map_mul, Module.End.mul_apply, hb, ha]
          inv_mem' := by
            intro a ha
            change ρ a f = f at ha
            change ρ a⁻¹ f = f
            calc
              _ = ρ a⁻¹ (ρ a f) := congrArg (ρ a⁻¹) ha.symm
              _ = f := by rw [← Module.End.mul_apply, ← map_mul]; simp }
      have hs : L ≤ S := by
        refine sup_le (fun a ha => hf ⟨a, ha⟩) ?_
        intro a ha
        change ρ a f = f
        rw [show ρ a = 1 from ha]
        rfl
      exact hs x.property
    · exact fun hf x => hf ⟨x.val, hl.le x.property⟩
  have d : ∀ K : Subgroup (SL2Zp 3), K.FiniteIndex →
      Module.rank ℂ (Representation.invariants (ρ.comp K.subtype)) = (K.index : Cardinal) :=
    h 3 1 (Or.inl ⟨norm_one, by norm_num⟩)
  have e := d H inferInstance
  rw [eq, d L (Subgroup.finiteIndex_of_le hl.le)] at e
  exact (Subgroup.index_strictAnti hl).ne (Nat.cast_injective e)
