import OMAStatements.S_mo_482832
import Mathlib

-- Problem: mo-482832
-- Upstream: https://mathoverflow.net/questions/482832
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_482832
open CategoryTheory OMA.S_mo_482832

theorem thin {G X : Type} [Group G] [MulAction G X] {a b : HomotopyFiber G X}
    (f g : a ⟶ b) : f = g :=
  Subtype.ext (mul_right_cancel (f.2.2.trans g.2.2.symm))

end OMA.Aux_mo_482832

open CategoryTheory OMA.S_mo_482832 OMA.Aux_mo_482832 in
theorem OMA.solution : type_of% @OMA.S_mo_482832.main := by
  intro G X _ _
  let F : HomotopyFiber G X ⥤ Discrete X :=
    { obj := fun p => Discrete.mk (p.g⁻¹ • p.x)
      map := fun {a b} f => eqToHom (by
        obtain ⟨h, hx, hg⟩ := f
        rw [← hx, ← hg, mul_inv_rev, mul_smul, inv_smul_smul])
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let H : Discrete X ⥤ HomotopyFiber G X := Discrete.functor (fun x => ⟨x, 1⟩)
  let η : 𝟭 (HomotopyFiber G X) ≅ F ⋙ H :=
    NatIso.ofComponents (fun p =>
      { hom := ⟨p.g⁻¹, rfl, inv_mul_cancel p.g⟩
        inv := ⟨p.g, smul_inv_smul p.g p.x, mul_one p.g⟩
        hom_inv_id := thin _ _
        inv_hom_id := thin _ _ }) (by intros; apply thin)
  let ε : H ⋙ F ≅ 𝟭 (Discrete X) :=
    NatIso.ofComponents (fun x => eqToIso (by
      change Discrete.mk ((1 : G)⁻¹ • x.as) = x
      rw [show (1 : G)⁻¹ = 1 from (mul_one _).symm.trans (inv_mul_cancel _), one_smul])) (by intros; apply Subsingleton.elim)
  exact ⟨CategoryTheory.Equivalence.mk F H η ε, fun _ => rfl, fun _ => rfl⟩
