import OMAStatements.S_mo_368634
import Mathlib

-- Problem: mo-368634
-- Upstream: https://mathoverflow.net/questions/368634
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_368634
open OMA.S_mo_368634
noncomputable section

abbrev V := ℂ × ℂ
abbrev G := V ≃ₗ[ℂ] V
abbrev H := MonoidAlgebra ℂ G

def rep : G →* Module.End ℂ V where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def σ := MonoidAlgebra.lift ℂ (Module.End ℂ V) G rep
def ρ : H →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).comp (Bialgebra.counitAlgHom ℂ H)
def α : ℂ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V

lemma qt : IsQuasitriangular (1 : H ⊗[ℂ] H) := by
  refine ⟨isUnit_one, ?_, by simp only [map_one, mul_one], by simp only [map_one, mul_one]⟩
  intro h
  rw [one_mul, mul_one]
  exact (Coalgebra.comm_comul ℂ h).symm

lemma delta (g : G) : Bialgebra.comulAlgHom ℂ H (MonoidAlgebra.of ℂ G g) =
    MonoidAlgebra.of ℂ G g ⊗ₜ[ℂ] MonoidAlgebra.of ℂ G g := by
  simp [MonoidAlgebra.of_apply]

lemma braided : BraidedCommAlgebra (1 : H ⊗[ℂ] H) ρ := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro h a b
    induction h using MonoidAlgebra.induction_on with
    | of g =>
      rw [delta]
      simp [tensorAct, TensorProduct.map₂_apply_tmul, ρ]
    | add x y hx hy => simp [hx, hy]
    | smul r x hx => simp [hx]
  · intro a b
    rw [Algebra.TensorProduct.one_def]
    simp [tensorAct, TensorProduct.map₂_apply_tmul, mul_comm]

lemma internal : InternalModule ρ σ α := by
  intro h a v
  induction h using MonoidAlgebra.induction_on with
  | of g =>
    rw [delta]
    simp [tensorAct, TensorProduct.map₂_apply_tmul, ρ, α]
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]

lemma simple : SimpleInternalModule σ α := by
  refine ⟨inferInstance, ?_⟩
  intro W h _
  have stable (g : G) (v : V) (hv : v ∈ W) : g v ∈ W := by
    have t := h (MonoidAlgebra.of ℂ G g) v hv
    rw [σ, MonoidAlgebra.lift_of] at t
    exact t
  have swap (x y : ℂ) (hxy : (x,y) ∈ W) : (y,x) ∈ W :=
    stable (LinearEquiv.prodComm ℂ ℂ ℂ) _ hxy
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨⟨x,y⟩, hxy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have axis (a b : ℂ) (ha : a ≠ 0) (hab : (a,b) ∈ W) : ((1,0) : V) ∈ W := by
    have ht : (-a,b) ∈ W :=
      stable ((LinearEquiv.neg ℂ).prodCongr (LinearEquiv.refl ℂ ℂ)) _ hab
    have hu : a + a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha
    have hs := W.smul_mem (a - -a)⁻¹ (W.sub_mem hab ht)
    simpa [Prod.smul_mk, hu, smul_eq_mul] using hs
  have he : ((1,0) : V) ∈ W := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hn (by rw [hx, hy]; rfl)
      exact axis y x hy (swap x y hxy)
    exact axis x y hx hxy
  apply top_unique
  rintro ⟨a,b⟩ _
  simpa [Prod.smul_mk] using W.add_mem (W.smul_mem a he) (W.smul_mem b (swap 1 0 he))

end
end OMA.Aux_mo_368634

open OMA.Aux_mo_368634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368634.main) := by
  intro h
  have hd := h H 1 qt ℂ ρ braided V σ α internal simple
  norm_num [V, Module.finrank_prod] at hd
