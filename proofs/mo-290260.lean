import OMAStatements.S_mo_290260
import Mathlib

-- Problem: mo-290260
-- Upstream: https://mathoverflow.net/questions/290260
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct DirectSum


namespace OMA.Aux_mo_290260
open OMA.S_mo_290260 TensorProduct
variable {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
  {B : Type} [CommRing B] [Algebra R B]
  (𝒜 : G → Submodule R B) [GradedRing 𝒜]

lemma homogeneous {g : G} {x : B} (hx : x ∈ 𝒜 g) :
    coact 𝒜 x = x ⊗ₜ[R] Finsupp.single g (1 : R) := by
  simp only [coact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx]
  change (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
    (DirectSum.lof R G (fun i => 𝒜 i) g ⟨x, hx⟩) = _
  simp [DirectSum.toModule_lof]

omit [AddGroup G] in
lemma coord (a : B) (g : G) :
    finsuppScalarRight R R B G (a ⊗ₜ[R] Finsupp.single g (1 : R)) =
      Finsupp.single g a := by
  rw [← finsuppScalarRight_symm_apply_single (S := R), LinearEquiv.apply_symm_apply]

lemma coinv (b : B) : coact 𝒜 b = b ⊗ₜ[R] Finsupp.single (0 : G) (1 : R) ↔ b ∈ 𝒜 0 := by
  refine ⟨fun h => ?_, homogeneous 𝒜⟩
  have H : finsuppScalarRight R R B G (coact 𝒜 b) 0 ∈ 𝒜 0 := by
    clear h
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => simpa only [map_add, Finsupp.add_apply] using (𝒜 0).add_mem hx hy
    | @homogeneous g x =>
      rw [homogeneous 𝒜 x.2, coord]
      by_cases hg : g = 0
      · subst g
        simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hg)]
  rwa [h, coord, Finsupp.single_eq_same] at H

noncomputable def forward : (B ⊗[degZeroSubalgebra 𝒜] B) →ₗ[degZeroSubalgebra 𝒜] (G →₀ B) :=
  (finsuppScalarRight R (degZeroSubalgebra 𝒜) B G).toLinearMap.comp (galoisMap 𝒜)

lemma fw (a : B) {g : G} {b : B} (hb : b ∈ 𝒜 g) :
    forward 𝒜 (a ⊗ₜ[degZeroSubalgebra 𝒜] b) = Finsupp.single g (a * b) := by
  change finsuppScalarRight R (degZeroSubalgebra 𝒜) B G (mulLeftTensor a (coact 𝒜 b)) = _
  rw [homogeneous 𝒜 hb, mulLeftTensor, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← finsuppScalarRight_symm_apply_single (S := degZeroSubalgebra 𝒜), LinearEquiv.apply_symm_apply]

noncomputable def back (s : G → Finset (B × B)) :
    (G →₀ B) →ₗ[degZeroSubalgebra 𝒜] (B ⊗[degZeroSubalgebra 𝒜] B) :=
  Finsupp.lsum (degZeroSubalgebra 𝒜) fun g => ∑ p ∈ s g,
    ((TensorProduct.mk (degZeroSubalgebra 𝒜) B B).flip p.2).comp
      (LinearMap.mulRight (degZeroSubalgebra 𝒜) p.1)

lemma bw (s : G → Finset (B × B)) (g : G) (a : B) :
    back 𝒜 s (Finsupp.single g a) =
      ∑ p ∈ s g, (a * p.1) ⊗ₜ[degZeroSubalgebra 𝒜] p.2 := by
  erw [back, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

lemma balance (a b u v : B) (h : b * u ∈ 𝒜 0) :
    (a * b * u) ⊗ₜ[degZeroSubalgebra 𝒜] v =
      a ⊗ₜ[degZeroSubalgebra 𝒜] (b * (u * v)) := by
  let c : degZeroSubalgebra 𝒜 := ⟨b * u, h⟩
  rw [mul_assoc, mul_comm a, ← mul_assoc b u v]
  exact smul_tmul (R := ↥(degZeroSubalgebra 𝒜)) c a v

end OMA.Aux_mo_290260

open OMA.Aux_mo_290260 OMA.S_mo_290260 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_290260.main := by
  intro R _ G _ _ B _ _ 𝒜 _
  refine ⟨coinv 𝒜, fun hs => ?_⟩
  choose s hm hsum using hs
  have left : Function.LeftInverse (back 𝒜 s) (forward 𝒜) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | @homogeneous g b =>
        rw [fw 𝒜 a b.2, bw]
        calc
          _ = ∑ p ∈ s g, a ⊗ₜ[degZeroSubalgebra 𝒜] ((b : B) * (p.1 * p.2)) := by
            refine Finset.sum_congr rfl fun p hp => balance 𝒜 _ _ _ _ ?_
            simpa using SetLike.GradedMul.mul_mem b.2 (hm g p hp).1
          _ = _ := by rw [← tmul_sum, ← Finset.mul_sum, hsum, mul_one]
  have right : Function.RightInverse (back 𝒜 s) (forward 𝒜) := by
    intro t
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a =>
      rw [bw, map_sum]
      calc
        _ = ∑ p ∈ s g, Finsupp.single g (a * (p.1 * p.2)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [fw 𝒜 _ (hm g p hp).2, mul_assoc]
        _ = _ := by rw [← Finsupp.single_finsetSum, ← Finset.mul_sum, hsum, mul_one]
  refine ⟨fun x y h => left.injective ?_, fun y => ?_⟩
  · exact congrArg (finsuppScalarRight R (degZeroSubalgebra 𝒜) B G) h
  · let e := finsuppScalarRight R (degZeroSubalgebra 𝒜) B G
    exact ⟨back 𝒜 s (e y), e.injective (right (e y))⟩
