import OMAStatements.S_mo_414492
import Mathlib

-- Problem: mo-414492
-- Upstream: https://mathoverflow.net/questions/414492
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open MvPolynomial


open OMA.S_mo_414492
namespace OMA.Aux_mo_414492
variable {F I : Type} [Field F] [Fintype I] {d k : ℕ}

lemma factor (A : Sq d F) :
    ∃ B : Matrix (Fin d) (Fin A.rank) F, ∃ D : Matrix (Fin A.rank) (Fin d) F,
      B * D = A := by
  let V := LinearMap.range A.mulVecLin
  let b := Module.finBasis F V
  let e := Pi.basisFun F (Fin d)
  refine ⟨LinearMap.toMatrix b e V.subtype, LinearMap.toMatrix e b A.mulVecLin.rangeRestrict, ?_⟩
  exact (LinearMap.toMatrix_comp e b e V.subtype A.mulVecLin.rangeRestrict).symm.trans
    (LinearMap.toMatrix'_toLin' A)

lemma proper [IsAlgClosed F] {σ : Type} [Finite σ] (J : Ideal (MvPolynomial σ F)) :
    1 ∉ J ↔ (zeroLocus F J).Nonempty := by
  constructor
  · intro h
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hr := vanishingIdeal_zeroLocus_eq_radical (K := F) J
    rw [he, vanishingIdeal_empty] at hr
    have hm : (1 : MvPolynomial σ F) ∈ J.radical := by rw [← hr]; trivial
    obtain ⟨n, hn'⟩ := hm
    exact h (by simpa using hn')
  · rintro ⟨z, hz⟩ h
    have := mem_zeroLocus_iff.mp hz 1 h
    simp at this

lemma specialize (f : MvPolynomial I F) (r : I → Fin (k+1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (discrepancy f d r) =
      pencil (d := d) (products r z) - f := by
  have hc : (eval z).comp (C : F →+* MvPolynomial (Params d r) F) = RingHom.id F :=
    RingHom.ext fun x => eval_C x
  unfold discrepancy pencil
  rw [map_sub, MvPolynomial.map_map, hc, MvPolynomial.map_id, RingHom.map_det]
  congr 2
  ext a b
  simp [products, Matrix.mul_apply]

lemma criterion [IsAlgClosed F] (f : MvPolynomial I F) (r : I → Fin (k+1)) :
    (1 : MvPolynomial (Params d r) F) ∉ testIdeal f d r ↔
      ∃ z : Params d r → F, pencil (d := d) (products r z) = f := by
  rw [proper]
  unfold testIdeal
  rw [zeroLocus_span]
  apply exists_congr
  intro z
  rw [← sub_eq_zero, ← specialize]
  let p := discrepancy f d r
  constructor
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [coeff_map, coeff_zero]
    by_cases hm : m ∈ p.support
    · exact h _ ⟨m, hm, rfl⟩
    · change eval z (coeff m p) = 0
      rw [notMem_support_iff.mp hm, map_zero]
  · rintro h _ ⟨m, _, rfl⟩
    exact (coeff_map (eval z) _ _).symm.trans (by rw [h, coeff_zero])

end OMA.Aux_mo_414492
open OMA.Aux_mo_414492

theorem OMA.solution : type_of% @OMA.S_mo_414492.main := by
  intro F I _ _ _ f d k
  constructor
  · rintro ⟨A, hA, hf⟩
    let r : I → Fin (k+1) := fun i => ⟨(A i).rank, Nat.lt_succ_of_le (hA i)⟩
    choose B D h using fun i => factor (A i)
    let z : Params d r → F := fun ⟨i, t⟩ => Sum.elim
      (fun x => B i x.1 x.2) (fun x => D i x.1 x.2) t
    refine ⟨r, (criterion f r).mpr ⟨z, ?_⟩⟩
    have he : products (d := d) r z = A := funext h
    rw [he, hf]
  · rintro ⟨r, hr⟩
    obtain ⟨z, hz⟩ := (criterion f r).mp hr
    refine ⟨products r z, fun i => ?_, hz⟩
    unfold products
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_width _).trans (Nat.le_of_lt_succ (r i).isLt))
