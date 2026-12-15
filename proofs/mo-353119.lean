import OMAStatements.S_mo_353119
import Mathlib

-- Problem: mo-353119
-- Upstream: https://mathoverflow.net/questions/353119
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_353119
open OMA.S_mo_353119 MvPolynomial
noncomputable section

def line (a : Base) : FamilyRing 2 := X 0 - C a * X 1
def substX (a : Base) : FamilyRing 2 →ₐ[Base] FamilyRing 2 :=
  bind₁ fun i => if i = 0 then C a * X 1 else X i

lemma kernel (a : Base) (p : FamilyRing 2) :
    substX a p = 0 ↔ line a ∣ p := by
  let J := Ideal.span {line a}
  let q := Ideal.Quotient.mkₐ Base J
  have h : q (line a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [line, map_sub, sub_eq_zero] at h
  have he : q.comp (substX a) = q := by
    ext i
    fin_cases i <;> simp [substX, h]
  constructor
  · intro hp
    apply Ideal.mem_span_singleton.mp
    change p ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]
  · rintro ⟨r, rfl⟩
    simp [line, substX]

def family : Ideal (FamilyRing 2) :=
  Ideal.span {X 0 * line Polynomial.X}

lemma membership (p : FamilyRing 2) :
    p ∈ family ↔ substX 0 p = 0 ∧ substX Polynomial.X p = 0 := by
  rw [family, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [line, substX]
  · rintro ⟨h, k⟩
    rw [kernel, line, map_zero, zero_mul, sub_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [map_mul] at k
    have ne : substX Polynomial.X (X 0) ≠ 0 := by
      simp [substX, X_ne_zero, Polynomial.X_ne_zero]
    exact mul_dvd_mul_left _ ((kernel _ _).mp ((mul_eq_zero.mp k).resolve_left ne))

lemma flat : Module.Flat Base (FamilyRing 2 ⧸ family) := by
  have : Module.IsTorsionFree Base (FamilyRing 2 ⧸ family) := by
    constructor
    intro r hr x y h
    change r • x = r • y at h
    obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective Base family (x - y)
    have hz : r • (x - y) = 0 := by rw [smul_sub, h, sub_self]
    rw [← hp, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      membership] at hz
    apply sub_eq_zero.mp
    rw [← hp, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, membership]
    simpa [map_smul, Algebra.smul_def, algebraMap_eq, C_ne_zero, hr.ne_zero] using hz
  infer_instance

lemma radical : family.IsRadical := by
  rintro p ⟨n, hn⟩
  rw [membership, map_pow, map_pow] at hn
  exact (membership p).mpr ⟨eq_zero_of_pow_eq_zero hn.1, eq_zero_of_pow_eq_zero hn.2⟩

lemma homogeneous : IsHomogeneousIdeal family := by
  let : GradedAlgebra (homogeneousSubmodule (Fin 2) Base) := MvPolynomial.gradedAlgebra
  apply Ideal.homogeneous_span
  rintro p (rfl : p = _)
  exact ⟨2, (isHomogeneous_X Base _).mul
    ((isHomogeneous_X Base _).sub ((isHomogeneous_X Base _).C_mul Polynomial.X))⟩

lemma fiber_eq (c : ℂ) : fiber family c =
    Ideal.span {X 0 * (X 0 - C c * X 1)} := by
  simp [fiber, family, line, Ideal.map_span]

def scale (c : ℂ) : FiberRing 2 →ₐ[ℂ] FiberRing 2 :=
  bind₁ fun i => if i = 1 then C c * X 1 else X i

def equiv (c : ℂ) (hc : c ≠ 0) : FiberRing 2 ≃ₐ[ℂ] FiberRing 2 :=
  AlgEquiv.ofAlgHom (scale c) (scale c⁻¹)
    (by ext i; fin_cases i <;> simp [scale, ← mul_assoc]; rw [← map_mul]; simp [hc])
    (by ext i; fin_cases i <;> simp [scale, ← mul_assoc]; rw [← map_mul]; simp [hc])

def toFiber (c : ℂ) (hc : c ≠ 0) :
    (FiberRing 2 ⧸ fiber family 1) ≃ₐ[ℂ] (FiberRing 2 ⧸ fiber family c) :=
  Ideal.quotientEquivAlg _ _ (equiv c hc) (by
    rw [fiber_eq, fiber_eq, Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {scale c _}
    simp [scale])

lemma impossible : ¬ HasGroebnerFibers family := by
  rintro ⟨J, K, _, hK, _, ⟨e⟩, _⟩
  let x : FiberRing 2 := X 0
  let q := Ideal.Quotient.mk (fiber family 0)
  have hx : q x ^ 2 = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simp [fiber_eq, x, pow_two]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e (q x))
  have hk : p ∈ K := by
    apply hK
    refine ⟨2, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_pow, hp, ← map_pow, hx, map_zero]
  have hz : q x = 0 := e.injective (by rw [← hp, map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hk)
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  simp only [fiber_eq, map_zero, zero_mul, sub_zero, Ideal.mem_span_singleton] at hm
  obtain ⟨p, hp⟩ := hm
  have he : 1 = x * p := mul_left_cancel₀ (show x ≠ 0 from X_ne_zero _)
    (by rw [mul_one, ← mul_assoc]; exact hp)
  simpa [x] using congrArg (eval (fun _ => (0 : ℂ))) he

end
end OMA.Aux_mo_353119

open OMA.Aux_mo_353119 in
theorem OMA.solution : type_of% @OMA.S_mo_353119.main := by
  exact ⟨2, family, ⟨homogeneous, radical, flat, fun c d hc hd =>
    ⟨(toFiber c hc).symm.trans (toFiber d hd)⟩⟩, impossible⟩
