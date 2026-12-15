import OMAStatements.S_mo_429811
import Mathlib

-- Problem: mo-429811
-- Upstream: https://mathoverflow.net/questions/429811
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_429811
open OMA.S_mo_429811
variable {A : Type*} [Ring A]

def conjugate [Algebra ℂ A] (u v : A) (h : u * v = 1) (k : v * u = 1) :
    A ≃ₐ[ℂ] A where
  toFun a := u * a * v
  invFun a := v * a * u
  left_inv a := by dsimp only; rw [mul_assoc u a v, ← mul_assoc v u, k, one_mul, mul_assoc, k, mul_one]
  right_inv a := by dsimp only; rw [mul_assoc v a u, ← mul_assoc u v, h, one_mul, mul_assoc, h, mul_one]
  map_mul' a b := by simp only [mul_assoc, ← mul_assoc v u, k, one_mul]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, h, mul_one]

variable [Algebra ℝ A]

lemma invs (x : A) (hx : x * x = 1) :
    (1 + 1 + x) * ((3 : ℝ)⁻¹ • (1 + 1 - x)) = 1 ∧
    ((3 : ℝ)⁻¹ • (1 + 1 - x)) * (1 + 1 + x) = 1 := by
  have e : (3 : ℝ) • (1 : A) = 1 + 1 + 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [mul_smul_comm, smul_mul_assoc]
  constructor <;> apply (inv_smul_eq_iff₀ (by norm_num : (3 : ℝ) ≠ 0)).2 <;>
    rw [e] <;> simp only [mul_add, add_mul, mul_sub, sub_mul, hx, mul_one, one_mul] <;> abel

lemma different [Nontrivial A] (x y : A) (hx : x * x = 1) (hy : y * y = 1)
    (hc : y * x = -(x * y)) :
    (1 + 1 + x) * y * ((3 : ℝ)⁻¹ • (1 + 1 - x)) ≠
    (3 : ℝ)⁻¹ • (1 + 1 - x) * (y * (1 + 1 + x)) := by
  rw [mul_smul_comm, smul_mul_assoc, ne_eq, smul_right_inj (by norm_num : (3 : ℝ)⁻¹ ≠ 0)]
  intro h
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hc] at h
  have hz : (8 : ℝ) • (x * y) = 0 := by
    rw [show (8 : ℝ) = 1+1+1+1+1+1+1+1 by norm_num]
    simp only [add_smul, one_smul]
    convert sub_eq_zero.mpr h using 1
    abel
  have hz' := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have he : x * (x * y) * y = 1 := by rw [← mul_assoc, hx, one_mul, hy]
  simp [hz'] at he

end OMA.Aux_mo_429811

open OMA.S_mo_429811 OMA.Aux_mo_429811 CliffordAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_429811.main := by
  intro H _ _ _ _ hinf
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ H
  have : Infinite s := by
    by_contra! h
    let := Fintype.ofFinite s
    exact hinf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨i, j, hij⟩ := exists_pair_ne s
  have ho : (quadratic H).IsOrtho (b i) (b j) := by
    change inner ℝ (b i + b j) (b i + b j) = inner ℝ (b i) (b i) + inner ℝ (b j) (b j)
    simp only [zero_add, add_zero, inner_add_left, inner_add_right, b.orthonormal.2 hij, b.orthonormal.2 hij.symm]
  let x := ι (quadratic H) (b i)
  let y := ι (quadratic H) (b j)
  have sq (k : s) : ι (quadratic H) (b k) * ι (quadratic H) (b k) = 1 := by
    rw [ι_sq_scalar, show quadratic H (b k) = 1 from
      (real_inner_self_eq_norm_sq (b k)).trans (by rw [b.orthonormal.1 k, one_pow]), map_one]
  let u := 1 + 1 + x
  let v := (3 : ℝ)⁻¹ • (1 + 1 - x)
  let g : CliffordAlgebra (quadratic H) →ₐ[ℝ] ComplexClifford H :=
    Algebra.TensorProduct.includeRight
  have h : g u * g v = 1 := by rw [← map_mul, (invs x (sq i)).1, map_one]
  have k : g v * g u = 1 := by rw [← map_mul, (invs x (sq i)).2, map_one]
  refine ⟨conjugate _ _ h k, ⟨g y, ?_⟩, ?_⟩
  · have hs (a : CliffordAlgebra (quadratic H)) : cliffordStar H (g a) = g (reverse a) := by
      simp [g, cliffordStar]
    have hg : Function.Injective g :=
      Algebra.TensorProduct.includeRight_injective (algebraMap ℝ ℂ).injective
    change g u * cliffordStar H (g y) * g v ≠ cliffordStar H (g u * g y * g v)
    rw [hs, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hs, reverse.map_mul, reverse.map_mul]
    apply hg.ne
    simp only [u, v, x, y, map_add, map_sub, map_smul, reverse.map_one, reverse_ι]
    exact different x y (sq i) (sq j) (by unfold x y; rw [ι_mul_ι_comm_of_isOrtho ho, neg_neg])
  · intro n
    let := n.toNormedRing
    exact (continuous_const.mul continuous_id).mul continuous_const
