import OMAStatements.S_mo_291168
import Mathlib

-- Problem: mo-291168
-- Upstream: https://mathoverflow.net/questions/291168
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux291168
open MeasureTheory Complex

section fin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {n : ℕ}

lemma quad_eq {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = n) (x : E) :
    (inner ℂ x (T x)).re = ∑ j, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hn x j]
  simp only [RCLike.inner_apply, RCLike.ofReal_eq_complex_ofReal]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma norm_eq' {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ j, ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.norm_map, EuclideanSpace.norm_sq_eq]

lemma eig_mono {S T : E →ₗ[ℂ] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n)
    (h : ∀ x, (inner ℂ x (S x)).re ≤ (inner ℂ x (T x)).re) (i : Fin n) :
    hS.eigenvalues hn i ≤ hT.eigenvalues hn i := by
  let f : E →ₗ[ℂ] ({j : Fin n // j ≠ i} → ℂ) := LinearMap.pi fun j =>
    if i < j.1 then (LinearMap.proj j.1 : (Fin n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap ∘ₗ
          (hS.eigenvectorBasis hn).repr.toLinearEquiv.toLinearMap
    else (LinearMap.proj j.1 : (Fin n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap ∘ₗ
          (hT.eigenvectorBasis hn).repr.toLinearEquiv.toLinearMap
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    have hi := i.2
    rw [hn, Module.finrank_fintype_fun_eq_card]
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hf : ∀ j, (hj : j ≠ i) → f x ⟨j, hj⟩ = 0 := fun j hj => by
    rw [LinearMap.mem_ker.1 hx]; rfl
  have h1 : ∀ j, i < j → (hS.eigenvectorBasis hn).repr x j = 0 := fun j hj => by
    have := hf j hj.ne'
    simpa [f, hj] using this
  have h2 : ∀ j, j < i → (hT.eigenvectorBasis hn).repr x j = 0 := fun j hj => by
    have := hf j hj.ne
    simpa [f, not_lt.2 hj.le] using this
  have a1 : hS.eigenvalues hn i * ‖x‖ ^ 2 ≤ (inner ℂ x (S x)).re := by
    rw [quad_eq hS hn, norm_eq' hS hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge i j with hj | hj
    · simp [h1 j hj]
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn hj) (by positivity)
  have a2 : (inner ℂ x (T x)).re ≤ hT.eigenvalues hn i * ‖x‖ ^ 2 := by
    rw [quad_eq hT hn, norm_eq' hT hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge j i with hj | hj
    · simp [h2 j hj]
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hj) (by positivity)
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (a1.trans ((h x).trans a2)) hpos

lemma approx_eig {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = n)
    (e δ : ℝ) (hδ : 0 ≤ δ) (v : E) (hv : v ≠ 0) (h : ‖T v - (e : ℂ) • v‖ ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2) :
    ∃ i, |hT.eigenvalues hn i - e| ≤ δ := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  rw [norm_eq' hT hn (T v - (e : ℂ) • v), norm_eq' hT hn v, Finset.mul_sum] at h
  rw [norm_eq' hT hn v] at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine absurd h (not_le.2 (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩)) <;>
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hT.eigenvectorBasis_apply_self_apply hn,
      smul_eq_mul, ← sub_mul, norm_mul, mul_pow, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hcon j).le 2) (by positivity)
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hcon i) hδ (by norm_num))
      (lt_of_le_of_ne (by positivity) (Ne.symm hi))

lemma meas_bound {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (δ t : ℝ) (hδ : 0 ≤ δ)
    (hle : ∀ x, (inner ℂ x (A x)).re ≤ (inner ℂ x (B x)).re)
    (htr : (LinearMap.trace ℂ E (B - A)).re = t) (S : Set ℝ)
    (hS : ∀ e ∈ S, ∃ (T : E →ₗ[ℂ] E) (_ : T.IsSymmetric) (e' : ℝ) (v : E), v ≠ 0 ∧
      T v = (e' : ℂ) • v ∧ |e' - e| ≤ δ ∧
      (∀ x, (inner ℂ x (A x)).re ≤ (inner ℂ x (T x)).re) ∧
      (∀ x, (inner ℂ x (T x)).re ≤ (inner ℂ x (B x)).re)) :
    volume S ≤ ENNReal.ofReal (t + 2 * n * δ) := by
  have hsub : S ⊆ ⋃ i : Fin n, Set.Icc (hA.eigenvalues hn i - δ) (hB.eigenvalues hn i + δ) := by
    intro e he
    obtain ⟨T, hT, e', v, hv, hTv, hee, h1, h2⟩ := hS e he
    obtain ⟨i, hi⟩ := approx_eig hT hn e' 0 le_rfl v hv (by simp [hTv])
    have hi' : hT.eigenvalues hn i = e' := by
      have := abs_nonpos_iff.1 hi; linarith
    have m1 := eig_mono hA hT hn h1 i
    have m2 := eig_mono hT hB hn h2 i
    have := abs_le.1 hee
    exact Set.mem_iUnion.2 ⟨i, by constructor <;> linarith⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    have e1 : (LinearMap.trace ℂ E B).re = ∑ i, hB.eigenvalues hn i := by
      rw [hB.trace_eq_sum_eigenvalues hn]; simp
    have e2 : (LinearMap.trace ℂ E A).re = ∑ i, hA.eigenvalues hn i := by
      rw [hA.trace_eq_sum_eigenvalues hn]; simp
    rw [map_sub, Complex.sub_re, e1, e2] at htr
    rw [← htr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
    linarith
  · intro i _
    have := eig_mono hA hB hn hle i
    linarith
end fin

lemma approx_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (e : ℝ) (he : (e : ℂ) ∈ spectrum ℂ T)
    (ε : ℝ) (hε : 0 < ε) : ∃ ψ : H, ‖T ψ - (e : ℂ) • ψ‖ < ε * ‖ψ‖ := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  apply he
  let S : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) e - T
  have hSa : ∀ x, S x = (e : ℂ) • x - T x := fun x => by
    simp [S, Algebra.algebraMap_eq_smul_one]
  have hSself : IsSelfAdjoint S := by
    refine IsSelfAdjoint.sub ?_ hT
    rw [Algebra.algebraMap_eq_smul_one]
    refine IsSelfAdjoint.smul ?_ (IsSelfAdjoint.one _)
    simp [isSelfAdjoint_iff]
  have hb : ∀ x, ε * ‖x‖ ≤ ‖S x‖ := fun x => by
    rw [hSa, norm_sub_rev]; exact hcon x
  have hanti : AntilipschitzWith (Real.toNNReal ε⁻¹) S := by
    refine S.antilipschitz_of_bound fun x => ?_
    rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
    exact hb x
  change IsUnit S
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, _, hanti⟩
  rw [Submodule.topologicalClosure_eq_top_iff, S.orthogonal_range, hSself.adjoint_eq,
    LinearMap.ker_eq_bot]
  exact hanti.injective

section cham
open Polynomial in
lemma three_term {I : Type*} [Fintype I] [DecidableEq I] (q : ℕ) (hq : 0 < q)
    (hI : Fintype.card I = q) (ω : ℂ) (hω : IsPrimitiveRoot ω q) (X0 X1 X2 : Matrix I I ℂ)
    (hinv : ∀ a : ℂ, a ≠ 0 → (X0 + (ω * a) • X1 + (ω * a) ^ 2 • X2).det
      = (X0 + a • X1 + a ^ 2 • X2).det) :
    ∃ k l : ℂ, ∀ a : ℂ, (X0 + a • X1 + a ^ 2 • X2).det = X0.det + k * a ^ q + l * a ^ (2 * q) := by
  let N : Matrix I I ℂ[X] := Matrix.of fun i j => C (X0 i j) + X * C (X1 i j) + X ^ 2 * C (X2 i j)
  let p : ℂ[X] := N.det
  have hev : ∀ a : ℂ, p.eval a = (X0 + a • X1 + a ^ 2 • X2).det := by
    intro a
    change Polynomial.eval a N.det = _
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [N]
    ring
  have hdeg : p.natDegree ≤ 2 * q := by
    change (N.det).natDegree ≤ _
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : I, 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [N, Matrix.of_apply]
          compute_degree
      _ = 2 * q := by simp [hI, mul_comm]
  have hcomp : p.comp (C ω * X) = p := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_comp]
    simp only [eval_mul, eval_C, eval_X]
    by_cases ha : a = 0
    · simp [ha]
    · rw [hev, hev, hinv a ha]
  have hcoef : ∀ m, ¬ q ∣ m → p.coeff m = 0 := by
    intro m hm
    have h1 : p.coeff m * ω ^ m = p.coeff m := by
      conv_rhs => rw [← hcomp]
      rw [Polynomial.comp_C_mul_X_coeff]
    have h2 : ω ^ m ≠ 1 := fun h => hm ((hω.pow_eq_one_iff_dvd m).1 h)
    have h3 : p.coeff m * (ω ^ m - 1) = 0 := by rw [mul_sub, h1]; ring
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)
  refine ⟨p.coeff q, p.coeff (2 * q), fun a => ?_⟩
  have h0 : X0.det = p.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hev]; simp
  rw [← hev, h0, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hs : ({0, q, 2 * q} : Finset ℕ) ⊆ Finset.range (2 * q).succ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · intro m hm hm'
    rw [hcoef m, zero_mul]
    rintro ⟨k, rfl⟩
    apply hm'
    rw [Finset.mem_range] at hm
    have : k < 3 := by
      by_contra hk
      have : q * 3 ≤ q * k := Nat.mul_le_mul_left q (not_lt.1 hk)
      omega
    interval_cases k <;> simp [mul_comm]

lemma three_term' {I : Type*} [Fintype I] [DecidableEq I] (q : ℕ) (hq : 0 < q)
    (hI : Fintype.card I = q) (ω : ℂ) (hω : IsPrimitiveRoot ω q) (X0 X1 X2 : Matrix I I ℂ)
    (hinv : ∀ a : ℂ, a ≠ 0 → (X0 + (ω * a) • X1 + (ω * a) ^ 2 • X2).det
      = (X0 + a • X1 + a ^ 2 • X2).det) :
    ∃ k : ℂ, ∀ a : ℂ, (X0 + a • X1 + a ^ 2 • X2).det
      = X0.det + k * a ^ q + X2.det * a ^ (2 * q) := by
  have hω0 : ω ≠ 0 := hω.ne_zero hq.ne'
  have hrev : ∀ a : ℂ, a ≠ 0 → (X2 + a • X1 + a ^ 2 • X0).det
      = a ^ (2 * q) * (X0 + a⁻¹ • X1 + a⁻¹ ^ 2 • X2).det := by
    intro a ha
    have : X2 + a • X1 + a ^ 2 • X0 = a ^ 2 • (X0 + a⁻¹ • X1 + a⁻¹ ^ 2 • X2) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [this, Matrix.det_smul, hI, pow_mul]
  obtain ⟨k, l, h1⟩ := three_term q hq hI ω hω X0 X1 X2 hinv
  obtain ⟨k', l', h2⟩ := three_term q hq hI ω hω X2 X1 X0 (by
    intro a ha
    rw [hrev _ (mul_ne_zero hω0 ha), hrev a ha]
    have e1 := hinv ((ω * a)⁻¹) (inv_ne_zero (mul_ne_zero hω0 ha))
    have e2 : ω * (ω * a)⁻¹ = a⁻¹ := by field_simp
    rw [e2] at e1
    have e3 : (ω * a) ^ (2 * q) = a ^ (2 * q) := by
      rw [mul_pow, mul_comm 2 q, pow_mul ω, hω.pow_eq_one, one_pow, one_mul]
    rw [e1, e3])
  have key : ∀ a : ℂ, a ≠ 0 → X2.det + k' * a ^ q + l' * a ^ (2 * q)
      = X0.det * a ^ (2 * q) + k * a ^ q + l := by
    intro a ha
    rw [← h2, hrev a ha, h1]
    have : a ^ q ≠ 0 := pow_ne_zero _ ha
    simp only [inv_pow, two_mul, pow_add]
    field_simp
  have root : ∀ z : ℂ, ∃ a : ℂ, a ^ q = z := fun z => IsAlgClosed.exists_pow_nat_eq z hq
  have key2 : ∀ z : ℂ, z ≠ 0 → X2.det + k' * z + l' * z ^ 2 = X0.det * z ^ 2 + k * z + l := by
    intro z hz
    obtain ⟨a, rfl⟩ := root z
    have ha : a ≠ 0 := by rintro rfl; simp [hq.ne'] at hz
    have := key a ha
    rwa [mul_comm 2 q, pow_mul] at this
  have hl : l = X2.det := by
    have a1 := key2 1 one_ne_zero
    have a2 := key2 (-1) (by norm_num)
    have a3 := key2 2 two_ne_zero
    linear_combination (-1) * a1 - (1/3) * a2 + (1/3) * a3
  exact ⟨k, fun a => by rw [h1, hl]⟩
end cham

section cyc
variable {q : ℕ} [NeZero q]

/-- cyclic Jacobi matrix -/
noncomputable def Mat (c d : ZMod q → ℂ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun i j => (if j = i + 1 then c i else 0) + (if i = j + 1 then d j else 0)

lemma Mat_mulVec (c d : ZMod q → ℂ) (v : ZMod q → ℂ) (i : ZMod q) :
    (Mat c d).mulVec v i = c i * v (i + 1) + d (i - 1) * v (i - 1) := by
  have h : ∀ j, (i = j + 1) ↔ j = i - 1 := fun j =>
    ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  simp only [Matrix.mulVec, dotProduct, Mat, Matrix.of_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, h]
  simp

lemma Mat_ct (c d : ZMod q → ℂ) : (Mat c d).conjTranspose
    = Mat (fun i => star (d i)) (fun i => star (c i)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Mat, Matrix.of_apply, star_add]
  rw [add_comm]
  congr 1 <;> split_ifs <;> simp

lemma det_unit (c : ZMod q → ℂ) (hc : ∀ i, ‖c i‖ = 1) : ‖(-Mat c 0).det‖ = 1 := by
  have h : (Mat c 0) * (Mat c 0).conjTranspose = 1 := by
    rw [Mat_ct]
    ext i k
    have : ∀ j : ZMod q, (Mat c 0 i j) * (Mat (fun i => star ((0 : ZMod q → ℂ) i)) (fun i => star (c i)) j k)
        = if j = i + 1 then (if i = k then c i * star (c k) else 0) else 0 := by
      intro j
      simp only [Mat, Matrix.of_apply, Pi.zero_apply, star_zero, ite_self, add_zero, zero_add]
      by_cases h1 : j = i + 1
      · subst h1; simp
      · simp [h1]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
    split_ifs with hik
    · subst hik
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
    · rfl
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h2
  have h3 : ‖(Mat c 0).det‖ ^ 2 = 1 := by exact_mod_cast h2
  have h4 : ‖(Mat c 0).det‖ = 1 := by
    nlinarith [norm_nonneg (Mat c 0).det]
  rw [Matrix.det_neg, norm_mul, h4]
  simp

/-- characteristic function -/
noncomputable def F (χ : ZMod q → ℂ) (e a b : ℂ) : ℂ :=
  (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
    - Mat (fun i => a + b * χ i) (fun i => a⁻¹ + b⁻¹ * (χ i)⁻¹)).det

variable (χ : ZMod q → ℂ) (ω : ℂ) (hω : IsPrimitiveRoot ω q)
  (hχ : ∀ i, χ (i + 1) = ω * χ i) (hχ1 : ∀ i, ‖χ i‖ = 1)

include hω hχ in
lemma F_b (e a b : ℂ) : F χ e a (ω * b) = F χ e a b := by
  unfold F
  rw [← Matrix.det_submatrix_equiv_self (Equiv.addRight (1 : ZMod q))
    (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
      - Mat (fun i => a + b * χ i) (fun i => a⁻¹ + b⁻¹ * (χ i)⁻¹))]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Mat,
    Matrix.of_apply, Equiv.coe_addRight, add_left_inj, hχ, mul_inv]
  congr 3
  · ring
  · ring

include hω hχ hχ1 in
lemma F_ab (e a b : ℂ) : F χ e (ω * a) (ω * b) = F χ e a b := by
  have hω0 : ω ≠ 0 := hω.ne_zero (NeZero.ne q)
  have h0 : ∀ i, χ i ≠ 0 := fun i h => by have := hχ1 i; simp [h] at this
  unfold F
  have : (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
      - Mat (fun i => ω * a + ω * b * χ i) (fun i => (ω * a)⁻¹ + (ω * b)⁻¹ * (χ i)⁻¹))
      = Matrix.diagonal (fun i => (χ i)⁻¹) * (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
      - Mat (fun i => a + b * χ i) (fun i => a⁻¹ + b⁻¹ * (χ i)⁻¹)) * Matrix.diagonal χ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Mat, Matrix.of_apply,
      smul_eq_mul]
    have hi := h0 i
    have hj := h0 j
    have e1 : (if i = j then (1:ℂ) else 0) = (χ i)⁻¹ * (if i = j then (1:ℂ) else 0) * χ j := by
      split_ifs with h
      · subst h; field_simp
      · simp
    have e2 : (if j = i + 1 then ω * a + ω * b * χ i else 0)
        = (χ i)⁻¹ * (if j = i + 1 then a + b * χ i else 0) * χ j := by
      split_ifs with h
      · subst h; rw [hχ]; field_simp
      · simp
    have e3 : (if i = j + 1 then (ω * a)⁻¹ + (ω * b)⁻¹ * (χ j)⁻¹ else 0)
        = (χ i)⁻¹ * (if i = j + 1 then a⁻¹ + b⁻¹ * (χ j)⁻¹ else 0) * χ j := by
      split_ifs with h
      · subst h; rw [hχ, mul_inv, mul_inv, mul_inv]; field_simp
      · simp
    rw [e2, e3]
    linear_combination e * e1
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    mul_right_comm, ← Finset.prod_mul_distrib]
  simp [h0]

include hω hχ hχ1 in
lemma F_a (e a b : ℂ) : F χ e (ω * a) b = F χ e a b := by
  rw [← F_b χ ω hω hχ e (ω * a) b, F_ab χ ω hω hχ hχ1]

lemma F_expand (e a b : ℂ) (ha : a ≠ 0) :
    (-Mat 0 1 + a • (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
      - Mat (fun i => b * χ i) (fun i => b⁻¹ * (χ i)⁻¹)) + a ^ 2 • (-Mat 1 0)).det
      = a ^ q * F χ e a b := by
  have h := Matrix.det_smul (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
    - Mat (fun i => a + b * χ i) (fun i => a⁻¹ + b⁻¹ * (χ i)⁻¹)) a
  rw [ZMod.card] at h
  unfold F
  rw [← h]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Mat,
    Matrix.of_apply, smul_eq_mul, Pi.zero_apply, Pi.one_apply, ite_self]
  have e1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  split_ifs <;> first | linear_combination e1 | ring

lemma F_expand' (e a b : ℂ) (hb : b ≠ 0) :
    (-Mat 0 (fun i => (χ i)⁻¹) + b • (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
      - Mat (fun _ => a) (fun _ => a⁻¹)) + b ^ 2 • (-Mat χ 0)).det
      = b ^ q * F χ e a b := by
  have h := Matrix.det_smul (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
    - Mat (fun i => a + b * χ i) (fun i => a⁻¹ + b⁻¹ * (χ i)⁻¹)) b
  rw [ZMod.card] at h
  unfold F
  rw [← h]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Mat,
    Matrix.of_apply, smul_eq_mul, Pi.zero_apply, ite_self]
  have e1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  split_ifs <;> first | linear_combination (χ j)⁻¹ * e1 | ring

include hω hχ hχ1 in
/-- Chambers' formula -/
lemma chambers (e : ℂ) : ∃ K : ℂ, ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
    F χ e a b = K + ((2 * ((-Mat (q := q) 1 0).det * a ^ q).re : ℝ) : ℂ)
      + ((2 * ((-Mat χ 0).det * b ^ q).re : ℝ) : ℂ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hω0 : ω ≠ 0 := hω.ne_zero hq.ne'
  have hωq := hω.pow_eq_one
  have hcinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = star z := fun z hz => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have hA : ∀ b, ∃ k : ℂ, ∀ a, a ≠ 0 → a ^ q * F χ e a b
      = (-Mat (q := q) 0 1).det + k * a ^ q + (-Mat (q := q) 1 0).det * a ^ (2 * q) := by
    intro b
    obtain ⟨k, hk⟩ := three_term' q hq (ZMod.card q) ω hω (-Mat 0 1)
      (e • (1 : Matrix (ZMod q) (ZMod q) ℂ) - Mat (fun i => b * χ i) (fun i => b⁻¹ * (χ i)⁻¹))
      (-Mat 1 0) (by
        intro a ha
        rw [F_expand χ e _ b (mul_ne_zero hω0 ha), F_expand χ e a b ha, F_a χ ω hω hχ hχ1,
          mul_pow, hωq, one_mul])
    exact ⟨k, fun a ha => by rw [← F_expand χ e a b ha, hk]⟩
  have hB : ∀ a, ∃ k : ℂ, ∀ b, b ≠ 0 → b ^ q * F χ e a b
      = (-Mat 0 (fun i => (χ i)⁻¹)).det + k * b ^ q + (-Mat χ 0).det * b ^ (2 * q) := by
    intro a
    obtain ⟨k, hk⟩ := three_term' q hq (ZMod.card q) ω hω (-Mat 0 (fun i => (χ i)⁻¹))
      (e • (1 : Matrix (ZMod q) (ZMod q) ℂ) - Mat (fun _ => a) (fun _ => a⁻¹))
      (-Mat χ 0) (by
        intro b hb
        rw [F_expand' χ e a _ (mul_ne_zero hω0 hb), F_expand' χ e a b hb, F_b χ ω hω hχ,
          mul_pow, hωq, one_mul])
    exact ⟨k, fun b hb => by rw [← F_expand' χ e a b hb, hk]⟩
  have hu : (-Mat (q := q) 0 1).det = star (-Mat (q := q) 1 0).det := by
    rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_neg, Mat_ct]
    congr 3 <;> ext <;> simp
  have hv : (-Mat 0 (fun i => (χ i)⁻¹)).det = star (-Mat χ 0).det := by
    rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_neg, Mat_ct]
    congr 3
    · ext; simp
    · ext i; exact hcinv _ (hχ1 i)
  have two_re : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + star z := fun z => by
    rw [Complex.star_def, Complex.add_conj]
  have hA' : ∀ b, ∃ k : ℂ, ∀ a, ‖a‖ = 1 → F χ e a b
      = k + ((2 * ((-Mat (q := q) 1 0).det * a ^ q).re : ℝ) : ℂ) := by
    intro b
    obtain ⟨k, hk⟩ := hA b
    refine ⟨k, fun a ha => ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hp : a ^ q ≠ 0 := pow_ne_zero _ ha0
    have hs : a ^ q * star (a ^ q) = 1 := by
      rw [← hcinv (a ^ q) (by rw [norm_pow, ha, one_pow]), mul_inv_cancel₀ hp]
    apply mul_left_cancel₀ hp
    rw [hk a ha0, hu, two_re, star_mul', two_mul, pow_add]
    linear_combination (- star (-Mat (q := q) 1 0).det) * hs
  have hB' : ∀ a, ∃ k : ℂ, ∀ b, ‖b‖ = 1 → F χ e a b
      = k + ((2 * ((-Mat χ 0).det * b ^ q).re : ℝ) : ℂ) := by
    intro a
    obtain ⟨k, hk⟩ := hB a
    refine ⟨k, fun b hb => ?_⟩
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hp : b ^ q ≠ 0 := pow_ne_zero _ hb0
    have hs : b ^ q * star (b ^ q) = 1 := by
      rw [← hcinv (b ^ q) (by rw [norm_pow, hb, one_pow]), mul_inv_cancel₀ hp]
    apply mul_left_cancel₀ hp
    rw [hk b hb0, hv, two_re, star_mul', two_mul, pow_add]
    linear_combination (- star (-Mat χ 0).det) * hs
  obtain ⟨k1, h1⟩ := hB' 1
  refine ⟨k1 - ((2 * ((-Mat (q := q) 1 0).det * 1 ^ q).re : ℝ) : ℂ), fun a b ha hb => ?_⟩
  obtain ⟨k2, h2⟩ := hA' b
  have e1 := h2 a ha
  have e2 := h2 1 (by simp)
  have e3 := h1 b hb
  linear_combination e1 - e2 + e3

include hω hχ hχ1 in
/-- all zeros come from a single one-parameter family with a tiny bond -/
lemma family : ∃ b0 : ℂ, ‖b0‖ = 1 ∧ ‖1 + b0 * χ (-1)‖ ≤ Real.pi / q ∧
    ∀ e a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → F χ e a b = 0 →
      ∃ a', ‖a'‖ = 1 ∧ F χ e a' (a' * b0) = 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hωq := hω.pow_eq_one
  have hu : ‖(-Mat (q := q) 1 0).det‖ = 1 := det_unit _ (by simp)
  have hv : ‖(-Mat χ 0).det‖ = 1 := det_unit _ hχ1
  generalize hU : (-Mat (q := q) 1 0).det = u at hu
  generalize hV : (-Mat χ 0).det = v at hv
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hroot : ∀ z : ℂ, ‖z‖ = 1 → ∃ y : ℂ, ‖y‖ = 1 ∧ y ^ q = z ∧ ‖y - 1‖ ≤ Real.pi / q := by
    intro z hz
    refine ⟨Complex.exp (Complex.I * ((z.arg / q : ℝ) : ℂ)), ?_, ?_, ?_⟩
    · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    · rw [← Complex.exp_nat_mul]
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at this
      rw [← this]
      congr 1
      rw [this]
      push_cast
      field_simp
    · refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      exact Complex.abs_arg_le_pi z
  have hc0 : χ (-1) ≠ 0 := fun h => by have := hχ1 (-1); simp [h] at this
  have hcq : ∀ i, χ i ^ q = χ 0 ^ q := by
    intro i
    have : ∀ m : ℕ, χ (m : ZMod q) ^ q = χ 0 ^ q := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, hχ, mul_pow, hωq, one_mul, ih]
    rw [← ZMod.natCast_zmod_val i, this]
  obtain ⟨y, hy1, hyq, hy⟩ := hroot ((-1) ^ q * (u * v⁻¹ * χ 0 ^ q)) (by
    simp [hu, hv, hχ1])
  refine ⟨-y * (χ (-1))⁻¹, by simp [hy1, hχ1], ?_, ?_⟩
  · have e0 : (1 : ℂ) + -y * (χ (-1))⁻¹ * χ (-1) = -(y - 1) := by
      rw [mul_assoc, inv_mul_cancel₀ hc0]; ring
    rw [e0, norm_neg]
    exact hy
  · intro e a b ha hb h0
    obtain ⟨K, hK⟩ := chambers χ ω hω hχ hχ1 e
    rw [hU, hV] at hK
    have hb0q : v * (-y * (χ (-1))⁻¹) ^ q = u := by
      have hc : χ 0 ^ q ≠ 0 := by
        rw [← hcq (-1)]; exact pow_ne_zero _ hc0
      rw [mul_pow, inv_pow, hcq, neg_pow, hyq, ← mul_assoc ((-1 : ℂ) ^ q), ← mul_pow]
      simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
      field_simp
    set s : ℝ := ((u * a ^ q).re + (v * b ^ q).re) / 2 with hs
    have b1 : |(u * a ^ q).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      simp [hu, ha]
    have b2 : |(v * b ^ q).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      simp [hv, hb]
    rw [abs_le] at b1 b2
    obtain ⟨a', ha'1, ha'q, _⟩ := hroot (u⁻¹ * Complex.exp ((Real.arccos s : ℝ) * Complex.I)) (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_inv, hu]; simp)
    refine ⟨a', ha'1, ?_⟩
    rw [hK a' _ ha'1 (by simp [ha'1, hy1, hχ1])]
    have t1 : (u * a' ^ q).re = s := by
      rw [ha'q, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul, Complex.exp_ofReal_mul_I_re,
        Real.cos_arccos (by rw [hs]; linarith) (by rw [hs]; linarith)]
    have t2 : v * (a' * (-y * (χ (-1))⁻¹)) ^ q = u * a' ^ q := by
      rw [mul_pow, ← hb0q]; ring
    rw [t2, t1]
    rw [hK a b ha hb] at h0
    have e : ((2 * s : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ)
        = ((2 * (u * a ^ q).re : ℝ) : ℂ) + ((2 * (v * b ^ q).re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add]
      congr 1
      rw [hs]; ring
    linear_combination h0 + e
end cyc

section rat
variable {q : ℕ} [NeZero q]

/-- periodic Jacobi operator -/
noncomputable def L (c : ZMod q → ℂ) : EuclideanSpace ℂ (ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ZMod q) :=
  Matrix.toEuclideanLin (Mat c (fun i => star (c i)))

lemma L_apply (c : ZMod q → ℂ) (x : EuclideanSpace ℂ (ZMod q)) (i : ZMod q) :
    (L c x) i = c i * x (i + 1) + star (c (i - 1)) * x (i - 1) :=
  Mat_mulVec c (fun i => star (c i)) x i

lemma L_symm (c : ZMod q → ℂ) : (L c).IsSymmetric := by
  apply Matrix.isHermitian_iff_isSymmetric.1
  unfold Matrix.IsHermitian
  rw [Mat_ct]
  congr 1
  ext; simp

lemma L_form (c : ZMod q → ℂ) (x : EuclideanSpace ℂ (ZMod q)) :
    (inner ℂ x (L c x)).re = ∑ i, 2 * (star (x i) * c i * x (i + 1)).re := by
  rw [PiLp.inner_apply]
  have h : ∀ i, inner ℂ (x i) ((L c x) i)
      = star (x i) * c i * x (i + 1) + star (x (i - 1 + 1)) * star (c (i - 1)) * x (i - 1) := by
    intro i
    rw [L_apply, RCLike.inner_apply, sub_add_cancel]
    simp only [Complex.star_def]
    ring
  have hsum : ∑ i, star (x (i - 1 + 1)) * star (c (i - 1)) * x (i - 1)
      = ∑ i, star (x (i + 1)) * star (c i) * x i :=
    (Equiv.subRight (1 : ZMod q)).sum_comp (fun i => star (x (i + 1)) * star (c i) * x i)
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, hsum,
    ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.add_re, two_mul]
  congr 1
  rw [← Complex.conj_re]
  congr 1
  simp only [map_mul, Complex.star_def, Complex.conj_conj]
  ring

/-- the two-site projection times `η` -/
noncomputable def D (η : ℝ) : EuclideanSpace ℂ (ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ZMod q) :=
  Matrix.toEuclideanLin (Matrix.diagonal fun i : ZMod q =>
    (((if i = -1 then η else 0) + (if i = 0 then η else 0) : ℝ) : ℂ))

lemma D_symm (η : ℝ) : (D (q := q) η).IsSymmetric := by
  apply Matrix.isHermitian_iff_isSymmetric.1
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  rw [isSelfAdjoint_iff]
  ext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

lemma D_form (η : ℝ) (x : EuclideanSpace ℂ (ZMod q)) :
    (inner ℂ x (D η x)).re = η * ‖x (-1)‖ ^ 2 + η * ‖x 0‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  have h : ∀ i, (inner ℂ (x i) ((D η x) i)).re
      = (if i = -1 then η * ‖x i‖ ^ 2 else 0) + (if i = 0 then η * ‖x i‖ ^ 2 else 0) := by
    intro i
    have : (D η x) i = (((if i = -1 then η else 0) + (if i = 0 then η else 0) : ℝ) : ℂ) * x i :=
      Matrix.mulVec_diagonal _ _ _
    rw [this, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re, add_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

lemma D_trace (η : ℝ) : (LinearMap.trace ℂ _ (D (q := q) η)).re = 2 * η := by
  unfold D
  rw [Matrix.toEuclideanLin_eq_toLin, Matrix.trace_toLin_eq, Matrix.trace_diagonal,
    ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_add_distrib]
  simp
  ring

lemma F_zero_iff (χ : ZMod q → ℂ) (hχ1 : ∀ i, ‖χ i‖ = 1) (e a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    F χ e a b = 0 ↔ ∃ v : EuclideanSpace ℂ (ZMod q), v ≠ 0 ∧ L (fun i => a + b * χ i) v = e • v := by
  have hcinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = star z := fun z hz => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have hM : Mat (fun i => a + b * χ i) (fun i => a⁻¹ + b⁻¹ * (χ i)⁻¹)
      = Mat (fun i => a + b * χ i) (fun i => star (a + b * χ i)) := by
    congr 1
    ext i
    rw [hcinv a ha, hcinv b hb, hcinv _ (hχ1 i), star_add, star_mul']
  unfold F
  rw [hM, ← Matrix.exists_mulVec_eq_zero_iff]
  have key : ∀ v : ZMod q → ℂ, (e • (1 : Matrix (ZMod q) (ZMod q) ℂ)
      - Mat (fun i => a + b * χ i) (fun i => star (a + b * χ i))).mulVec v = 0 ↔
      L (fun i => a + b * χ i) (WithLp.toLp 2 v) = e • (WithLp.toLp 2 v) := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    constructor
    · intro h
      ext i
      exact (congrFun h i).symm
    · intro h
      funext i
      exact (congrArg (fun z : EuclideanSpace ℂ (ZMod q) => z i) h).symm
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨WithLp.toLp 2 v, fun h0 => hv ?_, (key v).1 h⟩
    funext i
    exact congrArg (fun z : EuclideanSpace ℂ (ZMod q) => z i) h0
  · rintro ⟨v, hv, h⟩
    refine ⟨fun i => v i, fun h0 => hv ?_, (key _).2 h⟩
    ext i
    exact congrFun h0 i

lemma vstep (a : ℂ) (i : ZMod q) :
    a ^ (i + 1).val * (if i = -1 then a ^ q else 1) = a ^ i.val * a := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hi := ZMod.val_lt i
  have hc : (((i.val + 1 : ℕ)) : ZMod q) = i + 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  by_cases h : i = -1
  · have h0 : i + 1 = 0 := by rw [h]; ring
    rw [if_pos h, h0, ZMod.val_zero, pow_zero, one_mul, ← pow_succ]
    congr 1
    rw [h0, ZMod.natCast_eq_zero_iff] at hc
    exact Nat.le_antisymm (Nat.le_of_dvd (Nat.succ_pos _) hc) hi
  · rw [if_neg h, mul_one, ← pow_succ]
    congr 1
    rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt]
    refine lt_of_le_of_ne hi fun h1 => h ?_
    have h2 : ((i.val + 1 : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by simpa using h1⟩
    rw [hc] at h2
    exact eq_neg_of_add_eq_zero_left h2

variable (χ : ZMod q → ℂ) (ω : ℂ) (hω : IsPrimitiveRoot ω q)
  (hχ : ∀ i, χ (i + 1) = ω * χ i) (hχ1 : ∀ i, ‖χ i‖ = 1)

include hω hχ hχ1 in
lemma rational_meas (δ : ℝ) (hδ : 0 ≤ δ) (S : Set ℝ)
    (hS : ∀ e ∈ S, ∃ b : ℂ, ‖b‖ = 1 ∧ ∃ v : ZMod q → ℂ, v ≠ 0 ∧
      ∑ i, ‖(1 + b * χ i) * v (i + 1) + star (1 + b * χ (i - 1)) * v (i - 1) - e * v i‖ ^ 2
        ≤ δ ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    volume S ≤ ENNReal.ofReal (4 * (Real.pi / q) + 2 * q * δ) := by
  obtain ⟨b0, hb0, hsmall, hfam⟩ := family χ ω hω hχ hχ1
  set η := ‖1 + b0 * χ (-1)‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  let c0 : ZMod q → ℂ := fun i => if i = -1 then 0 else 1 + b0 * χ i
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (ZMod q)) = q := by
    rw [finrank_euclideanSpace, ZMod.card]
  have fA : ∀ x, (inner ℂ x ((L c0 - D (q := q) η) x)).re = (inner ℂ x (L c0 x)).re
      - (η * ‖x (-1)‖ ^ 2 + η * ‖x 0‖ ^ 2) := fun x => by
    rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, D_form]
  have fB : ∀ x, (inner ℂ x ((L c0 + D (q := q) η) x)).re = (inner ℂ x (L c0 x)).re
      + (η * ‖x (-1)‖ ^ 2 + η * ‖x 0‖ ^ 2) := fun x => by
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re, D_form]
  refine (meas_bound (A := L c0 - D η) (B := L c0 + D η) ((L_symm c0).sub (D_symm η))
    ((L_symm c0).add (D_symm η)) hn δ (4 * η) hδ ?_ ?_ S ?_).trans ?_
  · intro x
    rw [fA, fB]
    have : 0 ≤ η * ‖x (-1)‖ ^ 2 + η * ‖x 0‖ ^ 2 := by positivity
    linarith
  · have : (L c0 + D η) - (L c0 - D η) = D (q := q) η + D η := by abel
    rw [this, map_add, Complex.add_re, D_trace]; ring
  · intro e he
    obtain ⟨b, hb, v, hv, hve⟩ := hS e he
    have hT := L_symm (fun i => 1 + b * χ i)
    obtain ⟨j, hj⟩ := approx_eig hT hn e δ hδ (WithLp.toLp 2 v)
      (fun h0 => hv (by
        funext i
        exact congrArg (fun z : EuclideanSpace ℂ (ZMod q) => z i) h0)) (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine le_trans (le_of_eq ?_) hve
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.sub_apply, L_apply, PiLp.smul_apply, smul_eq_mul])
    set e' := hT.eigenvalues hn j with he'
    have hF : F χ e' 1 b = 0 := by
      rw [F_zero_iff χ hχ1 _ _ _ (by simp) hb]
      exact ⟨hT.eigenvectorBasis hn j, (hT.hasEigenvector_eigenvectorBasis hn j).2,
        hT.apply_eigenvectorBasis hn j⟩
    obtain ⟨a, ha, hFa⟩ := hfam e' 1 b (by simp) hb hF
    rw [F_zero_iff χ hχ1 _ _ _ ha (by simp [ha, hb0])] at hFa
    obtain ⟨w, hw, hwe⟩ := hFa
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have haa : star a * a = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ha]; simp
    let ζ : ZMod q → ℂ := fun i => if i = -1 then a ^ q else 1
    have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
      simp only [ζ]; split_ifs <;> simp [ha]
    have hζζ : ∀ i, star (ζ i) * ζ i = 1 := fun i => by
      rw [Complex.star_def, Complex.conj_mul', hζ1]; simp
    have hst : ∀ i : ZMod q, a ^ (i + 1).val * ζ i = a ^ i.val * a := fun i => vstep a i
    refine ⟨L (fun i => ζ i * (1 + b0 * χ i)), L_symm _, e',
      WithLp.toLp 2 (fun i => a ^ i.val * w i), ?_, ?_, hj, ?_, ?_⟩
    · intro h0
      apply hw
      ext i
      have : a ^ i.val * w i = 0 := congrArg (fun z : EuclideanSpace ℂ (ZMod q) => z i) h0
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha0)
    · ext i
      have h1 := congrArg (fun z : EuclideanSpace ℂ (ZMod q) => z i) hwe
      simp only [L_apply, PiLp.smul_apply, smul_eq_mul] at h1
      rw [L_apply, PiLp.smul_apply, smul_eq_mul]
      change ζ i * (1 + b0 * χ i) * (a ^ (i + 1).val * w (i + 1))
        + star (ζ (i - 1) * (1 + b0 * χ (i - 1))) * (a ^ (i - 1).val * w (i - 1))
        = e' * (a ^ i.val * w i)
      have s1 := hst i
      have s2 := hst (i - 1)
      rw [sub_add_cancel] at s2
      have s3 : star (ζ (i - 1)) * a ^ (i - 1).val = a ^ i.val * star a := by
        linear_combination (- star (ζ (i-1)) * star a) * s2 + (a ^ i.val * star a) * hζζ (i-1)
          - (star (ζ (i-1)) * a ^ (i-1).val) * haa
      have e1 : a + a * b0 * χ (i - 1) = a * (1 + b0 * χ (i - 1)) := by ring
      rw [e1, star_mul'] at h1
      rw [star_mul']
      linear_combination ((1 + b0 * χ i) * w (i + 1)) * s1
        + (star (1 + b0 * χ (i - 1)) * w (i - 1)) * s3 + a ^ i.val * h1
    all_goals
      intro x
      have hd : (inner ℂ x (L (fun i => ζ i * (1 + b0 * χ i)) x)).re - (inner ℂ x (L c0 x)).re
          = 2 * (star (x (-1)) * (ζ (-1) * (1 + b0 * χ (-1))) * x 0).re := by
        rw [L_form, L_form, ← Finset.sum_sub_distrib, Finset.sum_eq_single (-1)]
        · simp [c0]
        · intro i _ hi
          simp [c0, ζ, hi]
        · simp
      have hb : |(star (x (-1)) * (ζ (-1) * (1 + b0 * χ (-1))) * x 0).re|
          ≤ ‖x (-1)‖ * η * ‖x 0‖ := by
        refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, hζ1, norm_star, one_mul]
      have hb' := abs_le.1 hb
      have hsq : 0 ≤ η * (‖x (-1)‖ - ‖x 0‖) ^ 2 := by positivity
      first
        | (rw [fA]; nlinarith)
        | (rw [fB]; nlinarith)
  · apply ENNReal.ofReal_le_ofReal
    linarith
end rat

section window

/-- tent function -/
noncomputable def G (l : ℕ) (x : ℤ) : ℝ := max 0 ((l : ℝ) - |(x : ℝ)|)

lemma G_nonneg (l : ℕ) (x : ℤ) : 0 ≤ G l x := le_max_left _ _

lemma G_le (l : ℕ) (x : ℤ) : G l x ≤ l :=
  max_le (Nat.cast_nonneg _) (by have := abs_nonneg (x : ℝ); linarith)

lemma G_zero (l : ℕ) (x : ℤ) (h : (l : ℤ) ≤ |x|) : G l x = 0 := by
  apply max_eq_left
  have : (l : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast h
  linarith

lemma G_lip (l : ℕ) (x y : ℤ) : |G l x - G l y| ≤ |(x : ℝ) - y| := by
  unfold G
  have h1 := abs_max_sub_max_le_max (0 : ℝ) ((l : ℝ) - |(x : ℝ)|) 0 ((l : ℝ) - |(y : ℝ)|)
  refine h1.trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have : (l : ℝ) - |(x : ℝ)| - ((l : ℝ) - |(y : ℝ)|) = |(y : ℝ)| - |(x : ℝ)| := by ring
  rw [this, abs_sub_comm (x : ℝ)]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma G_sum_le (l : ℕ) (W : Finset ℤ) (a : ℤ) : ∑ w ∈ W, G l (a - w) ^ 2 ≤ 2 * (l : ℝ) ^ 3 := by
  classical
  have h : ∀ w ∈ W, G l (a - w) ^ 2 ≤ if w ∈ Finset.Ico (a - l) (a + l) then (l : ℝ) ^ 2 else 0 := by
    intro w _
    split_ifs with hw
    · exact pow_le_pow_left₀ (G_nonneg _ _) (G_le _ _) 2
    · rw [G_zero]
      · simp
      · rw [Finset.mem_Ico] at hw
        rw [le_abs]; omega
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (W.filter (fun w => w ∈ Finset.Ico (a - l) (a + l))).card ≤ 2 * l := by
    refine (Finset.card_le_card (t := Finset.Ico (a - l) (a + l)) ?_).trans ?_
    · intro w hw; exact (Finset.mem_filter.1 hw).2
    · rw [Int.card_Ico]; omega
  have hc' : ((W.filter (fun w => w ∈ Finset.Ico (a - l) (a + l))).card : ℝ) ≤ 2 * l := by
    exact_mod_cast hc
  calc _ ≤ (2 * (l : ℝ)) * (l : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

lemma G_diff_sum_le (l : ℕ) (W : Finset ℤ) (a b : ℤ) :
    ∑ w ∈ W, (G l (a - w) - G l (b - w)) ^ 2 ≤ ((a : ℝ) - b) ^ 2 * (4 * l) := by
  classical
  set I := Finset.Ico (a - l) (a + l) ∪ Finset.Ico (b - l) (b + l) with hI
  have h : ∀ w ∈ W, (G l (a - w) - G l (b - w)) ^ 2 ≤ if w ∈ I then ((a : ℝ) - b) ^ 2 else 0 := by
    intro w _
    split_ifs with hw
    · apply sq_le_sq.2
      refine (G_lip _ _ _).trans (le_of_eq ?_)
      congr 1
      push_cast; ring
    · rw [hI, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hw
      rw [G_zero, G_zero]
      · simp
      · rw [le_abs]; omega
      · rw [le_abs]; omega
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (W.filter (fun w => w ∈ I)).card ≤ 4 * l := by
    refine (Finset.card_le_card (t := I) ?_).trans ?_
    · intro w hw; exact (Finset.mem_filter.1 hw).2
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Int.card_Ico, Int.card_Ico]; omega
  have hc' : ((W.filter (fun w => w ∈ I)).card : ℝ) ≤ 4 * l := by exact_mod_cast hc
  rw [mul_comm]
  gcongr

lemma G_sum_ge (l : ℕ) (W : Finset ℤ) (a : ℤ) (hW : Finset.Icc (a - l) (a + l) ⊆ W) :
    (l : ℝ) ^ 3 / 4 ≤ ∑ w ∈ W, G l (a - w) ^ 2 := by
  set h := l / 2 with hh
  have hhl : 2 * h ≤ l := by omega
  have hhl' : 2 * (h : ℝ) ≤ l := by exact_mod_cast hhl
  have hsub : Finset.Icc (a - h) (a + h) ⊆ W := by
    refine Finset.Subset.trans ?_ hW
    intro w hw
    rw [Finset.mem_Icc] at hw ⊢
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  have hb : ∀ w ∈ Finset.Icc (a - (h : ℤ)) (a + h), ((l : ℝ) / 2) ^ 2 ≤ G l (a - w) ^ 2 := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (le_max_right _ _)
    have : |(((a - w : ℤ)) : ℝ)| ≤ h := by
      have : |a - w| ≤ (h : ℤ) := by rw [abs_le]; omega
      exact_mod_cast this
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hb)
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  have hc : (l : ℝ) ≤ ((a + h + 1 - (a - h)).toNat : ℝ) := by
    have : l ≤ (a + h + 1 - (a - h)).toNat := by omega
    exact_mod_cast this
  calc (l : ℝ) ^ 3 / 4 = (l : ℝ) * (l / 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- infinite Jacobi operator -/
noncomputable def J (c : ℤ → ℂ) (φ : ℤ → ℂ) (n : ℤ) : ℂ :=
  c n * φ (n + 1) + star (c (n - 1)) * φ (n - 1)

open Classical in
lemma window (c φ : ℤ → ℂ) (N l s : ℕ) (hl : 0 < l) (hs : 0 < s) (r : ℤ → ℤ)
    (hr : ∀ n, n - s ≤ r n ∧ r n ≤ n) (P : ℤ → Prop) (hP : ∀ n, r (n + 1) ≠ r n → P n)
    (C κ ε e : ℝ) (hc : ∀ n, P n → ‖c n‖ ≤ C / s)
    (hφ : ∀ n : ℤ, (N : ℤ) ≤ |n| → φ n = 0)
    (hX : 0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2)
    (hκ : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (if P n then ‖φ (n + 1)‖ ^ 2 + ‖φ n‖ ^ 2 else 0)
      ≤ κ * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2)
    (hε : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖J c φ n - e * φ n‖ ^ 2
      ≤ ε ^ 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2) :
    ∃ w : ℤ, 0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖(G l (r n - w) : ℂ) * φ n‖ ^ 2 ∧
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        ‖J c (fun n => (G l (r n - w) : ℂ) * φ n) n - e * ((G l (r n - w) : ℂ) * φ n)‖ ^ 2
      ≤ (24 * ε ^ 2 + 192 * C ^ 2 * κ / l ^ 2)
        * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖(G l (r n - w) : ℂ) * φ n‖ ^ 2 := by
  set T := Finset.Icc (-(N : ℤ)) N with hT
  set X := ∑ n ∈ T, ‖φ n‖ ^ 2 with hXd
  set W := Finset.Icc (-((N : ℤ) + s + l)) (N + s + l) with hW
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set δ2 := 24 * ε ^ 2 + 192 * C ^ 2 * κ / l ^ 2 with hδ
  let den : ℤ → ℝ := fun w => ∑ n ∈ T, ‖(G l (r n - w) : ℂ) * φ n‖ ^ 2
  let num : ℤ → ℝ := fun w => ∑ n ∈ T,
        ‖J c (fun n => (G l (r n - w) : ℂ) * φ n) n - e * ((G l (r n - w) : ℂ) * φ n)‖ ^ 2
  have hden0 : ∀ w, 0 ≤ den w := fun w => Finset.sum_nonneg fun _ _ => by positivity
  have hnum0 : ∀ w, 0 ≤ num w := fun w => Finset.sum_nonneg fun _ _ => by positivity
  have hlow : (l : ℝ) ^ 3 / 4 * X ≤ ∑ w ∈ W, den w := by
    simp only [den]
    rw [Finset.sum_comm, hXd, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have h1 : ∀ w ∈ W, ‖(G l (r n - w) : ℂ) * φ n‖ ^ 2 = G l (r n - w) ^ 2 * ‖φ n‖ ^ 2 := by
      intro w _
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (G_sum_ge l W (r n) ?_) (by positivity)
    intro w hw
    rw [hT, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc] at hw
    rw [hW, Finset.mem_Icc]
    have := hr n
    omega
  have hjump : ∀ n, ‖c n‖ ^ 2 * ∑ w ∈ W, (G l (r (n + 1) - w) - G l (r n - w)) ^ 2
      ≤ if P n then 16 * C ^ 2 * l else 0 := by
    intro n
    split_ifs with hPn
    · have h1 : ((r (n + 1) : ℝ) - r n) ^ 2 ≤ (2 * s) ^ 2 := by
        apply sq_le_sq.2
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s)]
        have a1 := hr n
        have a2 := hr (n + 1)
        have : |r (n + 1) - r n| ≤ 2 * (s : ℤ) := by rw [abs_le]; omega
        exact_mod_cast this
      calc _ ≤ (C / s) ^ 2 * ((2 * s) ^ 2 * (4 * l)) := by
            refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc n hPn) 2)
              ((G_diff_sum_le l W _ _).trans ?_) (Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)
            gcongr
        _ = _ := by field_simp; ring
    · have : r (n + 1) = r n := by
        by_contra h; exact hPn (hP n h)
      simp [this]
  have hup : ∑ w ∈ W, num w ≤ δ2 * ((l : ℝ) ^ 3 / 4 * X) := by
    have hpt : ∀ w n, ‖J c (fun n => (G l (r n - w) : ℂ) * φ n) n
        - e * ((G l (r n - w) : ℂ) * φ n)‖ ^ 2
        ≤ 3 * (G l (r n - w) ^ 2 * ‖J c φ n - e * φ n‖ ^ 2
          + ‖c n‖ ^ 2 * (G l (r (n + 1) - w) - G l (r n - w)) ^ 2 * ‖φ (n + 1)‖ ^ 2
          + ‖c (n - 1)‖ ^ 2 * (G l (r (n - 1 + 1) - w) - G l (r (n - 1) - w)) ^ 2
            * ‖φ (n - 1)‖ ^ 2) := by
      intro w n
      have e1 : J c (fun n => (G l (r n - w) : ℂ) * φ n) n - e * ((G l (r n - w) : ℂ) * φ n)
          = (G l (r n - w) : ℂ) * (J c φ n - e * φ n)
            + c n * ((G l (r (n + 1) - w) - G l (r n - w) : ℝ) : ℂ) * φ (n + 1)
            + star (c (n - 1)) * ((-(G l (r (n - 1 + 1) - w) - G l (r (n - 1) - w)) : ℝ) : ℂ)
              * φ (n - 1) := by
        simp only [J, sub_add_cancel]
        push_cast
        ring
      rw [e1]
      set u := (G l (r n - w) : ℂ) * (J c φ n - e * φ n) with hu
      set v := c n * ((G l (r (n + 1) - w) - G l (r n - w) : ℝ) : ℂ) * φ (n + 1) with hv
      set z := star (c (n - 1)) * ((-(G l (r (n - 1 + 1) - w) - G l (r (n - 1) - w)) : ℝ) : ℂ)
              * φ (n - 1) with hz
      have t1 : ‖u‖ ^ 2 = G l (r n - w) ^ 2 * ‖J c φ n - e * φ n‖ ^ 2 := by
        rw [hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have t2 : ‖v‖ ^ 2 = ‖c n‖ ^ 2 * (G l (r (n + 1) - w) - G l (r n - w)) ^ 2
          * ‖φ (n + 1)‖ ^ 2 := by
        rw [hv, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have t3 : ‖z‖ ^ 2 = ‖c (n - 1)‖ ^ 2 * (G l (r (n - 1 + 1) - w) - G l (r (n - 1) - w)) ^ 2
            * ‖φ (n - 1)‖ ^ 2 := by
        rw [hz, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          norm_star, neg_sq]
      rw [← t1, ← t2, ← t3]
      have t4 : ‖u + v + z‖ ≤ ‖u‖ + ‖v‖ + ‖z‖ := norm_add₃_le
      have t5 : ‖u + v + z‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t4 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖z‖), sq_nonneg (‖v‖ - ‖z‖)]
    let f : ℤ → ℝ := fun n => if P n then ‖φ n‖ ^ 2 else 0
    have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [f]; split_ifs <;> positivity
    have hshift : ∑ n ∈ T, f (n - 1) ≤ ∑ n ∈ T, f n := by
      have h1 : ∑ n ∈ T, f (n - 1) = ∑ n ∈ T.image (fun n => n - 1), f n := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simpa using h
      rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun n => n ∈ T)]
      have h2 : ∑ n ∈ (T.image (fun n => n - 1)).filter (fun n => n ∉ T), f n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_filter, hT, Finset.mem_Icc] at hn
        have : φ n = 0 := hφ n (by rw [le_abs]; omega)
        simp [f, this]
      rw [h2, add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf0 _
      intro n hn; exact (Finset.mem_filter.1 hn).2
    calc ∑ w ∈ W, num w
        ≤ ∑ w ∈ W, ∑ n ∈ T, 3 * (G l (r n - w) ^ 2 * ‖J c φ n - e * φ n‖ ^ 2
          + ‖c n‖ ^ 2 * (G l (r (n + 1) - w) - G l (r n - w)) ^ 2 * ‖φ (n + 1)‖ ^ 2
          + ‖c (n - 1)‖ ^ 2 * (G l (r (n - 1 + 1) - w) - G l (r (n - 1) - w)) ^ 2
            * ‖φ (n - 1)‖ ^ 2) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun n _ => hpt w n
      _ = ∑ n ∈ T, 3 * ((∑ w ∈ W, G l (r n - w) ^ 2) * ‖J c φ n - e * φ n‖ ^ 2
          + (‖c n‖ ^ 2 * ∑ w ∈ W, (G l (r (n + 1) - w) - G l (r n - w)) ^ 2) * ‖φ (n + 1)‖ ^ 2
          + (‖c (n - 1)‖ ^ 2 * ∑ w ∈ W, (G l (r (n - 1 + 1) - w) - G l (r (n - 1) - w)) ^ 2)
            * ‖φ (n - 1)‖ ^ 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul,
            Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ n ∈ T, 3 * (2 * (l : ℝ) ^ 3 * ‖J c φ n - e * φ n‖ ^ 2
          + (16 * C ^ 2 * l) * (if P n then ‖φ (n + 1)‖ ^ 2 else 0)
          + (16 * C ^ 2 * l) * f (n - 1)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have b1 := mul_le_mul_of_nonneg_right (G_sum_le l W (r n))
            (sq_nonneg ‖J c φ n - e * φ n‖)
          have b2 := mul_le_mul_of_nonneg_right (hjump n) (sq_nonneg ‖φ (n + 1)‖)
          have b3 := mul_le_mul_of_nonneg_right (hjump (n - 1)) (sq_nonneg ‖φ (n - 1)‖)
          have c2 : (if P n then 16 * C ^ 2 * (l : ℝ) else 0) * ‖φ (n + 1)‖ ^ 2
              = (16 * C ^ 2 * l) * (if P n then ‖φ (n + 1)‖ ^ 2 else 0) := by
            split_ifs <;> simp
          have c3 : (if P (n - 1) then 16 * C ^ 2 * (l : ℝ) else 0) * ‖φ (n - 1)‖ ^ 2
              = (16 * C ^ 2 * l) * f (n - 1) := by
            simp only [f]; split_ifs <;> simp
          rw [c2] at b2
          rw [c3] at b3
          linarith
      _ = 3 * (2 * (l : ℝ) ^ 3 * ∑ n ∈ T, ‖J c φ n - e * φ n‖ ^ 2
          + (16 * C ^ 2 * l) * (∑ n ∈ T, (if P n then ‖φ (n + 1)‖ ^ 2 else 0)
            + ∑ n ∈ T, f (n - 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ 3 * (2 * (l : ℝ) ^ 3 * (ε ^ 2 * X) + (16 * C ^ 2 * l) * (κ * X)) := by
          have h3 : ∑ n ∈ T, (if P n then ‖φ (n + 1)‖ ^ 2 else 0) + ∑ n ∈ T, f (n - 1)
              ≤ κ * X := by
            refine le_trans (add_le_add le_rfl hshift) (le_trans (le_of_eq ?_) hκ)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            simp only [f]; split_ifs <;> simp
          gcongr
      _ = _ := by
          rw [hδ]; field_simp; ring
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hδ0 : δ2 * ((l : ℝ) ^ 3 / 4 * X) < 0 ∨ 0 ≤ δ2 := by
    rcases lt_or_ge δ2 0 with h | h
    · left; exact mul_neg_of_neg_of_pos h (by positivity)
    · right; exact h
  have hsum0 : 0 ≤ ∑ w ∈ W, num w := Finset.sum_nonneg fun w _ => hnum0 w
  rcases hδ0 with h | h
  · linarith
  have hpos : 0 < ∑ w ∈ W, den w := lt_of_lt_of_le (by positivity) hlow
  obtain ⟨w0, hw0, hw0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hlt : ∑ w ∈ W, δ2 * den w < ∑ w ∈ W, num w := by
    refine Finset.sum_lt_sum (fun w _ => ?_)
      ⟨w0, hw0, hcon w0 (lt_of_le_of_ne (hden0 w0) (Ne.symm hw0'))⟩
    rcases (hden0 w).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hnum0 w
    · exact (hcon w h0).le
  rw [← Finset.mul_sum] at hlt
  have := mul_le_mul_of_nonneg_left hlow h
  linarith
end window

section arith

lemma dirichlet (α : ℝ) (hα : Irrational α) (Q : ℕ) :
    ∃ (p : ℤ) (s : ℕ), Q < s ∧ IsCoprime p (s : ℤ) ∧ |α - p / s| < 1 / (s : ℝ) ^ 2 := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  obtain ⟨A, hA⟩ := exists_nat_gt ((|α| + 1) * Q)
  refine Set.Finite.subset (((Finset.Icc (-(A : ℤ)) A) ×ˢ (Finset.range (Q + 1))).image
    (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2)).finite_toSet ?_
  intro r hr
  have hr' : |α - r| < 1 / (r.den : ℝ) ^ 2 := hr
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hrq : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have hden : r.den ≤ Q := by
    by_contra h
    refine hcon r.num r.den (not_le.1 h) ?_ (by rw [← hrq]; exact hr')
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  have hden' : (r.den : ℝ) ≤ Q := by exact_mod_cast hden
  rw [Finset.coe_image]
  refine ⟨(r.num, r.den), ?_, Rat.num_div_den r⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, ← abs_le]
  refine ⟨?_, Nat.lt_succ_of_le hden⟩
  have h1 : |α - r| < 1 := lt_of_lt_of_le hr' (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hd1)
  have h2 : |(r : ℝ)| ≤ |α| + 1 := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) α
    rw [abs_sub_comm] at this
    linarith
  have h3 : |(r.num : ℝ)| = |(r : ℝ)| * r.den := by
    rw [hrq, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
  have h4 : |(r.num : ℝ)| < A := by
    rw [h3]
    refine lt_of_le_of_lt ?_ hA
    gcongr
  have h5 : |r.num| < (A : ℤ) := by exact_mod_cast h4
  exact h5.le

lemma hit (α : ℝ) (p : ℤ) (s : ℕ) (hs : 0 < s) (hcop : IsCoprime p (s : ℤ))
    (h : |α - p / s| < 1 / (s : ℝ) ^ 2) (y : ℝ) (n0 : ℤ) :
    ∃ n : ℤ, n0 ≤ n ∧ n < n0 + s ∧ ∃ k : ℤ, |α * n - y - k| ≤ 2 / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsz : (0 : ℤ) < s := by exact_mod_cast hs
  obtain ⟨u, v, huv⟩ := hcop
  set β := α - p / s with hβ
  set z := y - β * n0 with hz
  set t := round (s * z) with ht
  have m1 := Int.emod_nonneg (u * t - n0) hsz.ne'
  have m2 := Int.emod_lt_of_pos (u * t - n0) hsz
  have m3 := Int.emod_add_mul_ediv (u * t - n0) s
  set g := (u * t - n0) % s with hg
  set d := (u * t - n0) / s with hd
  refine ⟨n0 + g, by omega, by omega, -(p * d) - t * v, ?_⟩
  have hpn : (p : ℝ) * ((n0 + g : ℤ) : ℝ) = t + s * ((-(p * d) - t * v : ℤ) : ℝ) := by
    have : p * (n0 + g) = t + s * (-(p * d) - t * v) := by
      linear_combination p * m3 + t * huv
    exact_mod_cast this
  have hα : α = β + p / s := by rw [hβ]; ring
  have e1 : α * ((n0 + g : ℤ) : ℝ) - y - ((-(p * d) - t * v : ℤ) : ℝ)
      = β * g + (t - s * z) / s := by
    have : (p : ℝ) / s * ((n0 + g : ℤ) : ℝ) = t / s + ((-(p * d) - t * v : ℤ) : ℝ) := by
      rw [div_mul_eq_mul_div, hpn]; field_simp
    rw [hα, add_mul, this, hz]
    push_cast
    field_simp
    ring
  rw [e1]
  have b1 : |β * g| ≤ 1 / s := by
    rw [abs_mul]
    have : |(g : ℝ)| ≤ s := by
      rw [abs_of_nonneg (by exact_mod_cast m1)]; exact_mod_cast m2.le
    calc _ ≤ 1 / (s : ℝ) ^ 2 * s := by gcongr
      _ = 1 / s := by field_simp
  have b2 : |(t - s * z) / s| ≤ 1 / s := by
    rw [abs_div, abs_of_pos hs', abs_sub_comm]
    gcongr
    exact (abs_sub_round _).trans (by norm_num)
  have e2 : (2 : ℝ) / s = 1 / s + 1 / s := by ring
  rw [e2]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- singular bonds at scale `s` -/
def P (α x : ℝ) (s : ℕ) (n : ℤ) : Prop :=
  ∃ k : ℤ, 1 / (s : ℝ) ≤ α * n + x - 1 / 2 - k ∧ α * n + x - 1 / 2 - k ≤ 5 / s

lemma exists_r (α x : ℝ) (p : ℤ) (s : ℕ) (hs : 0 < s) (hcop : IsCoprime p (s : ℤ))
    (h : |α - p / s| < 1 / (s : ℝ) ^ 2) :
    ∃ r : ℤ → ℤ, (∀ n, n - s ≤ r n ∧ r n ≤ n) ∧ ∀ n, r (n + 1) ≠ r n → P α x s n := by
  have hhit : ∀ n : ℤ, ∃ a, n - s ≤ a ∧ a ≤ n ∧ P α x s (a - 1) := by
    intro n
    obtain ⟨m, h1, h2, k, hk⟩ := hit α p s hs hcop h (1 / 2 - x + 3 / s) (n - s)
    refine ⟨m + 1, by omega, by omega, k, ?_⟩
    rw [add_sub_cancel_right]
    have := abs_le.1 hk
    have e1 : (3 : ℝ) / s = 3 * (1 / s) := by ring
    have e2 : (2 : ℝ) / s = 2 * (1 / s) := by ring
    have e3 : (5 : ℝ) / s = 5 * (1 / s) := by ring
    rw [e1, e2] at this
    rw [e3]
    constructor <;> linarith [this.1, this.2]
  have hgr : ∀ n : ℤ, ∃ a, (P α x s (a - 1) ∧ a ≤ n) ∧ ∀ b, (P α x s (b - 1) ∧ b ≤ n) → b ≤ a := by
    intro n
    obtain ⟨a, _, h2, h3⟩ := hhit n
    exact Int.exists_greatest_of_bdd ⟨n, fun z hz => hz.2⟩ ⟨a, h3, h2⟩
  choose r hr1 hr2 using hgr
  refine ⟨r, fun n => ⟨?_, (hr1 n).2⟩, fun n hne => ?_⟩
  · obtain ⟨a, h1, h2, h3⟩ := hhit n
    exact h1.trans (hr2 n a ⟨h3, h2⟩)
  · by_contra hP
    apply hne
    apply le_antisymm
    · refine hr2 n _ ⟨(hr1 (n + 1)).1, ?_⟩
      have h1 := (hr1 (n + 1)).2
      rcases h1.eq_or_lt with h2 | h2
      · exfalso; apply hP
        have := (hr1 (n + 1)).1
        rwa [h2, add_sub_cancel_right] at this
      · omega
    · exact hr2 (n + 1) _ ⟨(hr1 n).1, by have := (hr1 n).2; omega⟩

lemma P_disj (α x : ℝ) (s s' : ℕ) (hs : 6 ≤ s) (hss : 5 * s < s') (n : ℤ)
    (h : P α x s n) (h' : P α x s' n) : False := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨k', h1', h2'⟩ := h'
  have a0 : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have a1 : 5 * (s : ℝ) < s' := by exact_mod_cast hss
  have a2 : (0 : ℝ) < s := by linarith
  have a3 : (0 : ℝ) < s' := by linarith
  have b1 : 5 / (s : ℝ) < 1 := by rw [div_lt_one a2]; linarith
  have b2 : 5 / (s' : ℝ) < 1 / s := by rw [div_lt_div_iff₀ a3 a2]; linarith
  have b3 : 0 < 1 / (s : ℝ) := by positivity
  have b4 : 0 < 1 / (s' : ℝ) := by positivity
  have b5 : 1 / (s : ℝ) < 1 := by rw [div_lt_one a2]; linarith
  have k1 : (k : ℝ) - k' < 1 := by linarith
  have k2 : (k' : ℝ) - k < 1 := by linarith
  have k3 : k - k' < 1 := by exact_mod_cast k1
  have k4 : k' - k < 1 := by exact_mod_cast k2
  have : k = k' := by omega
  subst this
  linarith

/-- the character `exp(-2πit)` -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp ((-(2 * Real.pi * t) : ℝ) * Complex.I)

lemma ee_norm (t : ℝ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  exact ⟨-k, by push_cast; ring⟩

lemma ee_half : ee (1 / 2) = -1 := by
  unfold ee
  have : ((-(2 * Real.pi * (1 / 2)) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma ee_sub_one (t : ℝ) : ‖ee t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold ee
  rw [mul_comm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity)]

lemma ee_sub (s t : ℝ) : ‖ee s - ee t‖ ≤ 2 * Real.pi * |s - t| := by
  have : ee s - ee t = ee t * (ee (s - t) - 1) := by
    rw [mul_sub, ← ee_add]; ring_nf
  rw [this, norm_mul, ee_norm, one_mul]
  exact ee_sub_one _

/-- off-diagonal terms -/
noncomputable def cc (α x : ℝ) (n : ℤ) : ℂ := 1 + ee (α * n + x)

lemma cc_small (α x : ℝ) (s : ℕ) (hs : 0 < s) (n : ℤ) (h : P α x s n) :
    ‖cc α x n‖ ≤ 10 * Real.pi / s := by
  obtain ⟨k, h1, h2⟩ := h
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set t := α * n + x - 1 / 2 - k with ht
  have e1 : α * n + x = t + 1 / 2 + k := by rw [ht]; ring
  have e2 : cc α x n = -(ee t - 1) := by
    unfold cc
    rw [e1, ee_add, ee_add, ee_int, ee_half]; ring
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  rw [e2, norm_neg]
  refine (ee_sub_one t).trans ?_
  rw [abs_of_nonneg ht0]
  calc 2 * Real.pi * t ≤ 2 * Real.pi * (5 / s) := by gcongr
    _ = _ := by ring

lemma sum_supp (A B : Finset ℤ) (f : ℤ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ n ∈ A, n ∉ B → f n = 0) : ∑ n ∈ A, f n ≤ ∑ n ∈ B, f n := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun n => n ∈ B)]
  have h2 : ∑ n ∈ A.filter (fun n => n ∉ B), f n = 0 :=
    Finset.sum_eq_zero fun n hn => h n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2
  rw [h2, add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
    fun _ _ _ => h0 _

lemma sum_shift (A : Finset ℤ) (f : ℤ → ℝ) (d : ℤ) (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ n, n ∉ A → f n = 0) : ∑ n ∈ A, f (n + d) ≤ ∑ n ∈ A, f n := by
  classical
  have h1 : ∑ n ∈ A, f (n + d) = ∑ n ∈ A.image (fun n => n + d), f n := by
    rw [Finset.sum_image]
    intro a _ b _ h
    simpa using h
  rw [h1]
  exact sum_supp _ _ f h0 fun n _ hn => h n hn

lemma sum_zmod (q : ℕ) [NeZero q] (a : ℤ) (g : ZMod q → ℝ) :
    ∑ j, g j = ∑ n ∈ Finset.Ico a (a + q), g (n : ZMod q) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  symm
  refine Finset.sum_bij (fun n _ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro m hm n hn h
    rw [Finset.mem_Ico] at hm hn
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨k, hk⟩ := h
    have k1 : k < 1 := by nlinarith
    have k2 : -1 < k := by nlinarith
    have : k = 0 := by omega
    subst this
    linarith
  · intro j _
    refine ⟨a + ((j - a : ZMod q)).val, ?_, ?_⟩
    · have := ZMod.val_lt (j - a : ZMod q)
      rw [Finset.mem_Ico]; omega
    · push_cast
      rw [ZMod.natCast_zmod_val]; ring

lemma step (α x e δ1 : ℝ) (hδ1 : 0 ≤ δ1) (N l q : ℕ) [NeZero q] (hl : 0 < l) (hlq : 6 * l ≤ q)
    (p : ℤ) (w : ℤ) (h : |α - p / q| < 1 / (q : ℝ) ^ 2) (ψ : ℤ → ℂ)
    (hN : ∀ n : ℤ, (N : ℤ) ≤ |n| → ψ n = 0) (hw : ∀ n, ψ n ≠ 0 → w - l < n ∧ n < w + 2 * l)
    (hY : 0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖ψ n‖ ^ 2)
    (hJ : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖J (cc α x) ψ n - e * ψ n‖ ^ 2
      ≤ δ1 ^ 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖ψ n‖ ^ 2)
    (χ : ZMod q → ℂ) (hχ : ∀ n : ℤ, χ (n : ZMod q) = ee (p / q * n)) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∃ v : ZMod q → ℂ, v ≠ 0 ∧
      ∑ i, ‖(1 + b * χ i) * v (i + 1) + star (1 + b * χ (i - 1)) * v (i - 1) - e * v i‖ ^ 2
        ≤ (2 * δ1 + 3 * (6 * Real.pi * l / q ^ 2)) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  set T := Finset.Icc (-(N : ℤ)) N with hT
  set Y := ∑ n ∈ T, ‖ψ n‖ ^ 2 with hYd
  set γ := 6 * Real.pi * l / q ^ 2 with hγ
  have hγ0 : 0 ≤ γ := by positivity
  set β := α - p / q with hβ
  set b := ee (x + β * w) with hb
  let a : ℤ := w - l - 1
  let v : ZMod q → ℂ := fun j => ψ (a + ((j - a : ZMod q)).val)
  let c' : ℤ → ℂ := fun n => 1 + b * χ (n : ZMod q)
  have hψT : ∀ n, n ∉ T → ψ n = 0 := fun n hn => hN n (by
    rw [hT, Finset.mem_Icc] at hn; rw [le_abs]; omega)
  have hψw : ∀ n, ¬ (w - l < n ∧ n < w + 2 * l) → ψ n = 0 := fun n hn => by
    by_contra h0; exact hn (hw n h0)
  have hv1 : ∀ n, a ≤ n → n < a + q → v (n : ZMod q) = ψ n := by
    intro n h1 h2
    simp only [v]
    congr 1
    have e1 : ((n : ZMod q) - (a : ZMod q)) = ((n - a : ℤ) : ZMod q) := by push_cast; ring
    rw [e1, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  have hv2 : v ((a + q : ℤ) : ZMod q) = ψ (a + q) := by
    have e1 : ((a + q : ℤ) : ZMod q) = (a : ZMod q) := by push_cast; simp
    rw [e1, hv1 a le_rfl (by omega), hψw a (by simp only [a]; omega),
      hψw (a + q) (by simp only [a]; omega)]
  have hv3 : v ((a - 1 : ℤ) : ZMod q) = ψ (a - 1) := by
    have e1 : ((a - 1 : ℤ) : ZMod q) = ((a + q - 1 : ℤ) : ZMod q) := by push_cast; simp
    rw [e1, hv1 (a + q - 1) (by omega) (by omega), hψw (a + q - 1) (by simp only [a]; omega),
      hψw (a - 1) (by simp only [a]; omega)]
  have hv : ∀ n, a - 1 ≤ n → n ≤ a + q → v (n : ZMod q) = ψ n := by
    intro n h1 h2
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, hv3]
    rcases h2.eq_or_lt with h4 | h4
    · rw [h4, hv2]
    exact hv1 n (by omega) h4
  have hnorm : Y ≤ ∑ i, ‖v i‖ ^ 2 := by
    rw [sum_zmod q a]
    have : ∑ n ∈ Finset.Ico a (a + q), ‖v (n : ZMod q)‖ ^ 2
        = ∑ n ∈ Finset.Ico a (a + q), ‖ψ n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      rw [hv1 n hn.1 hn.2]
    rw [this]
    refine sum_supp _ _ (fun n => ‖ψ n‖ ^ 2) (fun _ => by positivity) fun n _ hn => ?_
    rw [Finset.mem_Ico] at hn
    simp [hψw n (by simp only [a] at hn; omega)]
  have hcc : ∀ n : ℤ, |n - w| ≤ 3 * (l : ℤ) → ‖c' n - cc α x n‖ ≤ γ := by
    intro n hn
    have hn' : |(n : ℝ) - w| ≤ 3 * l := by exact_mod_cast hn
    have e1 : c' n - cc α x n = ee (x + β * w + p / q * n) - ee (α * n + x) := by
      simp only [c', cc, hb]
      rw [hχ, ee_add (x + β * w) (p / q * n)]; ring
    rw [e1]
    refine (ee_sub _ _).trans ?_
    have e2 : x + β * w + p / q * n - (α * n + x) = - (β * (n - w)) := by rw [hβ]; ring
    rw [e2, abs_neg, abs_mul]
    calc _ ≤ 2 * Real.pi * (1 / (q : ℝ) ^ 2 * (3 * l)) := by gcongr
      _ = γ := by rw [hγ]; ring
  have hpt : ∀ n, ‖J c' ψ n - e * ψ n‖ ^ 2 ≤ 2 * ‖J (cc α x) ψ n - e * ψ n‖ ^ 2
      + 4 * γ ^ 2 * (‖ψ (n + 1)‖ ^ 2 + ‖ψ (n + -1)‖ ^ 2) := by
    intro n
    have b1 : ‖(c' n - cc α x n) * ψ (n + 1)‖ ≤ γ * ‖ψ (n + 1)‖ := by
      by_cases h0 : ψ (n + 1) = 0
      · simp [h0]
      · have := hw _ h0
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcc n (by rw [abs_le]; omega)) (norm_nonneg _)
    have b2 : ‖star (c' (n - 1) - cc α x (n - 1)) * ψ (n + -1)‖ ≤ γ * ‖ψ (n + -1)‖ := by
      by_cases h0 : ψ (n + -1) = 0
      · simp [h0]
      · have := hw _ h0
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (hcc (n - 1) (by rw [abs_le]; omega)) (norm_nonneg _)
    have e1 : J c' ψ n - e * ψ n = (J (cc α x) ψ n - e * ψ n)
        + (c' n - cc α x n) * ψ (n + 1) + star (c' (n - 1) - cc α x (n - 1)) * ψ (n + -1) := by
      simp only [J, star_sub, ← sub_eq_add_neg]; ring
    rw [e1]
    set u1 := J (cc α x) ψ n - e * ψ n
    set u2 := (c' n - cc α x n) * ψ (n + 1)
    set u3 := star (c' (n - 1) - cc α x (n - 1)) * ψ (n + -1)
    have t1 : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + γ * ‖ψ (n + 1)‖ + γ * ‖ψ (n + -1)‖ :=
      norm_add₃_le.trans (by linarith)
    have t2 := pow_le_pow_left₀ (norm_nonneg _) t1 2
    nlinarith [sq_nonneg (‖u1‖ - (γ * ‖ψ (n + 1)‖ + γ * ‖ψ (n + -1)‖)),
      sq_nonneg (γ * ‖ψ (n + 1)‖ - γ * ‖ψ (n + -1)‖)]
  have hT' : ∑ n ∈ T, ‖J c' ψ n - e * ψ n‖ ^ 2 ≤ (2 * δ1 ^ 2 + 8 * γ ^ 2) * Y := by
    refine (Finset.sum_le_sum fun n _ => hpt n).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have s1 := sum_shift T (fun n => ‖ψ n‖ ^ 2) 1 (fun _ => by positivity)
      (fun n hn => by simp [hψT n hn])
    have s2 := sum_shift T (fun n => ‖ψ n‖ ^ 2) (-1) (fun _ => by positivity)
      (fun n hn => by simp [hψT n hn])
    have s3 := mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity : 0 ≤ 4 * γ ^ 2)
    linarith
  refine ⟨b, ee_norm _, v, ?_, ?_⟩
  · intro h0
    have : ∑ i, ‖v i‖ ^ 2 = 0 := by rw [h0]; simp
    linarith
  · calc _ = ∑ n ∈ Finset.Ico a (a + q), ‖J c' ψ n - e * ψ n‖ ^ 2 := by
          rw [sum_zmod q a]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          have e1 : (n : ZMod q) + 1 = ((n + 1 : ℤ) : ZMod q) := by push_cast; ring
          have e2 : (n : ZMod q) - 1 = ((n - 1 : ℤ) : ZMod q) := by push_cast; ring
          rw [e1, e2, hv n (by omega) (by omega), hv (n + 1) (by omega) (by omega),
            hv (n - 1) (by omega) (by omega)]
          rfl
      _ ≤ ∑ n ∈ T, ‖J c' ψ n - e * ψ n‖ ^ 2 := by
          refine sum_supp _ _ (fun n => ‖J c' ψ n - e * ψ n‖ ^ 2) (fun _ => by positivity)
            fun n _ hn => ?_
          rw [hT, Finset.mem_Icc] at hn
          have z1 : ψ (n + 1) = 0 := hN _ (by rw [le_abs]; omega)
          have z2 : ψ (n - 1) = 0 := hN _ (by rw [le_abs]; omega)
          have z3 : ψ n = 0 := hN _ (by rw [le_abs]; omega)
          simp [J, z1, z2, z3]
      _ ≤ (2 * δ1 ^ 2 + 8 * γ ^ 2) * Y := hT'
      _ ≤ (2 * δ1 + 3 * γ) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
          refine mul_le_mul ?_ hnorm hY.le (by positivity)
          nlinarith [mul_nonneg hδ1 hγ0, sq_nonneg δ1, sq_nonneg γ]

/-- 1D approximate point -/
def Appr (α : ℝ) (e : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ (x : ℝ) (N : ℕ) (φ : ℤ → ℂ),
  (∀ n : ℤ, (N : ℤ) ≤ |n| → φ n = 0) ∧ 0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2 ∧
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖J (cc α x) φ n - e * φ n‖ ^ 2
      ≤ ε ^ 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2

open Classical in
lemma pigeon (α x : ℝ) (N M : ℕ) (hM : 0 < M) (st : ℕ → ℕ) (h6 : ∀ i, 6 ≤ st i)
    (hst : ∀ i j, i < j → 5 * st i < st j) (φ : ℤ → ℂ)
    (hφ : ∀ n : ℤ, (N : ℤ) ≤ |n| → φ n = 0) :
    ∃ i < M, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (if P α x (st i) n then ‖φ (n + 1)‖ ^ 2 + ‖φ n‖ ^ 2 else 0)
      ≤ (2 / M) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2 := by
  set T := Finset.Icc (-(N : ℤ)) N with hT
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have h1 : ∑ i ∈ Finset.range M, (2 / (M : ℝ)) * ∑ n ∈ T, ‖φ n‖ ^ 2
      < ∑ i ∈ Finset.range M, ∑ n ∈ T,
        (if P α x (st i) n then ‖φ (n + 1)‖ ^ 2 + ‖φ n‖ ^ 2 else 0) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hM⟩
      fun i hi => hcon i (Finset.mem_range.1 hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at h1
  have h2 : ∀ n ∈ T, ∑ i ∈ Finset.range M,
      (if P α x (st i) n then ‖φ (n + 1)‖ ^ 2 + ‖φ n‖ ^ 2 else 0)
      ≤ ‖φ (n + 1)‖ ^ 2 + ‖φ n‖ ^ 2 := by
    intro n _
    by_cases hex : ∃ i ∈ Finset.range M, P α x (st i) n
    · obtain ⟨i, hi, hPi⟩ := hex
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [if_pos hPi]
      · intro j _ hj
        rw [if_neg]
        intro hPj
        rcases lt_or_gt_of_ne hj with h | h
        · exact P_disj α x _ _ (h6 j) (hst j i h) n hPj hPi
        · exact P_disj α x _ _ (h6 i) (hst i j h) n hPi hPj
    · simp only [not_exists, not_and] at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      positivity
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib] at h3
  have h4 := sum_shift T (fun n => ‖φ n‖ ^ 2) 1 (fun _ => by positivity) (fun n hn => by
    rw [hT, Finset.mem_Icc] at hn
    simp [hφ n (by rw [le_abs]; omega)])
  have h5 : (M : ℝ) * (2 / M * ∑ n ∈ T, ‖φ n‖ ^ 2) = 2 * ∑ n ∈ T, ‖φ n‖ ^ 2 := by
    field_simp
  linarith

lemma chi_exists (q : ℕ) [NeZero q] (p : ℤ) (hcop : IsCoprime p (q : ℤ)) :
    ∃ (ω : ℂ) (χ : ZMod q → ℂ), IsPrimitiveRoot ω q ∧ (∀ i, χ (i + 1) = ω * χ i) ∧
      (∀ i, ‖χ i‖ = 1) ∧ ∀ n : ℤ, χ (n : ZMod q) = ee (p / q * n) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hprim := (Complex.isPrimitiveRoot_exp q hq0).zpow_of_gcd_eq_one (-p)
    (Int.isCoprime_iff_gcd_eq_one.1 hcop.neg_left)
  have hω : (Complex.exp (2 * Real.pi * Complex.I / q)) ^ (-p) = ee (p / q) := by
    rw [← Complex.exp_int_mul]
    unfold ee
    congr 1
    push_cast
    field_simp
  rw [hω] at hprim
  have hper : ∀ (n k : ℤ), ee (p / q * ((n + q * k : ℤ) : ℝ)) = ee (p / q * n) := by
    intro n k
    have : (p : ℝ) / q * ((n + q * k : ℤ) : ℝ) = p / q * n + ((p * k : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [this, ee_add, ee_int, mul_one]
  let χ : ZMod q → ℂ := fun j => ee (p / q * ((j.val : ℤ) : ℝ))
  have hχ : ∀ n : ℤ, χ (n : ZMod q) = ee (p / q * n) := by
    intro n
    simp only [χ]
    rw [ZMod.val_intCast, ← hper (n % q) (n / q), Int.emod_add_mul_ediv]
  refine ⟨ee (p / q), χ, hprim, ?_, fun i => ee_norm _, hχ⟩
  intro i
  have h1 : i = ((i.val : ℤ) : ZMod q) := by simp
  have h2 : i + 1 = (((i.val : ℤ) + 1 : ℤ) : ZMod q) := by
    rw [Int.cast_add, ← h1, Int.cast_one]
  rw [h2, hχ]
  simp only [χ]
  rw [← ee_add]
  congr 1
  push_cast
  ring

lemma zero1 (α : ℝ) (hα : Irrational α) (S : Set ℝ) (hS : ∀ e ∈ S, Appr α e) : volume S = 0 := by
  classical
  have main : ∀ L : ℕ, 0 < L → volume S ≤ ENNReal.ofReal (40000 / L) := by
    intro L hL
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    choose pN sN hsN hcopN happN using dirichlet α hα
    let Qs : ℕ → ℕ := fun i => Nat.rec 6 (fun _ Q => 5 * sN Q) i
    let st : ℕ → ℕ := fun i => sN (Qs i)
    have hQs : ∀ i, Qs (i + 1) = 5 * st i := fun i => rfl
    have hstep : ∀ i, 5 * st i < st (i + 1) := fun i => by
      have := hsN (Qs (i + 1)); rwa [hQs] at this
    have h6 : ∀ i, 6 ≤ st i := by
      intro i
      induction i with
      | zero => exact (hsN 6).le
      | succ i ih => have := hstep i; omega
    have hst : ∀ i j, i < j → 5 * st i < st j := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact hstep i
      | succ j _ ih => have := hstep j; omega
    set M := L ^ 4 with hM
    have hM0 : 0 < M := by positivity
    set Q := 12 * L * st M with hQ
    set q := sN Q with hq
    set p := pN Q
    have hqQ : Q < q := hsN Q
    have hcop : IsCoprime p (q : ℤ) := hcopN Q
    have happ : |α - p / q| < 1 / (q : ℝ) ^ 2 := happN Q
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hqQ
    have : NeZero q := ⟨hq0.ne'⟩
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    set l := q / (6 * L) with hld
    have h6L : 0 < 6 * L := by omega
    have hl1 : l * (6 * L) ≤ q := Nat.div_mul_le_self _ _
    have hl2 : q < (l + 1) * (6 * L) := by
      have := Nat.lt_div_mul_add (a := q) h6L
      rw [← hld] at this
      calc q < l * (6 * L) + 6 * L := this
        _ = _ := by ring
    have hlst : st M ≤ l := by
      rw [hld, Nat.le_div_iff_mul_le h6L]
      have : st M * (6 * L) ≤ Q := by rw [hQ]; nlinarith [Nat.zero_le (L * st M)]
      omega
    have hl0 : 0 < l := lt_of_lt_of_le (by have := h6 M; omega) hlst
    have hl0r : (1 : ℝ) ≤ l := by exact_mod_cast hl0
    have hlq : 6 * l ≤ q := by nlinarith [Nat.mul_le_mul_left (6 * l) hL]
    have hl1r : (l : ℝ) * (6 * L) ≤ q := by exact_mod_cast hl1
    have hl2r : (q : ℝ) ≤ (l + 1) * (6 * L) := by exact_mod_cast hl2.le
    have hl3r : (q : ℝ) ≤ 12 * L * l := by nlinarith
    obtain ⟨ω, χ, hω, hχ, hχ1, hχn⟩ := chi_exists q p hcop
    set δ1 : ℝ := 640 / (L ^ 2 * l) with hδ1
    have hδ10 : 0 ≤ δ1 := by positivity
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    refine (rational_meas χ ω hω hχ hχ1 (2 * δ1 + 3 * (6 * Real.pi * l / q ^ 2)) (by positivity)
      S ?_).trans ?_
    · intro e he
      obtain ⟨x, N, φ, hφ, hX, hE⟩ := hS e he (1 / (L ^ 2 * l)) (by positivity)
      obtain ⟨i, hiM, hi⟩ := pigeon α x N M hM0 st h6 hst φ hφ
      have hsi : 0 < st i := by have := h6 i; omega
      obtain ⟨r, hr1, hr2⟩ := exists_r α x (pN (Qs i)) (st i) hsi (hcopN _) (happN _)
      obtain ⟨w, hw1, hw2⟩ := window (cc α x) φ N l (st i) hl0 hsi r hr1 (P α x (st i)) hr2
        (10 * Real.pi) (2 / M) (1 / (L ^ 2 * l)) e
        (fun n hn => cc_small α x (st i) hsi n hn) hφ hX hi hE
      have hsil : st i ≤ l := by have := hst i M hiM; omega
      refine step α x e δ1 hδ10 N l q hl0 hlq p w happ (fun n => (G l (r n - w) : ℂ) * φ n)
        (fun n hn => by simp [hφ n hn]) ?_ hw1 (hw2.trans ?_) χ hχn
      · intro n hn
        have h1 : |r n - w| < l := by
          by_contra hcon
          apply hn
          simp [G_zero l _ (not_lt.1 hcon)]
        have h2 := hr1 n
        rw [abs_lt] at h1
        omega
      · refine mul_le_mul_of_nonneg_right ?_ hw1.le
        have hMr : (M : ℝ) = (L : ℝ) ^ 4 := by rw [hM]; push_cast; ring
        rw [hMr, hδ1]
        have e1 : 24 * (1 / ((L : ℝ) ^ 2 * l)) ^ 2
            + 192 * (10 * Real.pi) ^ 2 * (2 / (L : ℝ) ^ 4) / (l : ℝ) ^ 2
            = (24 + 38400 * Real.pi ^ 2) * (1 / ((L : ℝ) ^ 2 * l) ^ 2) := by
          field_simp; ring
        have e2 : (640 / ((L : ℝ) ^ 2 * l)) ^ 2 = 409600 * (1 / ((L : ℝ) ^ 2 * l) ^ 2) := by
          field_simp; norm_num
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    · apply ENNReal.ofReal_le_ofReal
      have t1 : 4 * (Real.pi / q) ≤ 13 / L := by
        have : (L : ℝ) ≤ q := by nlinarith
        calc 4 * (Real.pi / q) ≤ 4 * (Real.pi / L) := by gcongr
          _ = (4 * Real.pi) / L := by ring
          _ ≤ 13 / L := by gcongr; linarith
      have t2 : 2 * q * (2 * δ1) ≤ 30720 / L := by
        rw [hδ1]
        have : 2 * (q : ℝ) * (2 * (640 / (L ^ 2 * l))) = 2560 * q / (L ^ 2 * l) := by ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (q : ℝ) * L ≤ 12 * L * l * L := by gcongr
        nlinarith
      have t3 : 2 * q * (3 * (6 * Real.pi * l / q ^ 2)) ≤ 19 / L := by
        have : 2 * (q : ℝ) * (3 * (6 * Real.pi * l / q ^ 2)) = 36 * Real.pi * l / q := by
          field_simp; ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 6 * Real.pi * (l * (6 * L)) ≤ 6 * Real.pi * q := by gcongr
        nlinarith
      have t4 : (40000 : ℝ) / L = 13 / L + 30720 / L + 19 / L + 9248 / L := by ring
      have t5 : (0 : ℝ) ≤ 9248 / L := by positivity
      rw [t4, mul_add]
      linarith
  have hlim : Filter.Tendsto (fun L : ℕ => ENNReal.ofReal (40000 / (L : ℝ))) Filter.atTop
      (nhds 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (40000 : ℝ))
    simpa using this
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  exact main L hL
end arith

section twod
open OMA.S_mo_291168

/-- phases -/
noncomputable def uu (t : ℝ) : ℂ := Complex.exp ((t : ℝ) * Complex.I)

lemma uu_norm (t : ℝ) : ‖uu t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma uu_add (s t : ℝ) : uu (s + t) = uu s * uu t := by
  unfold uu
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma uu_star (t : ℝ) : star (uu t) = uu (-t) := by
  unfold uu
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

lemma uu_ne (t : ℝ) : uu t ≠ 0 := Complex.exp_ne_zero _

lemma ee_uu (t : ℝ) : ee t = uu (-(2 * Real.pi * t)) := rfl

lemma lap_apply (α lam : ℝ) (ψ : H) (p : ℤ × ℤ) :
    (magneticLaplacian α lam ψ) p = uu (-(Real.pi * α * (p.2 : ℝ))) * ψ (p.1 + 1, p.2)
      + uu (Real.pi * α * (p.2 : ℝ)) * ψ (p.1 - 1, p.2)
      + lam * (uu (Real.pi * α * (p.1 : ℝ)) * ψ (p.1, p.2 + 1)
        + uu (-(Real.pi * α * (p.1 : ℝ))) * ψ (p.1, p.2 - 1)) := by
  have h : (magneticLaplacian α lam ψ) p
      = uu (-(Real.pi * α * (p.2 : ℝ))) * ψ (p.1 + 1, p.2 + 0)
      + uu (Real.pi * α * (p.2 : ℝ)) * ψ (p.1 + -1, p.2 + 0)
      + lam * (uu (Real.pi * α * (p.1 : ℝ)) * ψ (p.1 + 0, p.2 + 1)
        + uu (-(Real.pi * α * (p.1 : ℝ))) * ψ (p.1 + 0, p.2 + -1)) := rfl
  rw [h]
  simp only [add_zero, ← sub_eq_add_neg]

lemma shift_adj (σ σ' : ℤ × ℤ ≃ ℤ × ℤ) (ph ph' : ℤ × ℤ → ℂ) (h : ∀ p, ‖ph p‖ = 1)
    (h' : ∀ p, ‖ph' p‖ = 1) (hσ : ∀ p, σ' (σ p) = p) (hph : ∀ p, ph' (σ p) = star (ph p))
    (x y : H) : inner ℂ (magShift σ ph h x) y = inner ℂ x (magShift σ' ph' h' y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← Equiv.tsum_eq σ (fun p => inner ℂ (x p) ((magShift σ' ph' h' y) p))]
  refine tsum_congr fun p => ?_
  have e1 : (magShift σ ph h x) p = ph p * x (σ p) := rfl
  have e2 : (magShift σ' ph' h' y) (σ p) = ph' (σ p) * y (σ' (σ p)) := rfl
  rw [e1, e2, hσ, hph, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  simp only [Complex.star_def]
  ring

lemma lap_sa (α lam : ℝ) : IsSelfAdjoint (magneticLaplacian α lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have key : ∀ (a b : ℤ) (f g : ℤ × ℤ → ℝ), (∀ p : ℤ × ℤ, g (p.1 + a, p.2 + b) = - f p) →
      ∀ (h : ∀ p, ‖uu (f p)‖ = 1) (h' : ∀ p, ‖uu (g p)‖ = 1),
      inner ℂ (magShift (intShift a b) (fun p => uu (f p)) h x) y
        = inner ℂ x (magShift (intShift (-a) (-b)) (fun p => uu (g p)) h' y) := by
    intro a b f g hfg h h'
    refine shift_adj _ _ _ _ h h' ?_ ?_ x y
    · intro p
      change (p.1 + a + -a, p.2 + b + -b) = p
      ext <;> simp
    · intro p
      change uu (g (p.1 + a, p.2 + b)) = star (uu (f p))
      rw [hfg, uu_star]
  have k1 := key 1 0 (fun p => -(Real.pi * α * (p.2 : ℝ))) (fun p => Real.pi * α * (p.2 : ℝ))
    (fun p => by push_cast; ring) (fun _ => uu_norm _) (fun _ => uu_norm _)
  have k2 := key (-1) 0 (fun p => Real.pi * α * (p.2 : ℝ)) (fun p => -(Real.pi * α * (p.2 : ℝ)))
    (fun p => by push_cast; ring) (fun _ => uu_norm _) (fun _ => uu_norm _)
  have k3 := key 0 1 (fun p => Real.pi * α * (p.1 : ℝ)) (fun p => -(Real.pi * α * (p.1 : ℝ)))
    (fun p => by push_cast; ring) (fun _ => uu_norm _) (fun _ => uu_norm _)
  have k4 := key 0 (-1) (fun p => -(Real.pi * α * (p.1 : ℝ))) (fun p => Real.pi * α * (p.1 : ℝ))
    (fun p => by push_cast; ring) (fun _ => uu_norm _) (fun _ => uu_norm _)
  simp only [neg_zero, neg_neg] at k1 k2 k3 k4
  have hd : ∀ z : H, magneticLaplacian α lam z
      = magShift (intShift 1 0) (fun p => uu (-(Real.pi * α * (p.2 : ℝ)))) (fun _ => uu_norm _) z
      + magShift (intShift (-1) 0) (fun p => uu (Real.pi * α * (p.2 : ℝ))) (fun _ => uu_norm _) z
      + (lam : ℂ) • (magShift (intShift 0 1) (fun p => uu (Real.pi * α * (p.1 : ℝ)))
          (fun _ => uu_norm _) z
        + magShift (intShift 0 (-1)) (fun p => uu (-(Real.pi * α * (p.1 : ℝ))))
          (fun _ => uu_norm _) z) := fun z => rfl
  change inner ℂ (magneticLaplacian α lam x) y = inner ℂ x (magneticLaplacian α lam y)
  rw [hd x, hd y, inner_add_left, inner_add_left, inner_smul_left, inner_add_left,
    inner_add_right, inner_add_right, inner_smul_right, inner_add_right, k1, k2, k3, k4,
    Complex.conj_ofReal]
  ring

lemma hs2 (f : H) : HasSum (fun p => ‖f p‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  simpa using h

lemma sum_le_sq (f : H) (s : Finset (ℤ × ℤ)) : ∑ p ∈ s, ‖f p‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  sum_le_hasSum s (fun _ _ => by positivity) (hs2 f)

lemma translate (α lam : ℝ) (μ : ℂ) (f : H) (hf : magneticLaplacian α lam f = μ • f)
    (n m : ℤ × ℤ) : ∃ f' : H, magneticLaplacian α lam f' = μ • f' ∧ ‖f'‖ = ‖f‖ ∧
      ‖f' m‖ = ‖f n‖ := by
  let a : ℤ × ℤ := (n.1 - m.1, n.2 - m.2)
  let ph : ℤ × ℤ → ℝ := fun p => Real.pi * α * ((p.2 : ℝ) * a.1 - (p.1 : ℝ) * a.2)
  let U := magShift (intShift a.1 a.2) (fun p => uu (ph p)) (fun _ => uu_norm _)
  have hU : ∀ p, (U f) p = uu (ph p) * f (p.1 + a.1, p.2 + a.2) := fun p => rfl
  refine ⟨U f, ?_, U.norm_map f, ?_⟩
  · ext p
    have h1 := congrArg (fun z : H => z (p.1 + a.1, p.2 + a.2)) hf
    simp only at h1
    rw [lap_apply] at h1
    have h1' : _ = μ * f (p.1 + a.1, p.2 + a.2) := h1
    rw [lap_apply]
    change _ = μ * (U f) p
    rw [hU, hU, hU, hU, hU]
    simp only
    have c1 : uu (-(Real.pi * α * (p.2 : ℝ))) * uu (ph (p.1 + 1, p.2))
        = uu (ph p) * uu (-(Real.pi * α * ((p.2 + a.2 : ℤ) : ℝ))) := by
      rw [← uu_add, ← uu_add]; congr 1; simp only [ph]; push_cast; ring
    have c2 : uu (Real.pi * α * (p.2 : ℝ)) * uu (ph (p.1 - 1, p.2))
        = uu (ph p) * uu (Real.pi * α * ((p.2 + a.2 : ℤ) : ℝ)) := by
      rw [← uu_add, ← uu_add]; congr 1; simp only [ph]; push_cast; ring
    have c3 : uu (Real.pi * α * (p.1 : ℝ)) * uu (ph (p.1, p.2 + 1))
        = uu (ph p) * uu (Real.pi * α * ((p.1 + a.1 : ℤ) : ℝ)) := by
      rw [← uu_add, ← uu_add]; congr 1; simp only [ph]; push_cast; ring
    have c4 : uu (-(Real.pi * α * (p.1 : ℝ))) * uu (ph (p.1, p.2 - 1))
        = uu (ph p) * uu (-(Real.pi * α * ((p.1 + a.1 : ℤ) : ℝ))) := by
      rw [← uu_add, ← uu_add]; congr 1; simp only [ph]; push_cast; ring
    have i1 : p.1 + 1 + a.1 = p.1 + a.1 + 1 := by ring
    have i2 : p.1 - 1 + a.1 = p.1 + a.1 - 1 := by ring
    have i3 : p.2 + 1 + a.2 = p.2 + a.2 + 1 := by ring
    have i4 : p.2 - 1 + a.2 = p.2 + a.2 - 1 := by ring
    rw [i1, i2, i3, i4]
    linear_combination (f (p.1 + a.1 + 1, p.2 + a.2)) * c1 + (f (p.1 + a.1 - 1, p.2 + a.2)) * c2
      + lam * (f (p.1 + a.1, p.2 + a.2 + 1)) * c3 + lam * (f (p.1 + a.1, p.2 + a.2 - 1)) * c4
      + uu (ph p) * h1'
  · rw [hU, norm_mul, uu_norm, one_mul]
    have hmn : ((m.1 + a.1, m.2 + a.2) : ℤ × ℤ) = n := by
      simp only [a]
      ext <;> simp
    exact congrArg (fun z => ‖f z‖) hmn

lemma ucp (α lam : ℝ) (μ : ℂ) (f : H) (hf : magneticLaplacian α lam f = μ • f) (M : ℕ)
    (h1 : ∀ j : ℤ, 0 ≤ j → j < M → f (-1, j) = 0 ∧ f (0, j) = 0)
    (h2 : ∀ i : ℤ, 0 ≤ i → i < M → f (i, -1) = 0 ∧ f (i, (M : ℤ)) = 0) :
    ∀ i : ℕ, i < M → ∀ j : ℤ, 0 ≤ j → j < M → f ((i : ℤ) - 1, j) = 0 ∧ f ((i : ℤ), j) = 0 := by
  intro i
  induction i with
  | zero =>
    intro _ j hj hj'
    simpa using h1 j hj hj'
  | succ i ih =>
    intro hi j hj hj'
    have ih' := ih (by omega)
    have e0 : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
    have e1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
    rw [e0, e1]
    refine ⟨(ih' j hj hj').2, ?_⟩
    have a1 : f ((i : ℤ), j + 1) = 0 := by
      by_cases h : j + 1 = M
      · rw [h]; exact (h2 i (by omega) (by omega)).2
      · exact (ih' (j + 1) (by omega) (by omega)).2
    have a2 : f ((i : ℤ), j - 1) = 0 := by
      by_cases h : j = 0
      · rw [h]; exact (h2 i (by omega) (by omega)).1
      · exact (ih' (j - 1) (by omega) (by omega)).2
    have h3 := congrArg (fun z : H => z ((i : ℤ), j)) hf
    simp only at h3
    rw [lap_apply] at h3
    have h3' : _ = μ * f ((i : ℤ), j) := h3
    simp only at h3'
    rw [a1, a2, (ih' j hj hj').1, (ih' j hj hj').2] at h3'
    simp only [mul_zero, add_zero] at h3'
    exact (mul_eq_zero.1 h3').resolve_left (uu_ne _)

lemma no_eig (α lam : ℝ) (μ : ℂ) (ψ : H) (hψ : magneticLaplacian α lam ψ = μ • ψ) : ψ = 0 := by
  classical
  let S : H →L[ℂ] H := magneticLaplacian α lam - μ • ContinuousLinearMap.id ℂ H
  let K : Submodule ℂ H := LinearMap.ker S.toLinearMap
  have hK : ∀ f : H, f ∈ K ↔ magneticLaplacian α lam f = μ • f := by
    intro f
    rw [LinearMap.mem_ker]
    change magneticLaplacian α lam f - μ • f = 0 ↔ _
    exact sub_eq_zero
  have hKc : IsClosed (K : Set H) := S.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  have hg : ∀ n : ℤ × ℤ, ∃ g ∈ K, ∀ f ∈ K, inner ℂ g f = f n := by
    intro n
    refine ⟨K.starProjection (lp.single 2 n (1 : ℂ)), Submodule.starProjection_apply_mem _ _,
      fun f hf => ?_⟩
    have h1 := Submodule.starProjection_inner_eq_zero (K := K) (lp.single 2 n (1 : ℂ)) f hf
    rw [inner_sub_left, sub_eq_zero, lp.inner_single_left] at h1
    rw [← h1]
    simp
  choose g hgK hgf using hg
  have hgn : ∀ n, (g n) n = ((‖g n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [← hgf n (g n) (hgK n), inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hconst : ∀ n m, ‖g n‖ ≤ ‖g m‖ := by
    intro n m
    obtain ⟨f', h1, h2, h3⟩ := translate α lam μ (g n) ((hK _).1 (hgK n)) n m
    rw [← hgf m f' ((hK _).2 h1), hgn n, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h3
    have h4 := norm_inner_le_norm (𝕜 := ℂ) (g m) f'
    rw [h3, h2] at h4
    rcases (norm_nonneg (g n)).eq_or_lt with h5 | h5
    · rw [← h5]; exact norm_nonneg _
    · rw [sq] at h4
      exact le_of_mul_le_mul_right h4 h5
  by_contra hne
  have hex : ∃ n, ψ n ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hne
    ext n
    exact h n
  obtain ⟨n0, hn0⟩ := hex
  have hk : 0 < ‖g n0‖ := by
    rw [norm_pos_iff]
    intro h
    apply hn0
    rw [← hgf n0 ψ ((hK _).2 hψ), h, inner_zero_left]
  set k := ‖g n0‖ with hkd
  have hkn : ∀ n, ‖g n‖ = k := fun n => le_antisymm (hconst _ _) (hconst _ _)
  have main : ∀ M : ℕ, (M : ℝ) ^ 2 * k ^ 2 ≤ 4 * M := by
    intro M
    let Γ : Finset (ℤ × ℤ) := (({-1, 0} : Finset ℤ) ×ˢ Finset.Ico (0 : ℤ) M)
      ∪ (Finset.Ico (0 : ℤ) M ×ˢ ({-1, (M : ℤ)} : Finset ℤ))
    let B : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M
    have hΓ : Γ.card ≤ 4 * M := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_product, Int.card_Ico]
      have c1 : ({-1, 0} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      have c2 : ({-1, (M : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      have c3 : ((M : ℤ) - 0).toNat = M := by simp
      rw [c3]
      nlinarith
    have hB : B.card = M ^ 2 := by
      rw [Finset.card_product, Int.card_Ico]; simp [sq]
    have hvan : ∀ f ∈ K, (∀ γ ∈ Γ, f γ = 0) → ∀ n ∈ B, f n = 0 := by
      intro f hf hfΓ n hn
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hn
      have := ucp α lam μ f ((hK _).1 hf) M
        (fun j h0 h1 => ⟨hfΓ _ (by simp [Γ, h0, h1]), hfΓ _ (by simp [Γ, h0, h1])⟩)
        (fun i h0 h1 => ⟨hfΓ _ (by simp [Γ, h0, h1]), hfΓ _ (by simp [Γ, h0, h1])⟩)
        n.1.toNat (by omega) n.2 hn.2.1 hn.2.2
      have h3 := this.2
      rw [Int.toNat_of_nonneg hn.1.1] at h3
      exact h3
    let W : Submodule ℂ H := Submodule.span ℂ ((Γ.image g : Finset H) : Set H)
    have : FiniteDimensional ℂ W := FiniteDimensional.span_finset ℂ _
    have hWK : W ≤ K := by
      apply Submodule.span_le.2
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨γ, _, rfl⟩ := hx
      exact hgK γ
    have hWd : Module.finrank ℂ W ≤ 4 * M :=
      (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans hΓ)
    have hgW : ∀ n ∈ B, g n ∈ W := by
      intro n hn
      set h := g n - W.starProjection (g n) with hh
      have hPW : W.starProjection (g n) ∈ W := Submodule.starProjection_apply_mem _ _
      have hhK : h ∈ K := K.sub_mem (hgK n) (hWK hPW)
      have horth : ∀ w ∈ W, inner ℂ w h = 0 := by
        intro w hw
        have := Submodule.starProjection_inner_eq_zero (K := W) (g n) w hw
        rw [← inner_conj_symm, this, map_zero]
      have hhΓ : ∀ γ ∈ Γ, h γ = 0 := by
        intro γ hγ
        rw [← hgf γ h hhK]
        exact horth _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem g hγ)))
      have hhn : h n = 0 := hvan h hhK hhΓ n hn
      rw [← hgf n h hhK] at hhn
      have h0 : inner ℂ h h = 0 := by
        conv_lhs => rw [hh, inner_sub_left, ← hh]
        rw [hhn, horth _ hPW, sub_zero]
      have h1 : h = 0 := inner_self_eq_zero.1 h0
      rw [hh, sub_eq_zero] at h1
      rw [h1]; exact hPW
    let b := stdOrthonormalBasis ℂ W
    have hnorm : ∀ n ∈ B, k ^ 2 = ∑ i, ‖(b i : H) n‖ ^ 2 := by
      intro n hn
      have h1 := b.sum_sq_norm_inner_right ⟨g n, hgW n hn⟩
      rw [Submodule.coe_norm, hkn] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hgf n (b i : H) (hWK (b i).2), Submodule.coe_inner, norm_inner_symm]
    have h2 : (M : ℝ) ^ 2 * k ^ 2 = ∑ n ∈ B, ∑ i, ‖(b i : H) n‖ ^ 2 := by
      rw [← Finset.sum_congr rfl hnorm, Finset.sum_const, hB, nsmul_eq_mul]
      push_cast; ring
    rw [h2, Finset.sum_comm]
    calc ∑ i, ∑ n ∈ B, ‖(b i : H) n‖ ^ 2 ≤ ∑ _i : Fin (Module.finrank ℂ W), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (sum_le_sq (b i : H) B).trans (le_of_eq ?_)
          have : ‖(b i : H)‖ = 1 := by
            rw [← Submodule.coe_norm]; exact b.orthonormal.1 i
          rw [this]; norm_num
      _ = (Module.finrank ℂ W : ℝ) := by simp
      _ ≤ 4 * M := by exact_mod_cast hWd
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / k ^ 2)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  rw [div_lt_iff₀ (by positivity)] at hM
  have := main M
  nlinarith

lemma ee_eq_one (t : ℝ) (h : ee t = 1) : ∃ n : ℤ, t = n := by
  unfold ee at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  have h1 : ((-(2 * Real.pi * t) : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]; push_cast; ring
  have h2 : -(2 * Real.pi * t) = n * (2 * Real.pi) := by exact_mod_cast h1
  have hpi := Real.pi_pos
  push_cast
  have h3 : 2 * Real.pi * (t + n) = 0 := by linarith
  have := (mul_eq_zero.1 h3).resolve_left (by positivity)
  linarith

lemma ee_star (t : ℝ) : star (ee t) = ee (-t) := by
  rw [ee_uu, ee_uu, uu_star]; congr 1; ring

lemma ee_nat (t : ℝ) (j : ℕ) : ee (j * t) = ee t ^ j := by
  induction j with
  | zero => have := ee_int 0; simpa using this
  | succ j ih => rw [pow_succ, ← ih, ← ee_add]; congr 1; push_cast; ring

lemma planch (N K : ℕ) (hK : 2 * N < K) (a : ℤ → ℂ) :
    ∑ j ∈ Finset.range K, ‖∑ m ∈ Finset.Icc (-(N : ℤ)) N, a m * ee (-(m * ((j : ℝ) / K)))‖ ^ 2
      = K * ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ‖a m‖ ^ 2 := by
  set T := Finset.Icc (-(N : ℤ)) N with hT
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have horth : ∀ m ∈ T, ∀ m' ∈ T, ∑ j ∈ Finset.range K,
      ee (-(m * ((j : ℝ) / K))) * star (ee (-(m' * ((j : ℝ) / K)))) = if m = m' then (K : ℂ) else 0 := by
    intro m hm m' hm'
    rw [hT, Finset.mem_Icc] at hm hm'
    have h1 : ∀ j : ℕ, ee (-(m * ((j : ℝ) / K))) * star (ee (-(m' * ((j : ℝ) / K))))
        = ee (((m' - m : ℤ) : ℝ) / K) ^ j := by
      intro j
      rw [ee_star, ← ee_add, ← ee_nat]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    split_ifs with h
    · subst h
      have : ee (((m - m : ℤ) : ℝ) / K) = 1 := by
        have := ee_int 0; simpa using this
      rw [this]; simp
    · have hz1 : ee (((m' - m : ℤ) : ℝ) / K) ≠ 1 := by
        intro h1
        obtain ⟨n, hn⟩ := ee_eq_one _ h1
        rw [div_eq_iff hK0.ne'] at hn
        have hn' : m' - m = n * K := by exact_mod_cast hn
        have k1 : n < 1 := by nlinarith
        have k2 : -1 < n := by nlinarith
        have : n = 0 := by omega
        subst this
        apply h; omega
      have hz2 : ee (((m' - m : ℤ) : ℝ) / K) ^ K = 1 := by
        rw [← ee_nat, mul_div_cancel₀ _ hK0.ne', ee_int]
      have h3 := mul_neg_geom_sum (ee (((m' - m : ℤ) : ℝ) / K)) K
      rw [hz2, sub_self] at h3
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hz1))
  have hC : ((∑ j ∈ Finset.range K, ‖∑ m ∈ T, a m * ee (-(m * ((j : ℝ) / K)))‖ ^ 2 : ℝ) : ℂ)
      = ((K * ∑ m ∈ T, ‖a m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
    calc _ = ∑ j ∈ Finset.range K, ∑ m ∈ T, ∑ m' ∈ T, (a m * star (a m')) *
          (ee (-(m * ((j : ℝ) / K))) * star (ee (-(m' * ((j : ℝ) / K))))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsq, star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
          rw [star_mul']; ring
      _ = ∑ m ∈ T, ∑ m' ∈ T, (a m * star (a m')) * ∑ j ∈ Finset.range K,
          (ee (-(m * ((j : ℝ) / K))) * star (ee (-(m' * ((j : ℝ) / K))))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ m ∈ T, ∑ m' ∈ T, (a m * star (a m')) * (if m = m' then (K : ℂ) else 0) :=
          Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun m' hm' => by
            rw [horth m hm m' hm']
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hm, if_true]
          rw [hsq]; ring
  exact_mod_cast hC

lemma sum_shift_eq (N : ℕ) (f : ℤ → ℂ) (d : ℤ) (hd : |d| ≤ 1)
    (hf : ∀ m : ℤ, (N : ℤ) ≤ |m| → f m = 0) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, f (m + d) = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, f m := by
  rw [abs_le] at hd
  have t1 : ∑' m, f m = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, f m := tsum_eq_sum fun m hm => by
    rw [Finset.mem_Icc] at hm
    exact hf _ (by rw [le_abs]; omega)
  have t2 : ∑' m, f (m + d) = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, f (m + d) :=
    tsum_eq_sum fun m hm => by
      rw [Finset.mem_Icc] at hm
      exact hf _ (by rw [le_abs]; omega)
  rw [← t1, ← t2]
  exact (Equiv.addRight d).tsum_eq f

/-- gauge transform to the chiral coordinates -/
noncomputable def tw (α : ℝ) (f : H) (n m : ℤ) : ℂ :=
  uu (Real.pi * α * ((n : ℝ) * m)) * f (m, n - m)

lemma tw_lap (α : ℝ) (f : H) (n m : ℤ) :
    tw α (magneticLaplacian α 1 f) n m
      = ee (α * n + α / 2) * tw α f (n + 1) (m + 1) + tw α f (n + 1) m
        + ee (-(α * (n - 1) + α / 2)) * tw α f (n - 1) (m - 1) + tw α f (n - 1) m := by
  unfold tw
  rw [lap_apply]
  simp only [ee_uu]
  have i1 : n + 1 - (m + 1) = n - m := by ring
  have i2 : n + 1 - m = n - m + 1 := by ring
  have i3 : n - 1 - (m - 1) = n - m := by ring
  have i4 : n - 1 - m = n - m - 1 := by ring
  rw [i1, i2, i3, i4]
  have c1 : uu (Real.pi * α * ((n : ℝ) * m)) * uu (-(Real.pi * α * ((n - m : ℤ) : ℝ)))
      = uu (-(2 * Real.pi * (α * n + α / 2)))
        * uu (Real.pi * α * (((n + 1 : ℤ) : ℝ) * ((m + 1 : ℤ) : ℝ))) := by
    rw [← uu_add, ← uu_add]; congr 1; push_cast; ring
  have c2 : uu (Real.pi * α * ((n : ℝ) * m)) * uu (Real.pi * α * ((n - m : ℤ) : ℝ))
      = uu (-(2 * Real.pi * -(α * (n - 1) + α / 2)))
        * uu (Real.pi * α * (((n - 1 : ℤ) : ℝ) * ((m - 1 : ℤ) : ℝ))) := by
    rw [← uu_add, ← uu_add]; congr 1; push_cast; ring
  have c3 : uu (Real.pi * α * ((n : ℝ) * m)) * uu (Real.pi * α * (m : ℝ))
      = uu (Real.pi * α * (((n + 1 : ℤ) : ℝ) * m)) := by
    rw [← uu_add]; congr 1; push_cast; ring
  have c4 : uu (Real.pi * α * ((n : ℝ) * m)) * uu (-(Real.pi * α * (m : ℝ)))
      = uu (Real.pi * α * (((n - 1 : ℤ) : ℝ) * m)) := by
    rw [← uu_add]; congr 1; push_cast; ring
  push_cast at c1 c2 c3 c4 ⊢
  linear_combination (f (m + 1, n - m)) * c1 + (f (m - 1, n - m)) * c2
    + (f (m, n - m + 1)) * c3 + (f (m, n - m - 1)) * c4

lemma tw_norm (α : ℝ) (f : H) (n m : ℤ) : ‖tw α f n m‖ = ‖f (m, n - m)‖ := by
  unfold tw; rw [norm_mul, uu_norm, one_mul]

lemma fiber (α e ε : ℝ) (ψ : H) (N : ℕ)
    (hN : ∀ n m : ℤ, (N : ℤ) ≤ |n| ∨ (N : ℤ) ≤ |m| → ψ (m, n - m) = 0)
    (h : ‖magneticLaplacian α 1 ψ - (e : ℂ) • ψ‖ < ε * ‖ψ‖) :
    ∃ (x : ℝ) (φ : ℤ → ℂ),
      (∀ n : ℤ, (N : ℤ) ≤ |n| → φ n = 0) ∧ 0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2 ∧
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖J (cc α x) φ n - e * φ n‖ ^ 2
        ≤ ε ^ 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖φ n‖ ^ 2 := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  set T := Finset.Icc (-(N : ℤ)) N with hT
  set K := 2 * N + 1 with hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set χf := magneticLaplacian α 1 ψ - (e : ℂ) • ψ with hχf
  let φ : ℕ → ℤ → ℂ := fun j n => ∑ m ∈ T, tw α ψ n m * ee (-(m * ((j : ℝ) / K)))
  have htw0 : ∀ n m : ℤ, (N : ℤ) ≤ |n| ∨ (N : ℤ) ≤ |m| → tw α ψ n m = 0 := fun n m hnm => by
    unfold tw; rw [hN n m hnm, mul_zero]
  have hφ0 : ∀ j (n : ℤ), (N : ℤ) ≤ |n| → φ j n = 0 := fun j n hn =>
    Finset.sum_eq_zero fun m _ => by rw [htw0 n m (Or.inl hn), zero_mul]
  have hinter : ∀ (j : ℕ) (n : ℤ), J (cc α (α / 2 + (j : ℝ) / K)) (φ j) n - e * φ j n
      = ∑ m ∈ T, tw α χf n m * ee (-(m * ((j : ℝ) / K))) := by
    intro j n
    set u : ℝ := (j : ℝ) / K with hu
    have s1 : ∑ m ∈ T, tw α ψ (n + 1) (m + 1) * ee (-(((m + 1 : ℤ) : ℝ) * u)) = φ j (n + 1) :=
      sum_shift_eq N (fun m => tw α ψ (n + 1) m * ee (-((m : ℝ) * u))) 1 (by simp)
        (fun m hm => by rw [htw0 _ m (Or.inr hm), zero_mul])
    have s2 : ∑ m ∈ T, tw α ψ (n - 1) (m + -1) * ee (-(((m + -1 : ℤ) : ℝ) * u)) = φ j (n - 1) :=
      sum_shift_eq N (fun m => tw α ψ (n - 1) m * ee (-((m : ℝ) * u))) (-1) (by simp)
        (fun m hm => by rw [htw0 _ m (Or.inr hm), zero_mul])
    have hχt : ∀ m, tw α χf n m = tw α (magneticLaplacian α 1 ψ) n m - e * tw α ψ n m := by
      intro m
      unfold tw
      have : χf (m, n - m) = (magneticLaplacian α 1 ψ) (m, n - m) - e * ψ (m, n - m) := rfl
      rw [this]; ring
    have hterm : ∀ m ∈ T, tw α χf n m * ee (-(m * u))
        = ee (α * n + (α / 2 + u)) * (tw α ψ (n + 1) (m + 1) * ee (-(((m + 1 : ℤ) : ℝ) * u)))
          + tw α ψ (n + 1) m * ee (-(m * u))
          + ee (-(α * ((n - 1 : ℤ) : ℝ) + (α / 2 + u)))
            * (tw α ψ (n - 1) (m + -1) * ee (-(((m + -1 : ℤ) : ℝ) * u)))
          + tw α ψ (n - 1) m * ee (-(m * u)) - e * (tw α ψ n m * ee (-(m * u))) := by
      intro m _
      have d1 : ee (α * n + (α / 2 + u)) * ee (-(((m + 1 : ℤ) : ℝ) * u))
          = ee (α * n + α / 2) * ee (-(m * u)) := by
        rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
      have d2 : ee (-(α * ((n - 1 : ℤ) : ℝ) + (α / 2 + u))) * ee (-(((m + -1 : ℤ) : ℝ) * u))
          = ee (-(α * (n - 1) + α / 2)) * ee (-(m * u)) := by
        rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
      rw [hχt, tw_lap, ← sub_eq_add_neg m 1]
      rw [← sub_eq_add_neg m 1] at d2
      linear_combination (- tw α ψ (n + 1) (m + 1)) * d1 - (tw α ψ (n - 1) (m - 1)) * d2
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, s1, s2]
    change _ = ee (α * n + (α / 2 + u)) * φ j (n + 1) + φ j (n + 1)
      + ee (-(α * ((n - 1 : ℤ) : ℝ) + (α / 2 + u))) * φ j (n - 1) + φ j (n - 1) - e * φ j n
    unfold J cc
    rw [star_add, star_one, ee_star]
    ring
  have hge : ∀ j : ℕ, ε ^ 2 * ∑ n ∈ T, ‖φ j n‖ ^ 2
      ≤ ∑ n ∈ T, ‖∑ m ∈ T, tw α χf n m * ee (-(m * ((j : ℝ) / K)))‖ ^ 2 := by
    intro j
    have hc : ∑ n ∈ T, ‖∑ m ∈ T, tw α χf n m * ee (-(m * ((j : ℝ) / K)))‖ ^ 2
        = ∑ n ∈ T, ‖J (cc α (α / 2 + (j : ℝ) / K)) (φ j) n - e * φ j n‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ => by rw [hinter j n]
    rw [hc]
    have h0 : 0 ≤ ∑ n ∈ T, ‖φ j n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1, mul_zero]; exact Finset.sum_nonneg fun _ _ => by positivity
    · exact (hcon _ (φ j) (hφ0 j) h1).le
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range K) => hge j
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := Finset.range K)] at hsum
  rw [Finset.sum_congr rfl fun n _ => planch N K (by omega) (tw α ψ n),
    Finset.sum_congr rfl fun n _ => planch N K (by omega) (tw α χf n),
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hinj : Function.Injective (fun z : ℤ × ℤ => ((z.2, z.1 - z.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    ext <;> omega
  have hre : ∀ f : H, ∑ n ∈ T, ∑ m ∈ T, ‖tw α f n m‖ ^ 2
      = ∑ p ∈ (T ×ˢ T).image (fun z : ℤ × ℤ => ((z.2, z.1 - z.2) : ℤ × ℤ)), ‖f p‖ ^ 2 := by
    intro f
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab), Finset.sum_product]
    simp only [tw_norm]
  have h1 : ∑ n ∈ T, ∑ m ∈ T, ‖tw α χf n m‖ ^ 2 ≤ ‖χf‖ ^ 2 := by
    rw [hre]; exact sum_le_sq _ _
  have h2 : ∑ n ∈ T, ∑ m ∈ T, ‖tw α ψ n m‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [hre]
    refine (hasSum_sum_of_ne_finset_zero ?_).unique (hs2 ψ)
    intro p hp
    have hz : ψ p = 0 := by
      by_contra hne
      apply hp
      rw [Finset.mem_image]
      have hp' : p = (p.1, p.1 + p.2 - p.1) := by ext <;> simp
      refine ⟨(p.1 + p.2, p.1), ?_, by ext <;> simp⟩
      have h3 : ¬ ((N : ℤ) ≤ |p.1 + p.2| ∨ (N : ℤ) ≤ |p.1|) := fun h4 =>
        hne (by rw [hp']; exact hN _ _ h4)
      rw [not_or, not_le, not_le, abs_lt, abs_lt] at h3
      rw [Finset.mem_product, hT, Finset.mem_Icc, Finset.mem_Icc]
      simp only
      omega
    rw [hz]; simp
  rw [h2] at hsum
  have h3 : ε ^ 2 * ‖ψ‖ ^ 2 ≤ ‖χf‖ ^ 2 := by
    refine le_trans ?_ h1
    refine le_of_mul_le_mul_left ?_ hK0
    linarith
  have h4 : ‖χf‖ ^ 2 < (ε * ‖ψ‖) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
  rw [mul_pow] at h4
  linarith

lemma appr_of_spec (α e : ℝ) (he : (e : ℂ) ∈ spectrum ℂ (magneticLaplacian α 1)) : Appr α e := by
  classical
  intro ε hε
  obtain ⟨ψ0, hψ0⟩ := approx_spec _ (lap_sa α 1) e he ε hε
  have hsum : HasSum (fun p => (lp.single 2 p (ψ0 p) : H)) ψ0 :=
    lp.hasSum_single (by norm_num) ψ0
  have hopen : IsOpen {ψ : H | ‖magneticLaplacian α 1 ψ - (e : ℂ) • ψ‖ < ε * ‖ψ‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hev := hsum.eventually (hopen.mem_nhds hψ0)
  obtain ⟨s, hs⟩ := hev.exists
  set ψ : H := ∑ p ∈ s, lp.single 2 p (ψ0 p) with hψ
  have hψs : ∀ p, p ∉ s → ψ p = 0 := by
    intro p hp
    rw [hψ, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [lp.single_apply, Pi.single_apply, if_neg]
    rintro rfl
    exact hp hi
  let N : ℕ := ∑ p ∈ s, (p.1.natAbs + p.2.natAbs) + 1
  have hNs : ∀ p ∈ s, p.1.natAbs + p.2.natAbs < N := fun p hp =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs)
      (fun _ _ => Nat.zero_le _) hp)
  obtain ⟨x, φ, h1, h2, h3⟩ := fiber α e ε ψ N (by
    intro n m hnm
    apply hψs
    intro hp
    have := hNs _ hp
    simp only at this
    rw [le_abs, le_abs] at hnm
    omega) hs
  exact ⟨x, N, φ, h1, h2, h3⟩
end twod

end OMA.Aux291168

theorem OMA.solution : type_of% @OMA.S_mo_291168.main := by
  intro α lam hα hlam
  refine ⟨OMA.Aux291168.lap_sa α lam, fun μ ψ h => OMA.Aux291168.no_eig α lam μ ψ h, ?_⟩
  rintro rfl
  apply OMA.Aux291168.zero1 α hα
  rintro e ⟨z, hz, rfl⟩
  apply OMA.Aux291168.appr_of_spec
  have := (OMA.Aux291168.lap_sa α 1).mem_spectrum_eq_re hz
  rwa [← this]
