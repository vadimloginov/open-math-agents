import OMAStatements.S_mo_292843
import Mathlib

-- Problem: mo-292843
-- Upstream: https://mathoverflow.net/questions/292843
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux292843

open Matrix OMA.S_mo_292843

variable {n : ℕ}

lemma dm (M : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma ex (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    (M + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = M *ᵥ x + c • x := by
  rw [add_mulVec, smul_mulVec, one_mulVec]

lemma sq_nn (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma unit (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v)) (c : ℝ) (hc : 0 < c) :
    IsUnit (M + c • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h
  have h1 : v ⬝ᵥ ((M + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) = 0 := by
    rw [hv0, dotProduct_zero]
  rw [ex, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (sq_nn v) (fun h => hv (dotProduct_self_eq_zero.mp h.symm))
  nlinarith [hM v]

lemma sub_sq' (u w : Fin n → ℝ) :
    (u - w) ⬝ᵥ (u - w) = u ⬝ᵥ u - 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w u]; ring

lemma p1 (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (hs : Kᵀ = K) (lam : ℝ)
    (Y a : Fin n → ℝ) (ha : K *ᵥ a + (lam * n) • a = Y) (d : Fin n → ℝ) :
    kernelObj K Y lam (a + d) = kernelObj K Y lam a
      + (1 / (n : ℝ)) * ((K *ᵥ d) ⬝ᵥ (K *ᵥ d)) + lam * (d ⬝ᵥ (K *ᵥ d)) := by
  unfold kernelObj
  have e1 : Y - K *ᵥ a = (lam * n) • a := by rw [← ha]; abel
  have e2 : Y - K *ᵥ (a + d) = (lam * n) • a - K *ᵥ d := by rw [← ha, mulVec_add]; abel
  have e3 : d ⬝ᵥ (K *ᵥ a) = a ⬝ᵥ (K *ᵥ d) := by rw [dm, hs, dotProduct_comm]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [e1, e2, sub_sq', mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, e3]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma p2 (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (hs : Kᵀ = K) (lam : ℝ)
    (Y a : Fin n → ℝ) (ha : K *ᵥ (K *ᵥ a) + (lam * n) • a = K *ᵥ Y) (d : Fin n → ℝ) :
    ridgeObj K Y lam (a + d) = ridgeObj K Y lam a
      + (1 / (n : ℝ)) * ((K *ᵥ d) ⬝ᵥ (K *ᵥ d)) + lam * (d ⬝ᵥ d) := by
  unfold ridgeObj
  have e2 : Y - K *ᵥ (a + d) = (Y - K *ᵥ a) - K *ᵥ d := by rw [mulVec_add]; abel
  have e3 : (Y - K *ᵥ a) ⬝ᵥ (K *ᵥ d) = (lam * n) * (a ⬝ᵥ d) := by
    rw [dm, hs, mulVec_sub, ← ha]; simp [smul_dotProduct]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [e2, sub_sq', e3, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm d a]
  field_simp
  ring

end OMA.Aux292843

open Matrix OMA.S_mo_292843 OMA.Aux292843 in
theorem OMA.solution : type_of% @OMA.S_mo_292843.main := by
  intro n hn K hK Y lam hl
  have hs : Kᵀ = K := by
    have := hK.isHermitian
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  have hq : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (K *ᵥ v) := fun v => by
    simpa using hK.dotProduct_mulVec_nonneg v
  have hc : 0 < lam * n := by positivity
  have hq2 : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ ((K * K) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, dm, hs]; exact sq_nn _
  have hA := unit K hq _ hc
  have hB := unit (K * K) hq2 _ hc
  rw [hs]
  have hxe : K *ᵥ ((K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y)
      + (lam * n) • ((K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y) = Y := by
    rw [← ex, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hye : K *ᵥ (K *ᵥ ((K * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (K *ᵥ Y)))
      + (lam * n) • ((K * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (K *ᵥ Y))
      = K *ᵥ Y := by
    rw [mulVec_mulVec _ K K, ← ex, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
  have Ainj : ∀ u w : Fin n → ℝ, K *ᵥ u + (lam * n) • u = K *ᵥ w + (lam * n) • w → u = w := by
    intro u w h
    rw [← ex, ← ex] at h
    have := congrArg ((K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hA] using this
  have Binj : ∀ u : Fin n → ℝ, K *ᵥ (K *ᵥ u) + (lam * n) • u = K *ᵥ Y →
      u = (K * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (K *ᵥ Y) := by
    intro u h
    rw [mulVec_mulVec _ K K, ← ex] at h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  generalize (K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y = x at *
  generalize (K * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (K *ᵥ Y) = y at *
  have h3 : K *ᵥ Y = K *ᵥ (K *ᵥ x) + (lam * n) • (K *ᵥ x) := by
    conv_lhs => rw [← hxe, mulVec_add, mulVec_smul]
  have hn' : (0 : ℝ) < 1 / n := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    have := p1 hn K hs lam Y x hxe (b - x)
    rw [add_sub_cancel] at this
    rw [this]
    have h1 := mul_nonneg hn'.le (sq_nn (K *ᵥ (b - x)))
    have h2 := mul_nonneg hl.le (hq (b - x))
    linarith
  · intro a
    constructor
    · intro h
      have h1 := h y
      have h2 := p2 hn K hs lam Y y hye (a - y)
      rw [add_sub_cancel] at h2
      have h4 := mul_nonneg hn'.le (sq_nn (K *ᵥ (a - y)))
      have h5 : lam * ((a - y) ⬝ᵥ (a - y)) ≤ 0 := by linarith
      have h6 : (a - y) ⬝ᵥ (a - y) = 0 :=
        le_antisymm (by nlinarith) (sq_nn _)
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h6)
    · intro h b
      rw [h]
      have h2 := p2 hn K hs lam Y y hye (b - y)
      rw [add_sub_cancel] at h2
      rw [h2]
      have h4 := mul_nonneg hn'.le (sq_nn (K *ᵥ (b - y)))
      have h5 := mul_nonneg hl.le (sq_nn (b - y))
      linarith
  · constructor
    · intro h
      subst h
      have h4 : (lam * n) • x = (lam * n) • (K *ᵥ x) := add_left_cancel (hye.trans h3)
      have h5 : x = K *ᵥ x := smul_right_injective _ hc.ne' h4
      rw [h3, ← h5]
      exact hxe
    · intro h
      have h5 : K *ᵥ x = x := Ainj _ _ (h3.symm.trans (h.trans hxe.symm))
      apply Binj
      rw [h, h5]
      exact hxe
  · intro v μ hv
    have h1 : v ⬝ᵥ Y = (μ + lam * n) * (v ⬝ᵥ x) := by
      have := congrArg (v ⬝ᵥ ·) hxe
      simp only [dotProduct_add, dm K v, hs, hv, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at this
      linarith
    have h2 : μ * (v ⬝ᵥ Y) = (μ ^ 2 + lam * n) * (v ⬝ᵥ y) := by
      have := congrArg (v ⬝ᵥ ·) hye
      simp only [dotProduct_add, dm K v, hs, hv, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at this
      linarith
    constructor
    · by_cases hv0 : v = 0
      · simp [hv0]
      · have hvv : 0 < v ⬝ᵥ v :=
          lt_of_le_of_ne (sq_nn v) (fun h => hv0 (dotProduct_self_eq_zero.mp h.symm))
        have hμ := hq v
        rw [hv, dotProduct_smul, smul_eq_mul] at hμ
        have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg_left hμ hvv
        have hne : μ + lam * n ≠ 0 := by linarith
        rw [h1, mul_div_cancel_left₀ _ hne]
    · have hne : μ ^ 2 + lam * n ≠ 0 := by nlinarith [sq_nonneg μ]
      rw [h2, mul_div_cancel_left₀ _ hne]
