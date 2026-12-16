import OMAStatements.S_mo_364548
import Mathlib

-- Problem: mo-364548
-- Upstream: https://mathoverflow.net/questions/364548
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.aux_sign {n d : ℕ} (c : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (g : Matrix (Fin d) (Fin d) ℂ)
    (hc : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (hg : ∀ j, g * c j = -(c j * g)) (j : Fin n) (l : List (Fin n)) (hl : j ∉ l) :
    ∃ e : ℂ, c j * (l.map c).prod = e • ((l.map c).prod * c j) ∧
      g * (l.map c).prod = e • ((l.map c).prod * g) := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons i l ih =>
    rw [List.mem_cons, not_or] at hl
    obtain ⟨e, h1, h2⟩ := ih hl.2
    refine ⟨-e, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, ← mul_assoc, hc j i hl.1, neg_mul, mul_assoc, h1,
        mul_smul_comm, neg_smul, mul_assoc]
    · rw [List.map_cons, List.prod_cons, ← mul_assoc, hg i, neg_mul, mul_assoc, h2,
        mul_smul_comm, neg_smul, mul_assoc]

theorem OMA.aux_trace {d : ℕ} (c g b B : Matrix (Fin d) (Fin d) ℂ) (e : ℂ)
    (hgg : g * g = 1) (hcc : c * c = -1) (hg : g * c = -(c * g))
    (hb : c * b = (g * b * g) * c)
    (h1 : c * B = e • (B * c)) (h2 : g * B = e • (B * g)) :
    Matrix.trace (g * (B * b)) = 0 := by
  have hg' : c * g = -(g * c) := by rw [hg, neg_neg]
  have hb' : b * c = c * (g * b * g) := by
    have h : g * (c * b) * g = g * ((g * b * g) * c) * g := by rw [hb]
    have l : g * (c * b) * g = -(c * (g * b * g)) := by
      rw [← mul_assoc, hg]; simp only [neg_mul, mul_assoc]
    have r : g * ((g * b * g) * c) * g = -(b * c) := by
      calc g * ((g * b * g) * c) * g = (g * g) * b * (g * c) * g := by simp only [mul_assoc]
        _ = -(b * c) := by
          rw [hgg, hg]; simp only [neg_mul, mul_neg, mul_assoc, one_mul, hgg, mul_one]
    rw [l, r] at h
    exact (neg_injective h).symm
  have e1 : b = -(c * (g * b * g) * c) := by
    rw [← hb', mul_assoc, hcc]; simp
  have t1 : Matrix.trace (g * (B * b)) = -(e * Matrix.trace (B * g * b)) := by
    calc Matrix.trace (g * (B * b))
        = -Matrix.trace ((g * B * c * (g * b * g)) * c) := by
          conv_lhs => rw [e1]
          rw [← Matrix.trace_neg]; congr 1; simp only [mul_neg, mul_assoc]
      _ = -Matrix.trace ((c * g) * B * c * (g * b * g)) := by
          rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
      _ = Matrix.trace (g * (c * B) * c * (g * b * g)) := by
          rw [hg', ← Matrix.trace_neg]; congr 1; simp only [neg_mul, neg_neg, mul_assoc]
      _ = e * Matrix.trace (g * B * (c * c) * (g * b * g)) := by
          rw [h1]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Matrix.trace_smul, smul_eq_mul]
      _ = -(e * Matrix.trace ((g * B * g * b) * g)) := by
          rw [hcc, ← mul_neg, ← Matrix.trace_neg]; congr 2
          simp only [neg_mul, mul_neg, mul_one, mul_assoc]
      _ = -(e * Matrix.trace (B * g * b)) := by
          have h : g * (g * B * g * b) = B * g * b := by
            calc g * (g * B * g * b) = (g * g) * (B * g * b) := by simp only [mul_assoc]
              _ = _ := by rw [hgg, one_mul]
          rw [Matrix.trace_mul_comm, h]
  have t2 : Matrix.trace (g * (B * b)) = e * Matrix.trace (B * g * b) := by
    rw [← mul_assoc, h2, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * t1 + (1 / 2 : ℂ) * t2

theorem OMA.solution : type_of% @OMA.S_mo_364548.main := by
  intro m d c g b hgg hcc hc hg hb a
  have hz : ∀ s : Finset (Fin (2 * m)), s ≠ Finset.univ →
      Matrix.trace (g * (OMA.S_mo_364548.blade c s * b)) = 0 := by
    intro s hs
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra h
      exact hs (Finset.eq_univ_iff_forall.2 fun x => by
        by_contra hx
        exact h ⟨x, hx⟩)
    obtain ⟨e, h1, h2⟩ := OMA.aux_sign c g hc hg j s.sort (by simpa using hj)
    exact OMA.aux_trace (c j) g b _ e hgg (hcc j) (hg j) (hb j) h1 h2
  have hk : (-2 * Complex.I) ^ m * ((2 : ℂ)⁻¹ ^ m * Complex.I ^ m) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have : -2 * Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = 1 := by
      linear_combination (-1 : ℂ) * Complex.I_mul_I
    rw [this, one_pow]
  unfold OMA.S_mo_364548.relativeSupertrace OMA.S_mo_364548.supertrace
    OMA.S_mo_364548.chirality OMA.S_mo_364548.cliffordAction OMA.S_mo_364548.berezin
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    Finset.sum_eq_single Finset.univ]
  · simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    linear_combination (-(a Finset.univ *
      Matrix.trace (g * (OMA.S_mo_364548.blade c Finset.univ * b)))) * hk
  · intro s _ hs
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, hz s hs, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
