import OMAStatements.S_mo_308001
import Mathlib

-- Problem: mo-308001
-- Upstream: https://mathoverflow.net/questions/308001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux308001

open Matrix

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trR (T : ι → Matrix (Fin N) (Fin N) ℂ)
    (htr : ∀ a, Matrix.trace (T a) = 0)
    (horth : ∀ a b, Matrix.trace (T a * T b) = if a = b then (1 / 2 : ℂ) else 0)
    (x : ℂ) (u : ι → ℂ) (e : ι) :
    Matrix.trace ((x • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ c, u c • T c) * T e) = u e / 2 := by
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, one_mul, Matrix.trace_smul, htr,
    Finset.sum_mul, Matrix.trace_sum]
  simp only [smul_mul_assoc, Matrix.trace_smul, horth, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma trKey (T : ι → Matrix (Fin N) (Fin N) ℂ)
    (htr : ∀ a, Matrix.trace (T a) = 0)
    (horth : ∀ a b, Matrix.trace (T a * T b) = if a = b then (1 / 2 : ℂ) else 0)
    (x y : ℂ) (u v : ι → ℂ) :
    Matrix.trace ((x • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ c, u c • T c) *
      (y • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ c, v c • T c)) =
      x * y * N + (1 / 2) * ∑ c, u c * v c := by
  rw [mul_add, Matrix.trace_add, Finset.mul_sum, Matrix.trace_sum]
  have h1 : ∀ c, Matrix.trace ((x • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ c, u c • T c) *
      (v c • T c)) = v c * (u c / 2) := by
    intro c
    rw [Matrix.mul_smul, Matrix.trace_smul, trR T htr horth, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  rw [Matrix.mul_smul, Matrix.trace_smul, mul_one, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Matrix.trace_sum]
  simp only [Matrix.trace_smul, htr, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
    Fintype.card_fin, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun c _ => by ring)

lemma trComm (A B C E : Matrix (Fin N) (Fin N) ℂ) :
    -Matrix.trace ((A * B - B * A) * (C * E - E * C)) =
      Matrix.trace ((A * C + C * A) * (B * E + E * B))
        - Matrix.trace ((B * C + C * B) * (A * E + E * A)) := by
  have rot : ∀ X Y Z W : Matrix (Fin N) (Fin N) ℂ,
      Matrix.trace (X * (Y * (Z * W))) = Matrix.trace (Y * (Z * (W * X))) := by
    intro X Y Z W
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.mul_assoc]
  linear_combination rot B A C E - rot C A B E + rot B C A E - rot A B C E + rot C B A E
    - rot A C B E

end OMA.Aux308001

theorem OMA.solution : type_of% @OMA.S_mo_308001.main := by
  intro N hN T d f _ htr horth hanti hcomm
  have hN0 : (N : ℂ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  have h1 : ∀ a b c, d a b c = 2 * Matrix.trace ((T a * T b + T b * T a) * T c) := by
    intro a b c
    rw [hanti a b, OMA.Aux308001.trR T htr horth]
    ring
  have h2 : ∀ a b c, d a b c = d c a b := by
    intro a b c
    rw [h1 a b c, h1 c a b]
    simp only [add_mul, Matrix.trace_add]
    linear_combination 2 * Matrix.trace_mul_cycle (T a) (T b) (T c)
      - 2 * Matrix.trace_mul_cycle (T a) (T c) (T b)
  have hAA : ∀ a b g h, Matrix.trace ((T a * T b + T b * T a) * (T g * T h + T h * T g)) =
      (if a = b then (1 / (N : ℂ)) else 0) * (if g = h then (1 / (N : ℂ)) else 0) * N
        + (1 / 2) * ∑ c, d a b c * d g h c := by
    intro a b g h
    rw [hanti a b, hanti g h, OMA.Aux308001.trKey T htr horth]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro a b c
    refine ⟨h2 a b c, ?_⟩
    rw [h1 a b c, h1 b a c, add_comm]
  · intro b c g h
    rw [hAA]
    have : ∀ a, d a b c * d a g h = d b c a * d g h a := by
      intro a
      rw [h2 b c a, h2 g h a]
    rw [Finset.sum_congr rfl (fun a _ => this a)]
    split_ifs <;> field_simp <;> ring
  · intro a b c e
    have hCC : Matrix.trace ((T a * T b - T b * T a) * (T c * T e - T e * T c)) =
        -(1 / 2) * ∑ g, f a b g * f c e g := by
      have := OMA.Aux308001.trKey T htr horth 0 0 (fun g => Complex.I * f a b g)
        (fun g => Complex.I * f c e g)
      simp only [zero_smul, zero_add, mul_zero, zero_mul] at this
      rw [hcomm a b, hcomm c e, Finset.smul_sum, Finset.smul_sum]
      simp only [smul_smul]
      rw [this, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      linear_combination ((1 / 2) * f a b g * f c e g) * Complex.I_sq
    have hid := OMA.Aux308001.trComm (T a) (T b) (T c) (T e)
    rw [hCC, hAA, hAA] at hid
    rw [Finset.sum_sub_distrib]
    have e1 : (if a = c then (1 / (N : ℂ)) else 0) = (1 / (N : ℂ)) * (if a = c then 1 else 0) := by
      split_ifs <;> simp
    have e2 : (if b = e then (1 / (N : ℂ)) else 0) = (1 / (N : ℂ)) * (if b = e then 1 else 0) := by
      split_ifs <;> simp
    have e3 : (if b = c then (1 / (N : ℂ)) else 0) = (1 / (N : ℂ)) * (if b = c then 1 else 0) := by
      split_ifs <;> simp
    have e4 : (if a = e then (1 / (N : ℂ)) else 0) = (1 / (N : ℂ)) * (if a = e then 1 else 0) := by
      split_ifs <;> simp
    rw [e1, e2, e3, e4] at hid
    generalize (if a = c then (1:ℂ) else 0) = p at *
    generalize (if b = e then (1:ℂ) else 0) = q at *
    generalize (if b = c then (1:ℂ) else 0) = r at *
    generalize (if a = e then (1:ℂ) else 0) = s at *
    field_simp at hid ⊢
    linear_combination hid
