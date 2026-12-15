import OMAStatements.S_mo_280794
import Mathlib

-- Problem: mo-280794
-- Upstream: https://mathoverflow.net/questions/280794
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_280794
open OMA.S_mo_280794

theorem part0 :
(∀ {K : Type*} [Field K] (y1 y1' y1'' y2 y2' y2'' : K),
      wronskian y1 y1' y2 y2' ≠ 0 →
      (y1'' + wronskianP y1 y1' y1'' y2 y2' y2'' * y1' +
          wronskianQ y1 y1' y1'' y2 y2' y2'' * y1 = 0) ∧
      (y2'' + wronskianP y1 y1' y1'' y2 y2' y2'' * y2' +
          wronskianQ y1 y1' y1'' y2 y2' y2'' * y2 = 0) ∧
      (∀ p q : K, y1'' + p * y1' + q * y1 = 0 → y2'' + p * y2' + q * y2 = 0 →
        p = wronskianP y1 y1' y1'' y2 y2' y2'' ∧ q = wronskianQ y1 y1' y1'' y2 y2' y2'') ∧
      (∀ A B C D : K, A * D - B * C ≠ 0 →
        wronskian (A * y1 + B * y2) (A * y1' + B * y2')
          (C * y1 + D * y2) (C * y1' + D * y2') =
          (A * D - B * C) * wronskian y1 y1' y2 y2' ∧
        wronskianP (A * y1 + B * y2) (A * y1' + B * y2') (A * y1'' + B * y2'')
          (C * y1 + D * y2) (C * y1' + D * y2') (C * y1'' + D * y2'') =
          wronskianP y1 y1' y1'' y2 y2' y2'' ∧
        wronskianQ (A * y1 + B * y2) (A * y1' + B * y2') (A * y1'' + B * y2'')
          (C * y1 + D * y2) (C * y1' + D * y2') (C * y1'' + D * y2'') =
          wronskianQ y1 y1' y1'' y2 y2' y2'')) := by
  intro K _ x y z u v w h
  unfold wronskianP wronskianQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    unfold wronskian
    ring
  · field_simp
    unfold wronskian
    ring
  · intro p q e f
    constructor
    · apply (eq_div_iff h).2
      unfold wronskian
      linear_combination x * f - u * e
    · apply (eq_div_iff h).2
      unfold wronskian
      linear_combination v * e - y * f
  · intro A B C D hd
    have det (a b c d : K) :
        wronskian (A*a+B*c) (A*b+B*d) (C*a+D*c) (C*b+D*d) =
        (A*D-B*C) * wronskian a b c d := by
      unfold wronskian
      ring
    refine ⟨det x y u v, ?_, ?_⟩
    · rw [det x y u v, show (A*x+B*u)*(C*z+D*w)-(A*z+B*w)*(C*x+D*u) =
          (A*D-B*C)*(x*w-z*u) from det x z u w, ← mul_neg, mul_div_mul_left _ _ hd]
    · rw [det x y u v, show (A*y+B*v)*(C*z+D*w)-(A*z+B*w)*(C*y+D*v) =
          (A*D-B*C)*(y*w-z*v) from det y z v w, mul_div_mul_left _ _ hd]

theorem part1 :
(∀ {K : Type*} [Field K] [CharZero K]
      (α0 β0 α1 β1 αi βi A0 A1 B0 B1 C : K),
      (∀ ρ : K, indicialPoly A0 B0 ρ = (ρ - α0) * (ρ - β0)) →
      (∀ ρ : K, indicialPoly A1 B1 ρ = (ρ - α1) * (ρ - β1)) →
      (∀ ρ : K, indicialPoly (2 - A0 - A1) (B0 + B1 + C) ρ = (ρ - αi) * (ρ - βi)) →
      α0 + β0 + α1 + β1 + αi + βi = 1 ∧
      A0 = 1 - α0 - β0 ∧ A1 = 1 - α1 - β1 ∧
      B0 = α0 * β0 ∧ B1 = α1 * β1 ∧
      C = αi * βi - α0 * β0 - α1 * β1) := by
  intro K _ _ a b c d e f A B X Y Z h k l
  unfold indicialPoly at h k l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h 1 - h 0 + k 1 - k 0 + l 1 - l 0
  · linear_combination h 1 - h 0
  · linear_combination k 1 - k 0
  · linear_combination h 0
  · linear_combination k 0
  · linear_combination l 0 - h 0 - k 0

theorem part2 :
(∀ {K : Type*} [Field K] (α0 β0 α1 β1 αi βi z u u' u'' : K),
      α0 + β0 + α1 + β1 + αi + βi = 1 →
      z ≠ 0 → z ≠ 1 →
      let a := α0 + α1 + αi
      let b := α0 + α1 + βi
      let c := 1 + α0 - β0
      let ℓ := gaugeLogDeriv α0 α1 z
      let ℓ' := gaugeLogDeriv' α0 α1 z
      z * (1 - z) *
        ((u'' + 2 * ℓ * u' + (ℓ' + ℓ ^ 2) * u) +
          riemannP α0 β0 α1 β1 z * (u' + ℓ * u) +
          riemannQ α0 β0 α1 β1 αi βi z * u) =
        z * (1 - z) * u'' + (c - (a + b + 1) * z) * u' - a * b * u) := by
  intro K _ a b c d e f z u v w h hz ho
  have hd : d = 1 - a - b - c - e - f := by linear_combination h
  subst d
  dsimp only [gaugeLogDeriv, gaugeLogDeriv', riemannP, riemannQ]
  have hn := sub_ne_zero.mpr ho
  field_simp
  ring

theorem part3 :
(∀ {K : Type*} [Field K] [CharZero K] (a b c : K),
      (∀ n : ℕ, c + (n : K) ≠ 0) →
      (∀ n : ℕ, gaussOpCoeff a b c (hypCoeff a b c) n = 0) ∧
      (∀ n : ℕ, hypCoeff a b c n * pochhammer c n * ((Nat.factorial n : ℕ) : K) =
        pochhammer a n * pochhammer b n) ∧
      (∀ v : ℕ → K, (∀ n : ℕ, gaussOpCoeff a b c v n = 0) →
        ∀ n : ℕ, v n = v 0 * hypCoeff a b c n) ∧
      (∀ α0 β0 α1 _β1 αi βi : K,
        a = α0 + α1 + αi → b = α0 + α1 + βi → c = 1 + α0 - β0 →
        β0 + α1 + αi = a + 1 - c ∧
        β0 + α1 + βi = b + 1 - c ∧
        1 + β0 - α0 = 2 - c)) := by
  intro K _ _ a b c hc
  have hn (n : ℕ) : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    rw [gaussOpCoeff, hypCoeff]
    have h := hc n
    have k := hn n
    field_simp
    ring
  · intro n
    induction n with
    | zero => simp [hypCoeff, pochhammer]
    | succ n ih =>
      rw [hypCoeff, pochhammer, pochhammer, pochhammer, Nat.factorial_succ, Nat.cast_mul]
      have h := hc n
      have k := hn n
      field_simp
      linear_combination (a + (n : K)) * (b + (n : K)) * ih
  · intro v hv n
    induction n with
    | zero => simp [hypCoeff]
    | succ n ih =>
      rw [hypCoeff, ← mul_div_assoc, ← mul_assoc, ← ih]
      apply (eq_div_iff (mul_ne_zero (hc n) (hn n))).2
      unfold gaussOpCoeff at hv
      linear_combination hv n
  · rintro x y z t r s rfl rfl rfl
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem part4 :
(∀ {K : Type*} [Field K] (α0 β0 α1 β1 αi βi z : K),
      z ≠ 0 → z ≠ 1 →
      -riemannP α0 β0 α1 β1 (1 - z) = riemannP α1 β1 α0 β0 z ∧
      riemannQ α0 β0 α1 β1 αi βi (1 - z) = riemannQ α1 β1 α0 β0 αi βi z) := by
  intro K _ a b c d e f z hz ho
  unfold riemannP riemannQ
  rw [show 1-z-1 = -z by ring, show 1-z = -(z-1) by ring]
  simp only [div_neg, neg_sq, neg_mul_neg, neg_add, neg_neg]
  constructor <;> ring

end OMA.Aux_mo_280794

open OMA.Aux_mo_280794 in
theorem OMA.solution : type_of% @OMA.S_mo_280794.main := by
  exact ⟨@part0, @part1, @part2, @part3, @part4⟩
