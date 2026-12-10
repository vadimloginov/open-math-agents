import OMAStatements.S_mo_400980
import Mathlib

-- Problem: mo-400980
-- Upstream: https://mathoverflow.net/questions/400980
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_400980
open OMA.S_mo_400980

theorem part1 {K : Type} [Field K] (d : ℕ)
    (h : ∀ (g : Fin 2 → Fin 2 → K) (i j : Fin (2 * d)),
        kronMat g (idMat d) i j =
          kronMat (idMat d) g ⟨i.1, Nat.mul_comm 2 d ▸ i.2⟩
            ⟨j.1, Nat.mul_comm 2 d ▸ j.2⟩) : d ≤ 1 := by
  by_contra hd
  push Not at hd
  have h1 := h (fun a b => if a = 0 ∧ b = 1 then 1 else 0) ⟨0, by omega⟩ ⟨d, by omega⟩
  simp only [kronMat, idMat] at h1
  have e1 : d / d = 1 := Nat.div_self (by omega)
  have e2 : d % d = 0 := Nat.mod_self d
  have e3 : (0:ℕ) / d = 0 := Nat.zero_div d
  have e4 : (0:ℕ) % d = 0 := Nat.zero_mod d
  have e5 : d / 2 ≠ 0 := by omega
  simp [e1, e2, e3, e4, Fin.ext_iff] at h1
  split_ifs at h1 <;> first | omega | simp at h1

theorem part4 {K : Type} [Field K] :
    IsThreeCocycle (omegaC2 K) ∧
      ((2 : K) ≠ 0 → ¬ IsThreeCoboundary (omegaC2 K)) := by
  constructor
  · intro a b c d
    have hx : ∀ x : Multiplicative (ZMod 2),
        x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 := by
      intro x
      induction x using Multiplicative.rec with
      | ofAdd a =>
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hn : negOneUnit K * negOneUnit K = 1 := by
      apply Units.ext; simp [negOneUnit]
    have hn' : ∀ x : Kˣ, negOneUnit K * (negOneUnit K * x) = x := by
      intro x; rw [← mul_assoc, hn, one_mul]
    have z01 : ((0 : ZMod 2) = 1) ↔ False := by decide
    have z10 : ((1 : ZMod 2) = 0) ↔ False := by decide
    have z11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hx a with rfl | rfl <;> rcases hx b with rfl | rfl <;> rcases hx c with rfl | rfl <;>
      rcases hx d with rfl | rfl <;>
      simp [omegaC2, ← ofAdd_add, z01, z11, hn]
  · intro h2 ⟨β, hβ⟩
    set o : Multiplicative (ZMod 2) := Multiplicative.ofAdd 0
    set l : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have h001 := hβ o o l
    have h100 := hβ l o o
    have h111 := hβ l l l
    have hoo : o * o = o := by decide
    have hol : o * l = l := by decide
    have hlo : l * o = l := by decide
    have hll : l * l = o := by decide
    rw [hoo, hol] at h001
    rw [hlo, hoo] at h100
    rw [hll] at h111
    have w1 : omegaC2 K o o l = 1 := by simp [omegaC2, o, l]
    have w2 : omegaC2 K l o o = 1 := by simp [omegaC2, o, l]
    have w3 : omegaC2 K l l l = negOneUnit K := by simp [omegaC2, l]
    rw [w1] at h001
    rw [w2] at h100
    rw [w3] at h111
    rw [eq_comm, mul_inv_eq_one] at h001 h100
    have a1 : β o o = β o l := mul_right_cancel h001
    have a2 : β l o = β o o := mul_right_cancel h100
    rw [← a1, a2, mul_inv_cancel] at h111
    have := congrArg Units.val h111
    simp [negOneUnit] at this
    apply h2
    linear_combination -this

theorem part3 {G K : Type} [Group G] [Field K] (ω : G → G → G → Kˣ) :
    (IsThreeCoboundary ω → IsThreeCocycle ω) ∧
      (GaugeStrict ω ↔ IsThreeCoboundary ω) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, hβ⟩ a b c d
    apply Units.ext
    simp only [hβ, mul_assoc, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · constructor
    · rintro ⟨β, hβ⟩
      refine ⟨β, fun a b c => ?_⟩
      rw [eq_mul_inv_iff_mul_eq, ← hβ a b c, mul_assoc]
    · rintro ⟨β, hβ⟩
      refine ⟨β, fun a b c => ?_⟩
      rw [hβ a b c, mul_assoc, inv_mul_cancel_right]

end OMA.Aux_mo_400980

theorem OMA.solution : type_of% @OMA.S_mo_400980.main := by
  refine ⟨fun d h => OMA.Aux_mo_400980.part1 d h, ?_, fun ω => OMA.Aux_mo_400980.part3 ω,
    OMA.Aux_mo_400980.part4⟩
  intro K S _ _ u F hF hu y
  by_contra hy
  exact hu y (by rw [hF]; simp [hy])
