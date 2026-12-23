import OMAStatements.S_mo_121506
import Mathlib
-- ID: mo-121506
-- UTC: 2026-12-23T18:04:02Z
-- SHA: b1ac848d99d3219c59357a99e542f7526a0e1d31
-- Model: GPT-6
-- This establishes descent through x ↦ x^p. Identifying the descended
-- series with reductions of integral modular forms remains open here.
open OMA.S_mo_121506 MvPolynomial

theorem OMA.partial_1 {p : ℕ} (hp : p ≠ 0) {g : PowerSeries (ZMod 2)}
    (hg : g ∈ Bprime p) : ∃! f, PowerSeries.expand p hp f = g := by
  let S (d : ZMod p) (a : PowerSeries (ZMod 2)) :=
    ∀ n : ℕ, (n : ZMod p) ≠ d → PowerSeries.coeff n a = 0
  have mul {d e : ZMod p} {a b} (ha : S d a) (hb : S e b) : S (d+e) (a*b) := by
    intro n hn
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have h : k.1 + k.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    by_cases h₁ : (k.1 : ZMod p) = d
    · have h₂ : (k.2 : ZMod p) ≠ e := by
        intro he
        exact hn (by rw [← h, Nat.cast_add, h₁, he])
      rw [hb _ h₂, mul_zero]
    · rw [ha _ h₁, zero_mul]
  have base (i : L p) : S (deg p i) (thetaL p i) := by
    intro n hn
    unfold thetaL theta
    rw [PowerSeries.coeff_mk]
    let : IsEmpty {z : ℤ // (z : ZMod p) = ((Quotient.out i : (ZMod p)ˣ) : ZMod p) ∧
        z ^ 2 = (n : ℤ)} := ⟨by
      rintro ⟨z, hz, he⟩
      apply hn
      unfold deg
      rw [← hz, ← Int.cast_pow, he, Int.cast_natCast]⟩
    simp
  have powers (i : L p) (k : ℕ) : S (k • deg p i) (thetaL p i ^ k) := by
    induction k with
    | zero =>
      simp only [zero_smul, pow_zero]
      intro n hn
      rw [PowerSeries.coeff_one, if_neg (fun h => hn (by simp [h]))]
    | succ k ih => rw [succ_nsmul, pow_succ]; exact mul ih (base i)
  obtain ⟨Q, hQ, rfl⟩ := hg
  have hs : S 0 (aeval (thetaL p) Q) := by
    have hw := hQ.1
    clear hQ
    induction hw using IsWeightedHomogeneous.induction_on with
    | zero => intro n hn; simp
    | add f g _ _ hf hg =>
      intro n hn
      rw [map_add, map_add, hf n hn, hg n hn, add_zero]
    | monomial d r hd =>
      rw [← hd]
      clear hd
      induction d using Finsupp.induction with
      | zero =>
        rw [map_zero, ← C_apply, aeval_C, PowerSeries.algebraMap_eq]
        intro n hn
        rw [PowerSeries.coeff_C, if_neg (fun h => hn (by simp [h]))]
      | single_add i k d _ _ ih =>
        rw [add_comm, map_add, Finsupp.weight_single, monomial_add_single, map_mul,
          map_pow, aeval_X]
        exact mul ih (powers i k)
  generalize aeval (thetaL p) Q = a at *
  refine ⟨PowerSeries.mk (fun n => PowerSeries.coeff (p*n) a), ?_, ?_⟩
  · ext n
    by_cases h : p ∣ n
    · obtain ⟨k, rfl⟩ := h
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, hs n (mt (ZMod.natCast_eq_zero_iff n p).mp h)]
  · intro f hf
    ext n
    rw [PowerSeries.coeff_mk, ← hf, PowerSeries.coeff_expand_mul]
