import OMAStatements.S_mo_250110
import Mathlib

-- Problem: mo-250110
-- Upstream: https://mathoverflow.net/questions/250110
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_250110

namespace OMA.Aux_mo_250110

variable {k : Type} [CommRing k]

lemma chart {A : Type} [CommRing A] [Algebra k A]
    (q : MvPolynomial (Fin 6) k →ₐ[k] A)
    (t : A) (ht : q (X 0) * t = 1) (hr : q (pluckerRel k) = 0)
    (f : MvPolynomial (Fin 6) k) (hf : pluckerHom k f = 0) : q f = 0 := by
  let v : Fin 2 × Fin 4 → A := fun p =>
    (![![1, 0, -(q (X 3) * t), -(q (X 4) * t)],
       ![0, q (X 0), q (X 1), q (X 2)]] : Fin 2 → Fin 4 → A) p.1 p.2
  have he : (aeval v).comp (pluckerHom k) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [pluckerHom, v]
    · linear_combination q (X 3) * ht
    · linear_combination q (X 4) * ht
    · simp only [pluckerRel, map_add, map_sub, map_mul] at hr
      linear_combination q (X 5) * ht - t * hr
  rw [← he, AlgHom.comp_apply, hf, map_zero]

lemma cancel [IsDomain k] (f : MvPolynomial (Fin 6) k) (n : ℕ)
    (h : pluckerRel k ∣ X 0 ^ n * f) : pluckerRel k ∣ f := by
  have hn : ¬ (X 0 : MvPolynomial (Fin 6) k) ∣ pluckerRel k := by
    rintro ⟨g, hg⟩
    have e := congrArg (eval (![0, 0, 1, 1, 0, 0] : Fin 6 → k)) hg
    simp [pluckerRel] at e
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    obtain ⟨g, hg⟩ := h
    have hd : (X 0 : MvPolynomial (Fin 6) k) ∣ pluckerRel k * g :=
      ⟨_, hg.symm⟩
    obtain ⟨w, hw⟩ := (X_prime.dvd_or_dvd hd).resolve_left hn
    refine ⟨w, mul_left_cancel₀ (X_ne_zero 0) ?_⟩
    rw [hg, hw, mul_left_comm]

end OMA.Aux_mo_250110

theorem OMA.solution : type_of% @OMA.S_mo_250110.main := by
  intro k _ _
  let I : Ideal (MvPolynomial (Fin 6) k) := Ideal.span {pluckerRel k}
  apply le_antisymm
  · intro f hf
    change pluckerHom k f = 0 at hf
    let Q := MvPolynomial (Fin 6) k ⧸ I
    let π := Ideal.Quotient.mkₐ k I
    let x := π (X 0)
    let L := Localization.Away x
    let j : Q →ₐ[k] L := IsScalarTower.toAlgHom k Q L
    have hr : (j.comp π) (pluckerRel k) = 0 := by
      have hπ : π (pluckerRel k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [AlgHom.comp_apply, hπ, map_zero]
    have hz := OMA.Aux_mo_250110.chart (j.comp π)
      (IsLocalization.Away.invSelf x) (IsLocalization.Away.mul_invSelf x) hr f hf
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) L (π f)).mp hz
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
    rw [← hn] at hm
    have he : π (X 0 ^ n * f) = 0 := by rw [map_mul, map_pow]; exact hm
    apply Ideal.mem_span_singleton.mpr
    exact OMA.Aux_mo_250110.cancel f n (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp he))
  · rw [Ideal.span_singleton_le_iff_mem]
    change pluckerHom k (pluckerRel k) = 0
    simp [pluckerRel, pluckerHom]
    ring
