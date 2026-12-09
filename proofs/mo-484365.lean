import OMAStatements.S_mo_484365
import Mathlib

-- Problem: mo-484365
-- Upstream: https://mathoverflow.net/questions/484365
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux484365

open MvPolynomial

variable {k : Type} [Field k] {d : ℕ}


lemma mem_pow_iff (j : ℕ) (f : MvPolynomial (Fin d) k) :
    f ∈ ((Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k)))) ^ j ↔ ∀ s : Fin d →₀ ℕ, s.degree < j → f.coeff s = 0 :=
  MvPolynomial.mem_pow_idealOfVars_iff' j f

lemma Xpow_not_mem (hd : 0 < d) (n : ℕ) :
    (X ⟨0, hd⟩ : MvPolynomial (Fin d) k) ^ n ∉ ((Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k)))) ^ (n + 1) := by
  intro h
  rw [mem_pow_iff] at h
  have := h (Finsupp.single ⟨0, hd⟩ n) (by rw [Finsupp.degree_single]; omega)
  rw [X_pow_eq_monomial, coeff_monomial, if_pos rfl] at this
  exact one_ne_zero this

lemma one_not_mem (n : ℕ) : (1 : MvPolynomial (Fin d) k) ∉ ((Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k)))) ^ (n + 1) := by
  intro h
  rw [mem_pow_iff] at h
  have := h 0 (by simp)
  simp at this

end OMA.Aux484365

open OMA.Aux484365 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_484365.main := by
  intro k _ d n hd
  set m : Ideal (MvPolynomial (Fin d) k) := Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k)) with hm
  set I := m ^ (n + 1) with hI
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hTMpow : ∀ j, (OMA.S_mo_484365.TM k d n) ^ j = Ideal.map (Ideal.Quotient.mk I) (m ^ j) :=
    fun j => (Ideal.map_pow _ _ _).symm
  have hbot : (OMA.S_mo_484365.TM k d n) ^ (n + 1) = ⊥ := by
    rw [hTMpow]; exact Ideal.map_quotient_self I
  have hmax : (OMA.S_mo_484365.TM k d n).IsMaximal := by
    have hmker : m = RingHom.ker (constantCoeff (σ := Fin d) (R := k)) := by
      ext f
      rw [RingHom.mem_ker, ← pow_one m, hm, mem_pow_iff, constantCoeff_eq]
      constructor
      · intro h; exact h 0 (by simp)
      · intro h s hs
        have : s = 0 := (Finsupp.degree_eq_zero_iff s).1 (by omega)
        rw [this]; exact h
    have hmmax : m.IsMaximal := by
      rw [hmker]
      exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, constantCoeff_C _ c⟩)
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj hmmax with h | h
    · exfalso
      have h1 : (OMA.S_mo_484365.TM k d n) ^ (n + 1) = ⊤ := by
        show (Ideal.map (Ideal.Quotient.mk I) m) ^ (n + 1) = ⊤
        rw [h, Ideal.top_pow]
      rw [hbot] at h1
      have : (1 : OMA.S_mo_484365.TR k d n) ∈ (⊥ : Ideal _) := by rw [h1]; trivial
      rw [Ideal.mem_bot, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at this
      exact one_not_mem n this
    · exact h
  refine ⟨⟨hmax, ?_⟩, hbot, ?_, ?_⟩
  · intro J hJ
    symm
    apply hmax.eq_of_le hJ.ne_top
    intro x hx
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hx
    apply hJ.isPrime.mem_of_pow_mem (n + 1)
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hf _)]
    exact J.zero_mem
  · intro h
    have hx : Ideal.Quotient.mk I ((X ⟨0, hd⟩ : MvPolynomial (Fin d) k) ^ n) ∈
        (OMA.S_mo_484365.TM k d n) ^ n := by
      rw [hTMpow]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (⟨0, hd⟩ : Fin d))) _)
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Xpow_not_mem hd n hx
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro hx
      obtain ⟨f, rfl⟩ := hsurj x
      rw [hTMpow]
      apply Ideal.mem_map_of_mem
      rw [mem_pow_iff]
      intro s hs
      have h0 := hx (Ideal.Quotient.mk I (X ⟨0, hd⟩))
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (⟨0, hd⟩ : Fin d))))
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hI, mem_pow_iff] at h0
      have := h0 (s + Finsupp.single ⟨0, hd⟩ 1)
        (by rw [map_add, Finsupp.degree_single]; omega)
      rwa [coeff_mul_X] at this
    · intro hx y hy
      have : x * y ∈ (OMA.S_mo_484365.TM k d n) ^ (n + 1) := by
        rw [pow_succ (OMA.S_mo_484365.TM k d n) n]; exact Ideal.mul_mem_mul hx hy
      rw [hbot] at this
      exact (Ideal.mem_bot).1 this
