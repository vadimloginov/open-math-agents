import OMAStatements.S_mo_449861
import Mathlib

-- Problem: mo-449861
-- Upstream: https://mathoverflow.net/questions/449861
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_449861

open OMA.S_mo_449861 MvPolynomial

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℤ
abbrev Q (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

noncomputable abbrev prodX (n : ℕ) : P n := ∏ i : Fin n, X i

noncomputable def ev (n k : ℕ) : P n →+* Q n :=
  eval₂Hom (C.comp (Int.castRingHom (ZMod 2))) (fun i => if i.val < k then 1 else X i)

lemma ev_prod_ne_zero (n k : ℕ) : ev n k (prodX n) ≠ 0 := by
  rw [prodX, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [ev, eval₂Hom_X']
  split
  · exact one_ne_zero
  · exact X_ne_zero _

lemma ker_disj {n : ℕ} {A : Type} [CommRing A] [IsDomain A] (f : P n →+* A)
    (hf : f (prodX n) ≠ 0) :
    Disjoint (Submonoid.powers (prodX n) : Set (P n)) (RingHom.ker f : Set (P n)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨j, rfl⟩ hx
  exact (pow_ne_zero j hf) (by simpa only [SetLike.mem_coe, RingHom.mem_ker, map_pow] using hx)

noncomputable def prime (n k : ℕ) :
    {p : PrimeSpectrum (P n) // Disjoint (Submonoid.powers (prodX n) : Set (P n)) p.asIdeal} :=
  ⟨⟨RingHom.ker (ev n k), RingHom.ker_isPrime _⟩, ker_disj _ (ev_prod_ne_zero n k)⟩

lemma ev_C (n k : ℕ) (a : ℤ) :
    ev n k (C a) = C (a : ZMod 2) := by
  simp [ev]

lemma ev_X (n k : ℕ) (i : Fin n) :
    ev n k (X i) = if i.val < k then 1 else X i := by
  simp [ev, eval₂Hom_X']

lemma X_sub_one_ne_zero {n : ℕ} (i : Fin n) : (X i - 1 : Q n) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ZMod 2))) h
  simp at hh

lemma prime_lt (n : ℕ) {k l : ℕ} (hkl : k < l) (hkn : k < n) :
    prime n k < prime n l := by
  change RingHom.ker (ev n k) < RingHom.ker (ev n l)
  let g : Q n →+* Q n := eval₂Hom C (fun i => if i.val < l then 1 else X i)
  have he : g.comp (ev n k) = ev n l := by
    ext1
    · apply RingHom.ext
      intro a
      simp [g]
    · rename_i i
      simp only [RingHom.comp_apply, ev_X]
      by_cases h : (i : ℕ) < k
      · simp [h, h.trans hkl]
      · simp [h, g]
  apply lt_of_le_of_ne
  · intro x hx
    change ev n k x = 0 at hx
    change ev n l x = 0
    rw [← he, RingHom.comp_apply, hx, map_zero]
  · intro hh
    let i : Fin n := ⟨k, hkn⟩
    have hx : X i - 1 ∈ RingHom.ker (ev n l) := by
      change ev n l (X i - 1) = 0
      simp [ev_X, i, hkl]
    rw [← hh] at hx
    change ev n k (X i - 1) = 0 at hx
    exact X_sub_one_ne_zero i (by simpa [ev_X, i] using hx)

noncomputable def bottomPrime (n : ℕ) :
    {p : PrimeSpectrum (P n) // Disjoint (Submonoid.powers (prodX n) : Set (P n)) p.asIdeal} :=
  ⟨⊥, by
    rw [PrimeSpectrum.asIdeal_bot]
    have h : prodX n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i)
    apply Set.disjoint_left.mpr
    rintro x ⟨j, rfl⟩ hx
    exact pow_ne_zero j h (by simpa using hx)⟩

lemma bottom_lt (n k : ℕ) : bottomPrime n < prime n k := by
  change (⊥ : Ideal (P n)) < RingHom.ker (ev n k)
  apply lt_of_le_of_ne bot_le
  intro he
  have h : C (2 : ℤ) ∈ RingHom.ker (ev n k) := by
    change ev n k (C 2) = 0
    rw [ev_C]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  rw [← he] at h
  simp at h

theorem torus_dim (n : ℕ) : ringKrullDim (TorusRepRing n) = (n : WithBot ℕ∞) + 1 := by
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers (prodX n)) (TorusRepRing n)
  apply le_antisymm
  · have h := Order.krullDim_le_of_strictMono (fun p => (e p).val)
      (fun a b hab => e.strictMono hab)
    change ringKrullDim (TorusRepRing n) ≤ ringKrullDim (P n) at h
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField] at h
    simpa [add_comm] using h
  · let s : LTSeries {p : PrimeSpectrum (P n) //
        Disjoint (Submonoid.powers (prodX n) : Set (P n)) p.asIdeal} :=
      { length := n
        toFun := fun k => prime n k.val
        step := fun i => prime_lt n (by simp) i.isLt }
    let t := s.cons (bottomPrime n) (bottom_lt n 0)
    have h := Order.LTSeries.length_le_krullDim (LTSeries.map t e.symm e.symm.strictMono)
    simpa [t, s, RelSeries.cons, RelSeries.append, RelSeries.singleton, ringKrullDim, add_comm] using h

theorem integral_dim (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hf : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro l
    obtain ⟨P, _, hP, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      l.head.asIdeal (⊥ : Ideal S) (by
        rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hf]
        exact bot_le)
    let : P.IsPrime := hP
    let : P.LiesOver l.head.asIdeal := ⟨he.symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [hL])
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b hab
    exact Ideal.IsIntegral.comap_lt_comap (I := a.asIdeal) (J := b.asIdeal) hab

end OMA.Aux_mo_449861

theorem OMA.solution : type_of% @OMA.S_mo_449861.main := by
  refine ⟨OMA.Aux_mo_449861.torus_dim, OMA.Aux_mo_449861.integral_dim, ?_⟩
  intro n R _ _ _ h
  rw [OMA.Aux_mo_449861.integral_dim R _ h, OMA.Aux_mo_449861.torus_dim]
