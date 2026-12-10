import OMAStatements.S_mo_405366
import Mathlib

-- Problem: mo-405366
-- Upstream: https://mathoverflow.net/questions/405366
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_405366

open OMA.S_mo_405366

theorem top_of_unit {A : Type} [CommRing A] (I : Ideal A) (Q : Submodule A (A ⧸ I)) (v : A)
    (hv : IsUnit v) (hq : (Submodule.Quotient.mk v : A ⧸ I) ∈ Q) : Q = ⊤ := by
  rw [eq_top_iff]
  intro m _
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨v', hv'⟩ := hv.exists_left_inv
  have : (Submodule.Quotient.mk w : A ⧸ I) = (w * v') • (Submodule.Quotient.mk v : A ⧸ I) := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_assoc, hv', mul_one]
  rw [this]
  exact Q.smul_mem _ hq

theorem indec {A K : Type} [CommRing A] [Field K] (φ : A →+* K)
    (hu : ∀ a, φ a ≠ 0 → IsUnit a) (z : A) (hz : φ z = 0) :
    IsIndecomposable A (A ⧸ Ideal.span {z}) := by
  have hI : ∀ a ∈ Ideal.span {z}, φ a = 0 := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [hz]
  refine ⟨⟨⟨Submodule.Quotient.mk 1, 0, fun h => ?_⟩⟩, ?_⟩
  · have := hI 1 ((Submodule.Quotient.mk_eq_zero _).1 h)
    simp at this
  · intro P Q hsup hinf
    have h1 : (Submodule.Quotient.mk 1 : A ⧸ Ideal.span {z}) ∈ P ⊔ Q := hsup ▸ Submodule.mem_top
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h1
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq] at hpq
    have h2 := hI _ hpq
    simp only [map_sub, map_add, map_one] at h2
    by_cases hu0 : φ u = 0
    · have hv0 : φ v ≠ 0 := by
        intro hv0
        rw [hu0, hv0] at h2
        norm_num at h2
      have hQ := top_of_unit _ Q v (hu v hv0) hq
      left
      rw [hQ] at hinf
      simpa using hinf
    · have hP := top_of_unit _ P u (hu u hu0) hp
      right
      rw [hP] at hinf
      simpa using hinf

theorem conn {A K : Type} [CommRing A] [Field K] (φ : A →+* K)
    (hu : ∀ a, φ a ≠ 0 → IsUnit a) : IsConnectedAlgebra A := by
  refine ⟨⟨⟨0, 1, fun h => ?_⟩⟩, ?_⟩
  · have := congrArg φ h
    simp at this
  · intro e he _
    by_cases h0 : φ e = 0
    · left
      have h1 : φ (1 - e) ≠ 0 := by simp [h0]
      obtain ⟨w, hw⟩ := (hu _ h1).exists_left_inv
      have h2 : (1 - e) * e = 0 := by rw [sub_mul, he, one_mul, sub_self]
      calc e = (w * (1 - e)) * e := by rw [hw, one_mul]
        _ = 0 := by rw [mul_assoc, h2, mul_zero]
    · right
      obtain ⟨w, hw⟩ := (hu _ h0).exists_left_inv
      calc e = (w * e) * e := by rw [hw, one_mul]
        _ = w * e := by rw [mul_assoc, he]
        _ = 1 := hw

theorem selfext {A : Type} [CommRing A] (z : A) (hz : z * z = 0) (hz0 : z ≠ 0)
    (hann : ∀ a, a * z = 0 → a ∈ Ideal.span {z}) :
    HasNonSplitExt A (A ⧸ Ideal.span {z}) (A ⧸ Ideal.span {z}) := by
  have hle : Ideal.span {z} ≤ LinearMap.ker (LinearMap.toSpanSingleton A A z) := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [mul_assoc, hz]
  refine ⟨A, inferInstance, inferInstance,
    Submodule.liftQ (Ideal.span {z}) (LinearMap.toSpanSingleton A A z) hle,
    Submodule.mkQ (Ideal.span {z}), ?_, Submodule.mkQ_surjective _, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hm' : a * z = 0 := hm
    exact (Submodule.Quotient.mk_eq_zero _).2 (hann a hm')
  · ext a
    simp only [LinearMap.mem_range, Submodule.ker_mkQ]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact Ideal.mem_span_singleton'.2 ⟨r, rfl⟩
    · intro ha
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      exact ⟨Submodule.Quotient.mk r, rfl⟩
  · rintro ⟨s, hs⟩
    have h1 := LinearMap.congr_fun hs (Submodule.Quotient.mk 1)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply] at h1
    rw [Submodule.Quotient.eq] at h1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 : z • s (Submodule.Quotient.mk 1) = 0 := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton_self z), map_zero]
    have h3 : s (Submodule.Quotient.mk 1) = 1 + r * z := by rw [hr]; ring
    rw [h3, smul_eq_mul] at h2
    apply hz0
    calc z = z * (1 + r * z) - r * (z * z) := by ring
      _ = 0 := by rw [h2, hz]; ring

theorem split {A : Type} [CommRing A] (x y : A)
    (h : ∀ c, x * c ∈ Ideal.span {y} → ∃ c1 r, c = c1 * x + r * y) (hxx : x * x = 0) :
    ¬ HasNonSplitExt A (A ⧸ Ideal.span {x}) (A ⧸ Ideal.span {y}) := by
  rintro ⟨E, _, _, i, p, hi, hp, hr, hns⟩
  apply hns
  obtain ⟨e, he⟩ := hp (Submodule.Quotient.mk 1)
  have hx0 : (Submodule.Quotient.mk x : A ⧸ Ideal.span {x}) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton_self x)
  have h1 : x • e ∈ LinearMap.range i := by
    rw [hr, LinearMap.mem_ker, map_smul, he, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      hx0]
  obtain ⟨n, hn⟩ := h1
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  have h2 : i (x • (Submodule.Quotient.mk c : A ⧸ Ideal.span {y})) = 0 := by
    rw [map_smul, hn, smul_smul, hxx, zero_smul]
  have h3 : x • (Submodule.Quotient.mk c : A ⧸ Ideal.span {y}) = 0 :=
    (injective_iff_map_eq_zero i).1 hi _ h2
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at h3
  obtain ⟨c1, r, hc⟩ := h c h3
  have h4 : (Submodule.Quotient.mk c : A ⧸ Ideal.span {y})
      = x • (Submodule.Quotient.mk c1 : A ⧸ Ideal.span {y}) := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hc, smul_eq_mul]
    have : c1 * x + r * y - x * c1 = r * y := by ring
    rw [this]
    exact Ideal.mem_span_singleton'.2 ⟨r, rfl⟩
  have h5 : x • (e - i (Submodule.Quotient.mk c1)) = 0 := by
    rw [smul_sub, ← map_smul, ← h4, hn, sub_self]
  have h6 : p (i (Submodule.Quotient.mk c1)) = 0 := by
    rw [← LinearMap.mem_ker, ← hr]
    exact LinearMap.mem_range_self _ _
  have hle : Ideal.span {x} ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A E (e - i (Submodule.Quotient.mk c1))) := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, h5, smul_zero]
  refine ⟨Submodule.liftQ (Ideal.span {x}) _ hle, ?_⟩
  apply LinearMap.ext
  intro m
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  show p (a • (e - i (Submodule.Quotient.mk c1))) = _
  rw [map_smul, map_sub, h6, sub_zero, he,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

abbrev D : Type := TrivSqZeroExt ℚ ℚ
abbrev A : Type := TrivSqZeroExt D D

noncomputable def x : A := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)
noncomputable def y : A := TrivSqZeroExt.inr 1

noncomputable def φ : A →+* ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp (TrivSqZeroExt.fstHom D D D).toRingHom

theorem hu : ∀ a : A, φ a ≠ 0 → IsUnit a := by
  intro a ha
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact IsUnit.mk0 _ ha

theorem annx : ∀ a : A, a * x = 0 → a ∈ Ideal.span {x} := by
  intro a ha
  have h1 := congrArg (fun t : A => t.fst.snd) ha
  have h2 := congrArg (fun t : A => t.snd.snd) ha
  simp [x] at h1 h2
  refine Ideal.mem_span_singleton'.2
    ⟨TrivSqZeroExt.inl (TrivSqZeroExt.inl a.fst.snd) + TrivSqZeroExt.inr (TrivSqZeroExt.inl a.snd.snd), ?_⟩
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_) <;> simp [x, h1, h2]

theorem anny : ∀ a : A, a * y = 0 → a ∈ Ideal.span {y} := by
  intro a ha
  have h1 := congrArg (fun t : A => t.snd) ha
  simp [y] at h1
  refine Ideal.mem_span_singleton'.2 ⟨TrivSqZeroExt.inl a.snd, ?_⟩
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [y, h1]

theorem hsplit : ∀ c : A, x * c ∈ Ideal.span {y} → ∃ c1 r, c = c1 * x + r * y := by
  intro c hc
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hc
  have h1 := congrArg (fun t : A => t.fst.snd) hr
  simp [x, y] at h1
  refine ⟨TrivSqZeroExt.inl (TrivSqZeroExt.inl c.fst.snd), TrivSqZeroExt.inl c.snd, ?_⟩
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_) <;>
    simp [x, y, ← h1]

theorem xx : x * x = 0 := by
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_) <;> simp [x]

theorem yy : y * y = 0 := by
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_) <;> simp [y]

theorem x0 : x ≠ 0 := by
  intro h
  have h1 := congrArg (fun t : A => t.fst.snd) h
  simp [x] at h1

theorem y0 : y ≠ 0 := by
  intro h
  have h1 := congrArg (fun t : A => t.snd.fst) h
  simp [y] at h1

theorem fin : Module.Finite ℚ A :=
  inferInstanceAs (Module.Finite ℚ ((ℚ × ℚ) × (ℚ × ℚ)))

end OMA.Aux_mo_405366

open OMA.Aux_mo_405366 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405366.main) := by
  intro h
  have := fin
  exact split x y hsplit xx
    (h ℚ A (conn φ hu) (A ⧸ Ideal.span {x}) (A ⧸ Ideal.span {y})
      (indec φ hu x rfl) (indec φ hu y rfl) (selfext x xx x0 annx) (selfext y yy y0 anny))
