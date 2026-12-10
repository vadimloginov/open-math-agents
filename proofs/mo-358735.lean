import OMAStatements.S_mo_358735
import Mathlib

-- Problem: mo-358735
-- Upstream: https://mathoverflow.net/questions/358735
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_358735
open OMA.S_mo_358735 MvPolynomial

theorem quot_smul {R : Type} [CommRing R] (I : Ideal R) (g a : R) :
    g • (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (g * a) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

theorem reg_quot_iff {R : Type} [CommRing R] (I : Ideal R) (g : R) :
    IsSMulRegular (R ⧸ I) g ↔ ∀ a, g * a ∈ I → a ∈ I := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h a ha
    have := h (Ideal.Quotient.mk I a) (by rw [quot_smul, Ideal.Quotient.eq_zero_iff_mem]; exact ha)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · intro h m hm
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [quot_smul, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h a hm)

theorem reg_iff {R : Type} [CommRing R] (g : R) :
    IsSMulRegular R g ↔ ∀ a, g * a = 0 → a = 0 := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  simp only [smul_eq_mul]

noncomputable def psi (T : Finset (Fin 3)) :
    MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  aeval (fun i => if i ∈ T then (0 : MvPolynomial (Fin 3) ℚ) else X i)

theorem sub_psi_mem (T : Finset (Fin 3)) (p : MvPolynomial (Fin 3) ℚ) :
    p - psi T p ∈ Ideal.span ((fun i => (X i : MvPolynomial (Fin 3) ℚ)) '' (T : Set (Fin 3))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [psi, algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have e : p * X i - psi T p * psi T (X i) =
        (p - psi T p) * X i + psi T p * (X i - psi T (X i)) := by ring
    rw [e]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    by_cases hi : i ∈ T
    · simp only [psi, aeval_X, if_pos hi, sub_zero]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    · simp only [psi, aeval_X, if_neg hi, sub_self]
      exact zero_mem _

theorem mem_iff (T : Finset (Fin 3)) (p : MvPolynomial (Fin 3) ℚ) :
    p ∈ Ideal.span ((fun i => (X i : MvPolynomial (Fin 3) ℚ)) '' (T : Set (Fin 3))) ↔
      psi T p = 0 := by
  constructor
  · intro h
    have hle : Ideal.span ((fun i => (X i : MvPolynomial (Fin 3) ℚ)) '' (T : Set (Fin 3))) ≤
        RingHom.ker (psi T).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp [RingHom.mem_ker, psi, Finset.mem_coe.mp hi]
    exact RingHom.mem_ker.mp (hle h)
  · intro h
    have := sub_psi_mem T p
    rwa [h, sub_zero] at this

theorem span0 : Ideal.span ({X 0} : Set (MvPolynomial (Fin 3) ℚ)) =
    Ideal.span ((fun i => (X i : MvPolynomial (Fin 3) ℚ)) '' (({0} : Finset (Fin 3)) : Set (Fin 3))) := by
  simp [Set.image_singleton]

theorem span01 : Ideal.span ({X 0, X 1 * (1 - X 0)} : Set (MvPolynomial (Fin 3) ℚ)) =
    Ideal.span ((fun i => (X i : MvPolynomial (Fin 3) ℚ)) '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) := by
  rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Ideal.mem_span_pair.mpr ⟨-X 1, 1, by ring⟩
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Ideal.mem_span_pair.mpr ⟨X 1, 1, by ring⟩

end OMA.Aux_mo_358735

theorem OMA.solution : type_of% @OMA.S_mo_358735.main := by
  open OMA.S_mo_358735 OMA.Aux_mo_358735 MvPolynomial in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ f
    have h2 : ∀ y : R, Ideal.Quotient.mk (Ideal.span ({f} : Set R)) y = 0 ↔ ∃ x : R, f * x = y := by
      intro y
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      simp only [mul_comm]
    simp only [h2, implies_true, and_true]
    rfl
  · intro R _ f₁ f₂
    refine ⟨fun c => by simp only [koszulD1, koszulD2]; ring, fun y => ?_, ?_⟩
    · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
      constructor
      · rintro ⟨a, b, h⟩; exact ⟨(a, b), by rw [← h]; simp only [koszulD1]; ring⟩
      · rintro ⟨v, h⟩; exact ⟨v.1, v.2, by rw [← h]; simp only [koszulD1]; ring⟩
    · rintro ⟨h1, h2⟩
      rw [reg_iff] at h1
      rw [reg_quot_iff] at h2
      refine ⟨fun c c' h => ?_, fun v hv => ?_⟩
      · have := congrArg Prod.snd h
        simp only [koszulD2] at this
        have : f₁ * (c - c') = 0 := by rw [mul_sub, this, sub_self]
        exact sub_eq_zero.mp (h1 _ this)
      · obtain ⟨a, b⟩ := v
        simp only [koszulD1] at hv
        have hb : b ∈ Ideal.span ({f₁} : Set R) :=
          h2 b (Ideal.mem_span_singleton'.mpr ⟨-a, by linear_combination -hv⟩)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
        refine ⟨c, ?_⟩
        simp only [koszulD2, Prod.mk.injEq]
        refine ⟨?_, by rw [← hc, mul_comm]⟩
        have : f₁ * (a + f₂ * c) = 0 := by rw [← hc] at hv; linear_combination hv
        have := h1 _ this
        linear_combination -this
  · intro R _ S f₁ f₂ ⟨h1, h2⟩
    rw [reg_iff] at h1
    rw [reg_quot_iff] at h2
    refine ⟨?_, ?_⟩
    · rw [reg_iff]
      intro z hz
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective S z
      dsimp only at hrs
      subst hrs
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨m, hm⟩ := hz
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨m, h1 _ (by linear_combination hm)⟩
    · rw [reg_quot_iff]
      intro z hz
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective S z
      dsimp only at hrs
      subst hrs
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨⟨a0, u⟩, hau⟩ := IsLocalization.mk'_surjective S a
      dsimp only at hau
      subst hau
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists S] at ha
      obtain ⟨c, hc⟩ := ha
      have hmem : (c : R) * u * r ∈ Ideal.span ({f₁} : Set R) :=
        h2 _ (Ideal.mem_span_singleton'.mpr ⟨c * s * a0, by
          linear_combination hc⟩)
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
      have e : IsLocalization.mk' (Localization S) r s =
          IsLocalization.mk' (Localization S) ((c : R) * u * r) (c * u * s) := by
        rw [IsLocalization.mk'_eq_iff_eq]
        congr 1
        simp only [Submonoid.coe_mul]
        ring
      rw [e, ← hb, mul_comm, ← IsLocalization.mul_mk'_eq_mk'_of_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨_, mul_comm _ _⟩
  · refine ⟨?_, ?_⟩
    · dsimp only
      refine ⟨fun c c' h => ?_, ⟨(X 1, -X 0), by simp only [koszulD1]; ring, fun c h => ?_⟩⟩
      · have := congrArg Prod.snd h
        simp only [koszulD2] at this
        exact mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero 0)) this
      · have := congrArg Prod.snd h
        simp only [koszulD2] at this
        have h3 : (X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 * c) = X 0 * (-1) := by
          linear_combination this
        have h4 := mul_left_cancel₀ (X_ne_zero 0) h3
        have h5 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h4
        simp at h5
    · dsimp only
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [reg_iff]
        intro a ha
        exact (mul_eq_zero.mp ha).resolve_left (X_ne_zero 0)
      · rw [reg_quot_iff, span0]
        intro a ha
        rw [mem_iff] at ha ⊢
        have hg : psi {0} (X 1 * (1 - X 0)) = X 1 := by simp [psi]
        rw [map_mul, hg] at ha
        exact (mul_eq_zero.mp ha).resolve_left (X_ne_zero 1)
      · rw [reg_quot_iff, span01]
        intro a ha
        rw [mem_iff] at ha ⊢
        have hg : psi {0, 1} (X 2 * (1 - X 0)) = X 2 := by simp [psi]
        rw [map_mul, hg] at ha
        exact (mul_eq_zero.mp ha).resolve_left (X_ne_zero 2)
      · rintro ⟨-, h, -⟩
        rw [reg_quot_iff] at h
        have hmem := h (X 1) (Ideal.mem_span_singleton'.mpr ⟨X 2, by ring⟩)
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
        have := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) hb
        simp at this
