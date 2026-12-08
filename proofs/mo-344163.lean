import OMAStatements.S_mo_344163
import Mathlib

-- Problem: mo-344163
-- Upstream: https://mathoverflow.net/questions/344163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux344163

open WeierstrassCurve OMA.S_mo_344163
open scoped WeierstrassCurve.Projective

universe u

abbrev K0 : Type := CyclotomicField 4 ℚ

abbrev KK : Type u := ULift.{u} K0

instance : CharZero KK.{u} :=
  charZero_of_injective_ringHom (f := (ULift.ringEquiv (R := K0)).symm.toRingHom)
    (ULift.ringEquiv (R := K0)).symm.injective

instance : NumberField KK.{u} where
  to_charZero := inferInstance
  to_finiteDimensional :=
    Module.Finite.of_surjective
      ((ULift.ringEquiv (R := K0)).symm.toRingHom.toRatAlgHom.toLinearMap)
      (ULift.ringEquiv (R := K0)).symm.surjective

theorem exists_i : ∃ i : KK.{u}, i * i = -1 := by
  let _ : Algebra ℚ K0 := CyclotomicField.algebra 4 ℚ
  have h := IsCyclotomicExtension.zeta_spec 4 ℚ K0
  set ζ : K0 := IsCyclotomicExtension.zeta 4 ℚ K0
  have h4 : ζ ^ 4 = 1 := h.pow_eq_one
  have h2 : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  refine ⟨ULift.up (ζ), ?_⟩
  apply ULift.ext
  change ζ * ζ = -1
  have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by ring_nf; rw [h4]; ring
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (sub_eq_zero.1 h') h2
  · linear_combination h'


section
variable {K : Type u} [Field K]

noncomputable def jEnd (W : WeierstrassCurve K) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (h6 : W.a₆ = 0) (i : K) (hi : i * i = -1) : AlgebraicEnd W where
  app {A} _ _ k p := ⟨Quotient.map' (fun v => ![-v 0, k i * v 1, v 2]) (by
      intro v w h
      obtain ⟨a, rfl⟩ := h
      refine ⟨a, ?_⟩
      funext j
      fin_cases j <;> simp [Units.smul_def, mul_left_comm]) p.val, by
    obtain ⟨v, hvp, hv, j, hj⟩ := p.property
    have hk : k i * k i = -1 := by rw [← map_mul, hi]; simp
    have hu : IsUnit (k i) := IsUnit.of_mul_eq_one (-(k i)) (by linear_combination (-1 : A) * hk)
    refine ⟨![-v 0, k i * v 1, v 2], by rw [← hvp]; rfl, ?_, j, ?_⟩
    · rw [Projective.equation_iff] at hv ⊢
      simp [h1, h2, h3, h6] at hv ⊢
      linear_combination (-1 : A) * hv + v 1 ^ 2 * v 2 * hk
    · fin_cases j
      · simpa using hj
      · simpa using hu.mul hj
      · simpa using hj⟩
  natural {A B} _ _ _ _ k f p := by
    obtain ⟨q, v, hvp, hv⟩ := p
    subst hvp
    apply Subtype.ext
    change (⟦_⟧ : Projective.PointClass B) = ⟦_⟧
    congr 1
    funext j
    fin_cases j <;> simp
  pointed {A} _ _ k := by
    have hk : k i * k i = -1 := by rw [← map_mul, hi]; simp
    apply Subtype.ext
    change (⟦_⟧ : Projective.PointClass A) = ⟦_⟧
    apply Quotient.sound
    refine ⟨⟨k i, -(k i), by linear_combination (-1 : A) * hk, by linear_combination (-1 : A) * hk⟩, ?_⟩
    funext j
    fin_cases j <;> simp [Units.smul_def]

theorem no_main [NumberField K] (i : K) (hi : i * i = -1)
    (h : ∀ (R : Subring K) (W : WeierstrassCurve R),
      coefficientRing (W.map R.subtype) = R → (W.map R.subtype).IsElliptic →
      ∃ F : Completion W, ∃ restrict : AlgebraicEnd (W.map R.subtype) → FormalEnd F.law,
        Function.Bijective restrict ∧ ∀ f, IsCompletion R W F f (restrict f)) : False := by
  let R : Subring K := ⊥
  let W : WeierstrassCurve R := ⟨0, 0, 0, 1, 0⟩
  have hc : coefficientRing (W.map R.subtype) = R := by
    apply le_bot_iff.1
    apply Subring.closure_le.2
    rintro x (rfl | rfl | rfl | rfl | rfl)
    exacts [W.a₁.2, W.a₂.2, W.a₃.2, W.a₄.2, W.a₆.2]
  have he : (W.map R.subtype).IsElliptic := by
    refine ⟨?_⟩
    rw [isUnit_iff_ne_zero]
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  obtain ⟨F, restrict, -, hcomp⟩ := h R W hc he
  have key := hcomp (jEnd (W.map R.subtype) (by simp [W]) (by simp [W]) (by simp [W])
    (by simp [W]) i hi)
  set g := restrict (jEnd (W.map R.subtype) (by simp [W]) (by simp [W]) (by simp [W])
    (by simp [W]) i hi) with hg
  set s : PowerSeries K := g.val.map R.subtype with hs
  set w' : PowerSeries K := F.w.map R.subtype with hw'
  have key' : (⟦![-(chartPoint (PowerSeries.X (R := K)) w') 0,
      PowerSeries.C i * chartPoint (PowerSeries.X (R := K)) w' 1,
      chartPoint (PowerSeries.X (R := K)) w' 2]⟧ : Projective.PointClass (PowerSeries K)) =
      ⟦chartPoint s (w'.subst s)⟧ := key
  obtain ⟨u, hu⟩ := Quotient.exact key'
  have e0 := congrFun hu 0
  have e1 := congrFun hu 1
  simp [chartPoint, Units.smul_def] at e0 e1
  rw [e1] at e0
  have hC : PowerSeries.C i * PowerSeries.C i = (-1 : PowerSeries K) := by
    rw [← map_mul, hi]; simp
  have hsX : s = PowerSeries.C i * PowerSeries.X := by
    linear_combination (PowerSeries.C i) * e0 + s * hC
  have h1 : PowerSeries.coeff 1 s = i := by rw [hsX]; simp
  rw [hs, PowerSeries.coeff_map] at h1
  have hmem : i ∈ (⊥ : Subring K) := by rw [← h1]; exact SetLike.coe_mem _
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 hmem
  have : ((n * n : ℤ) : K) = ((-1 : ℤ) : K) := by push_cast; rw [hn, hi]
  have := Int.cast_injective this
  nlinarith

end

end OMA.Aux344163

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_344163.main := by
  intro h
  obtain ⟨i, hi⟩ := OMA.Aux344163.exists_i
  exact OMA.Aux344163.no_main i hi (h _)
