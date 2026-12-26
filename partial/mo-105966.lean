import OMAStatements.S_mo_105966
import Mathlib
-- ID: mo-105966
-- UTC: 2026-12-26T13:42:18Z
-- SHA: aff34ee9d5104f42dccfdceba3052cb1a037ee2f
-- Model: GPT-6
-- Forward implication. Missing: lift relations of bounded Y-degree but
-- potentially unbounded X-degree from finite fields back to characteristic zero.
open Filter OMA.S_mo_105966
open scoped PowerSeries
set_option maxHeartbeats 2400000 in
theorem OMA.partial_1 (f : PowerSeries ℚ) (hf : IsRationalDiagonal f)
    (ha : ∃ d : ℕ, AlgDegLE ℚ f d) :
    ∃ d N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      (∀ n : ℕ, ¬ p ∣ (PowerSeries.coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d := by
  classical
  obtain ⟨k,P,Q,hQ,rfl⟩ := hf
  obtain ⟨d,F,hF,hd,hrel⟩ := ha
  let S (p : ℕ) : Subring ℚ := {
    carrier := {x | p.Prime → ¬ p ∣ x.den}
    zero_mem' := fun hp => by simp [hp.not_dvd_one]
    one_mem' := fun hp => by simp [hp.not_dvd_one]
    neg_mem' := fun {x} hx hp => by simpa using hx hp
    add_mem' := fun {x y} hx hy hp h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim (hx hp) (hy hp)
    mul_mem' := fun {x y} hx hy hp h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim (hx hp) (hy hp) }
  have mem (x : ℚ) : ∀ᶠ p in atTop, x ∈ S p := by
    filter_upwards [eventually_gt_atTop x.den] with p h
    exact fun _ hp => h.not_ge (Nat.le_of_dvd x.den_pos hp)
  have mv (A : MvPolynomial (Fin k) ℚ) :
      ∀ᶠ p in atTop, ∃ B : MvPolynomial (Fin k) (S p), MvPolynomial.map (S p).subtype B = A := by
    induction A using MvPolynomial.induction_on' with
    | monomial n a =>
      filter_upwards [mem a] with p h
      exact ⟨MvPolynomial.monomial n ⟨a,h⟩, by simp⟩
    | add A B h g =>
      filter_upwards [h,g] with p ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v, by rw [map_add,hu,hv]⟩
  have pol (A : Polynomial ℚ) :
      ∀ᶠ p in atTop, ∃ B : Polynomial (S p), B.map (S p).subtype = A := by
    induction A using Polynomial.induction_on' with
    | monomial n a =>
      filter_upwards [mem a] with p h
      exact ⟨Polynomial.monomial n ⟨a,h⟩, by simp⟩
    | add A B h g =>
      filter_upwards [h,g] with p ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v, by rw [Polynomial.map_add,hu,hv]⟩
  have pol2 (A : Polynomial (Polynomial ℚ)) :
      ∀ᶠ p in atTop, ∃ B : Polynomial (Polynomial (S p)),
        B.map (Polynomial.mapRingHom (S p).subtype) = A := by
    induction A using Polynomial.induction_on' with
    | monomial n a =>
      filter_upwards [pol a] with p ⟨u,hu⟩
      exact ⟨Polynomial.monomial n u, by simp [hu]⟩
    | add A B h g =>
      filter_upwards [h,g] with p ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v, by rw [Polynomial.map_add,hu,hv]⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, (F.coeff i).coeff j ≠ 0 := by
    by_contra! h
    apply hF
    ext i j
    simp [h]
  let a := (F.coeff i).coeff j
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((((mv P).and (mv Q)).and (mem (MvPolynomial.constantCoeff Q)⁻¹)).and (pol2 F)).and
      (eventually_gt_atTop a.num.natAbs))
  refine ⟨F.natDegree,N,?_⟩
  intro p hp hnp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨⟨⟨⟨U,hU⟩,⟨V,hV⟩⟩,hinv⟩,⟨G,hG⟩⟩,hlt⟩ := hN p hnp.le
  let s := (S p).subtype
  have den (x : S p) : ((x.val.den : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (x.property hp)
  let r : S p →+* ZMod p := {
    toFun := fun x => (x.val : ZMod p)
    map_one' := by simp
    map_zero' := by simp
    map_add' := fun x y => Rat.cast_add_of_ne_zero (den x) (den y)
    map_mul' := fun x y => Rat.cast_mul_of_ne_zero (den x) (den y) }
  have lift (A : MvPolynomial (Fin k) (S p)) :
      MvPowerSeries.map s (A : MvPowerSeries (Fin k) (S p)) =
        (MvPolynomial.map s A : MvPowerSeries (Fin k) ℚ) := by
    ext n
    simp [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  let W := (V : MvPowerSeries (Fin k) (S p))
  have vc : s (MvPowerSeries.constantCoeff W) = MvPolynomial.constantCoeff Q := by
    rw [← hV]
    change s (MvPowerSeries.coeff 0 W) = MvPolynomial.coeff 0 (MvPolynomial.map s V)
    simp [W, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  have hw : IsUnit W := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    apply IsUnit.of_mul_eq_one (⟨_,hinv⟩ : S p)
    apply (show Function.Injective s from Subtype.val_injective)
    rw [map_mul,vc,map_one]
    exact mul_inv_cancel₀ hQ
  obtain ⟨B,hB⟩ := hw.exists_left_inv
  have bi : MvPowerSeries.map s B = (Q : MvPowerSeries (Fin k) ℚ)⁻¹ := by
    apply (MvPowerSeries.eq_inv_iff_mul_eq_one (by
      change MvPowerSeries.coeff 0 (Q : MvPowerSeries (Fin k) ℚ) ≠ 0
      rw [MvPolynomial.coeff_coe]
      exact hQ)).mpr
    have e := congrArg (MvPowerSeries.map s) hB
    rw [map_mul, map_one, show W = _ from rfl, lift, hV] at e
    exact e
  let g : PowerSeries (S p) := PowerSeries.mk fun n =>
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => n)
      ((U : MvPowerSeries (Fin k) (S p)) * B)
  have eg : PowerSeries.map s g = diag ((P : MvPowerSeries (Fin k) ℚ) *
      (Q : MvPowerSeries (Fin k) ℚ)⁻¹) := by
    ext n
    rw [PowerSeries.coeff_map]
    unfold g diag
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← MvPowerSeries.coeff_map, map_mul, lift, bi, hU]
  rw [← eg] at hrel ⊢
  constructor
  · intro n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n g).property hp
  have er : red p (PowerSeries.map s g) = PowerSeries.map r g := by
    ext n
    unfold red
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_map]
    rw [← div_eq_mul_inv]
    exact (Rat.cast_def _).symm
  rw [er]
  refine ⟨G.map (Polynomial.mapRingHom r), ?_, ?_, ?_⟩
  · have eq : s ((G.coeff i).coeff j) = a := by
      unfold a
      rw [← hG, Polynomial.coeff_map]
      exact (Polynomial.coeff_map _ _).symm
    intro he
    have e := congrArg (fun T : Polynomial (Polynomial (ZMod p)) => (T.coeff i).coeff j) he
    simp [Polynomial.coeff_map] at e
    change ((s ((G.coeff i).coeff j) : ℚ) : ZMod p) = 0 at e
    rw [eq, Rat.cast_def] at e
    have hn : (a.num : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
      exact fun h => hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hij)) h)
    exact div_ne_zero hn (eq ▸ den ((G.coeff i).coeff j) : (a.den : ZMod p) ≠ 0) e
  · rw [← hG, Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (Polynomial.mapRingHom (S p).subtype) from
          Polynomial.map_injective _ Subtype.val_injective)]
    exact Polynomial.natDegree_map_le
  · have transport {K : Type} [CommRing K] (t : S p →+* K) :
        ((G.map (Polynomial.mapRingHom t)).map Polynomial.coeToPowerSeries.ringHom).eval
          (PowerSeries.map t g) = PowerSeries.map t
            ((G.map Polynomial.coeToPowerSeries.ringHom).eval g) := by
      rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
      have h : (Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.mapRingHom t) =
          (PowerSeries.map t).comp Polynomial.coeToPowerSeries.ringHom := by
        apply RingHom.ext
        intro x
        exact Polynomial.polynomial_map_coe
      rw [h]
    rw [← hG, transport] at hrel
    rw [transport, PowerSeries.map_injective s Subtype.val_injective
      (hrel.trans (map_zero _).symm), map_zero]

