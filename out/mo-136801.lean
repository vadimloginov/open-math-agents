import OMAStatements.S_mo_136801
import Mathlib
-- ID: mo-136801
-- UTC: 2026-12-21T05:36:22Z
-- SHA: 204eb18719af49b30b23511e673be0767c0e6069
-- Model: unknown
-- Adapted from reductions/mo-136801.R1.lean by @samuelmichelich.

open scoped BigOperators Matrix Kronecker
open Matrix

namespace GrassmannChart

noncomputable section

private abbrev CM (m k : ℕ) := Matrix (Fin m) (Fin k) ℂ

private abbrev coords (m k : ℕ) := Fin m × Fin k

private def entries (m k : ℕ) : CM m k ≃ₗ[ℂ] (coords m k → ℂ) where
  toFun A ij := A ij.1 ij.2
  invFun a := Matrix.of fun i j => a (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def left (m k : ℕ) (L : CM m m) : CM m k →ₗ[ℂ] CM m k where
  toFun A := L * A
  map_add' := Matrix.mul_add L
  map_smul' c A := Matrix.mul_smul L c A

lemma left_det (m k : ℕ) (L : CM m m) :
    (left m k L).det = L.det ^ k := by
  let e := entries m k
  have E : e.toLinearMap ∘ₗ left m k L ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (L ⊗ₖ (1 : CM k k)) := by
    apply LinearMap.ext
    intro x
    funext ij
    obtain ⟨i,j⟩ := ij
    change ∑ l, L i l * x (l,j) = ((L ⊗ₖ (1 : CM k k)) *ᵥ x) (i,j)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.one_apply]
  rw [← LinearMap.det_conj (left m k L) e, E, LinearMap.det_toLin', Matrix.det_kronecker]
  simp

lemma left_real_det (m k : ℕ) (L : CM m m) :
    ((left m k L).restrictScalars ℝ).det = Complex.normSq L.det ^ k := by
  rw [LinearMap.det_restrictScalars, left_det, Algebra.norm_complex_apply, map_pow]

open MeasureTheory MeasureTheory.Measure

local instance complexVolumeHaar : IsAddHaarMeasure (volume : Measure ℂ) := by
  let e := Complex.basisOneI.equivFun.toContinuousLinearEquiv
  let _ : IsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) := isAddHaarMeasure_volume_pi _
  have h := e.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map volume
    e.symm.continuous e.continuous
  have he : Measure.map e.symm volume = (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_pi.symm.map_eq
  change IsAddHaarMeasure (Measure.map e.symm volume) at h
  rwa [he] at h

local instance matrixVolumeHaar (m k : ℕ) :
    IsAddHaarMeasure (volume : Measure (Fin m → Fin k → ℂ)) := by
  change IsAddHaarMeasure (Measure.pi fun _ : Fin m =>
    Measure.pi fun _ : Fin k => (volume : Measure ℂ))
  exact Measure.pi.isAddHaarMeasure _

lemma map_left_volume (m k : ℕ) (L : CM m m) (hL : L.det ≠ 0) :
    Measure.map (fun A : CM m k => L * A) (OMA.S_mo_136801.matrixVolume m k) =
      ENNReal.ofReal (Complex.normSq L.det ^ k)⁻¹ • OMA.S_mo_136801.matrixVolume m k := by
  let f : (Fin m → Fin k → ℂ) →ₗ[ℝ] (Fin m → Fin k → ℂ) :=
    (left m k L).restrictScalars ℝ
  have hdet : f.det = Complex.normSq L.det ^ k := left_real_det m k L
  have hpos : 0 < Complex.normSq L.det ^ k := pow_pos (Complex.normSq_pos.mpr hL) _
  have he := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin m → Fin k → ℂ))
    (f := f) (by rw [hdet]; exact hpos.ne')
  rw [hdet, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at he
  exact he

end

end GrassmannChart




open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace GrassmannGram

noncomputable section

private abbrev CM (m k : ℕ) := Matrix (Fin m) (Fin k) ℂ

private def energy {m k : ℕ} (A : CM m k) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

lemma energy_trace {m k : ℕ} (A : CM m k) : energy A = (Aᴴ * A).trace.re := by
  unfold energy
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [Finset.sum_comm]

private def gram {m k : ℕ} (Z : CM m k) : CM k k := 1 + Zᴴ * Z

lemma energy_gram {k m : ℕ} (Z : CM m k) (A : CM k k) :
    energy A + energy (Z * A) = (Aᴴ * gram Z * A).trace.re := by
  rw [energy_trace A, energy_trace (Z * A), ← Complex.add_re, ← Matrix.trace_add]
  congr 2
  simp [gram, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma gram_factor {k m : ℕ} (Z : CM m k) :
    ∃ S : CM k k, S.det ≠ 0 ∧
      (gram Z).det.re = Complex.normSq S.det ∧
      ∀ A : CM k k, energy A + energy (Z * A) = energy (S * A) := by
  have hp : (gram Z).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self Z)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  change gram Z = Sᴴ * S at hS
  have hdet : (gram Z).det = (Complex.normSq S.det : ℂ) := by
    rw [hS, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self]
  have hs : S.det ≠ 0 := by
    intro h
    have hG := hp.isUnit
    apply (Matrix.isUnit_iff_isUnit_det (gram Z)).mp hG |>.ne_zero
    simp [hdet, h]
  refine ⟨S, hs, by rw [hdet, Complex.ofReal_re], ?_⟩
  intro A
  rw [energy_gram, energy_trace, Matrix.conjTranspose_mul, hS]
  simp only [Matrix.mul_assoc]

end

end GrassmannGram


namespace GrassmannProfile

open Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix BigOperators ENNReal
open GrassmannChart GrassmannGram

noncomputable section

private abbrev CM := GrassmannChart.CM

private def jacobianWeight {k : ℕ} (m : ℕ) (A : CM k k) : ℝ≥0∞ :=
  ENNReal.ofReal (Complex.normSq A.det) ^ m

private def standardIntegrand {k : ℕ} (m : ℕ) (A : CM k k) : ℝ≥0∞ :=
  jacobianWeight m A * ENNReal.ofReal (Real.exp (-energy A))

private def chartIntegrand {k m : ℕ} (Z : CM m k) (A : CM k k) : ℝ≥0∞ :=
  jacobianWeight m A * ENNReal.ofReal (Real.exp (-(energy A + energy (Z * A))))

lemma measurable_standardIntegrand {k : ℕ} (m : ℕ) :
    Measurable (standardIntegrand (k := k) m) := by
  change Measurable (fun A : Fin k → Fin k → ℂ =>
    ENNReal.ofReal (Complex.normSq (Matrix.det A)) ^ m *
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, Complex.normSq (A i j)))))
  have hd : Continuous (fun A : Fin k → Fin k → ℂ => Matrix.det A) :=
    continuous_id.matrix_det
  have he : Continuous (fun A : Fin k → Fin k → ℂ =>
      ∑ i, ∑ j, Complex.normSq (A i j)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))
  exact ((Complex.continuous_normSq.comp hd).measurable.ennreal_ofReal.pow_const m).mul
    ((Real.continuous_exp.comp he.neg).measurable.ennreal_ofReal)

lemma profile_scale {k m : ℕ} (Z : CM m k) :
    (∫⁻ A, chartIntegrand Z A ∂OMA.S_mo_136801.matrixVolume k k) =
      (ENNReal.ofReal (gram Z).det.re)⁻¹ ^ (k + m) *
        ∫⁻ A, standardIntegrand m A ∂OMA.S_mo_136801.matrixVolume k k := by
  obtain ⟨S, hnS, hd, hE⟩ := gram_factor Z
  let d := ENNReal.ofReal (gram Z).det.re
  have hpos : 0 < (gram Z).det.re := by rw [hd]; exact Complex.normSq_pos.mpr hnS
  have hd' : d = ENNReal.ofReal (Complex.normSq S.det) := congrArg ENNReal.ofReal hd
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hJ (A : CM k k) : jacobianWeight m (S * A) = d ^ m * jacobianWeight m A := by
    unfold jacobianWeight
    rw [Matrix.det_mul, map_mul, ENNReal.ofReal_mul (Complex.normSq_nonneg _), mul_pow]
    rw [hd']
  have he (A : CM k k) : chartIntegrand Z A = (d ^ m)⁻¹ * standardIntegrand m (S * A) := by
    rw [chartIntegrand, standardIntegrand, hJ, hE]
    simp only [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hd0) (ENNReal.pow_ne_top hdt), one_mul]
  have hs : Measurable (fun A : CM k k => S * A) := by
    let f : (Fin k → Fin k → ℂ) →ₗ[ℝ] (Fin k → Fin k → ℂ) :=
      (left k k S).restrictScalars ℝ
    exact f.continuous_of_finiteDimensional.measurable
  have hstd : Measurable (standardIntegrand (k := k) m) := measurable_standardIntegrand m
  calc
    _ = (d ^ m)⁻¹ * ∫⁻ A, standardIntegrand m (S * A) ∂OMA.S_mo_136801.matrixVolume k k := by
      simp_rw [he]
      exact lintegral_const_mul _ (hstd.comp hs)
    _ = (d ^ m)⁻¹ * (d ^ k)⁻¹ * ∫⁻ A, standardIntegrand m A ∂OMA.S_mo_136801.matrixVolume k k := by
      rw [← lintegral_map hstd hs, map_left_volume k k S hnS, lintegral_smul_measure]
      have hcoe : ENNReal.ofReal (Complex.normSq S.det ^ k)⁻¹ = (d ^ k)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (pow_pos (Complex.normSq_pos.mpr hnS) _),
          ENNReal.ofReal_pow (Complex.normSq_nonneg _), hd']
      rw [hcoe, mul_assoc, smul_eq_mul]
    _ = _ := by rw [ENNReal.inv_pow, ENNReal.inv_pow, mul_comm (d⁻¹ ^ m), ← pow_add]

end

end GrassmannProfile


namespace OMA.R_mo_136801_R1

open OMA.S_mo_136801 GrassmannProfile GrassmannGram
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped Matrix ENNReal

private noncomputable def normalizer (k m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹

private noncomputable def shape {k m : ℕ} (Z : ComplexMatrix m k) : ℝ≥0∞ :=
  (ENNReal.ofReal (gramDet Z))⁻¹ ^ (k + m)

private lemma gram_positive {k m : ℕ} (Z : ComplexMatrix m k) : 0 < gramDet Z := by
  obtain ⟨S, hs, hd, _⟩ := gram_factor Z
  change 0 < (gram Z).det.re
  rw [hd]
  exact Complex.normSq_pos.mpr hs

private lemma shape_ne_zero {k m : ℕ} (Z : ComplexMatrix m k) : shape Z ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

private noncomputable def moment (k m : ℕ) : ℝ≥0∞ :=
  normalizer k m * ∫⁻ A, standardIntegrand m A ∂matrixVolume k k

noncomputable section
open GrassmannChart
private abbrev Arr (m k : ℕ) := Fin m → Fin k → ℂ

private lemma regular (k : ℕ) : ∀ᵐ A : Arr k k, Matrix.det A ≠ 0 := by
  let d : ℂ → Arr k k := fun t => Matrix.scalar _ t
  have cd : Continuous d := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [d, Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> fun_prop
  have hm : MeasurableSet {p : Arr k k × ℂ | Matrix.det (p.1 + d p.2) ≠ 0} :=
    (isOpen_ne_fun (continuous_fst.add (cd.comp continuous_snd)).matrix_det
      continuous_const).measurableSet
  have h : ∀ᵐ A : Arr k k, ∀ᵐ t : ℂ, Matrix.det (A + d t) ≠ 0 := by
    refine Filter.Eventually.of_forall fun A => ?_
    have hf := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (Matrix.of (-A))).ne_zero
    have ha : ∀ᵐ t : ℂ, ¬(Matrix.of (-A)).charpoly.IsRoot t := by
      rw [ae_iff]
      simpa using hf.measure_zero volume
    filter_upwards [ha] with t ht
    rw [add_comm]
    simp [Polynomial.IsRoot, Matrix.eval_charpoly, sub_eq_add_neg] at ht
    exact ht
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := fun A t => Matrix.det (A + d t) ≠ 0) hm).mp h).exists
  have mp := measurePreserving_add_right (volume : Measure (Arr k k)) (d t)
  rw [← mp.map_eq]
  have hs : MeasurableSet {A : Arr k k | Matrix.det A ≠ 0} :=
    (isOpen_ne_fun (continuous_id (X := Arr k k)).matrix_det continuous_const).measurableSet
  exact (ae_map_iff mp.measurable.aemeasurable hs).mpr ht

private lemma gauss (m k : ℕ) :
    (∫ A : Arr m k, Real.exp (-OMA.S_mo_136801.energy A)) = Real.pi ^ (k*m) := by
  let f := fun z : ℂ => Real.exp (-Complex.normSq z)
  have hf : (∫ z, f z) = Real.pi := by
    simpa [f, Complex.normSq_eq_norm_sq, Complex.finrank_real_complex] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 1) zero_lt_one
  let g := fun x : Fin k → ℂ => ∏ i, f (x i)
  have hg : (∫ x, g x) = Real.pi ^ k := by
    rw [show (∫ x, g x) = _ from integral_fintype_prod_volume_eq_pow (ι := Fin k) f, hf,
      Fintype.card_fin]
  have he (A : Arr m k) : Real.exp (-OMA.S_mo_136801.energy A) = ∏ i, g (A i) := by
    simp [OMA.S_mo_136801.energy, ← Finset.sum_neg_distrib, Real.exp_sum, g, f]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_pow g, hg, Fintype.card_fin, pow_mul]


private def rightMul {k : ℕ} (m : ℕ) (A : ComplexMatrix k k) :
    ComplexMatrix m k →ₗ[ℂ] ComplexMatrix m k where
  toFun Z := Z * A
  map_add' X Y := Matrix.add_mul X Y A
  map_smul' c X := Matrix.smul_mul c X A

private lemma rightChange {k m : ℕ} (A : ComplexMatrix k k) (h : A.det ≠ 0) :
    Measure.map (fun Z : Arr m k => fun i j => (Matrix.of Z * A) i j) volume =
      ENNReal.ofReal (Complex.normSq A.det ^ m)⁻¹ • volume := by
  let e := Matrix.transposeLinearEquiv (Fin m) (Fin k) ℂ ℂ
  have he : e.toLinearMap ∘ₗ rightMul m A ∘ₗ e.symm.toLinearMap = left k m Aᵀ := by
    apply LinearMap.ext
    intro Z
    change (Zᵀ * A)ᵀ = Aᵀ * Z
    rw [transpose_mul, transpose_transpose]
  let f : Arr m k →ₗ[ℝ] Arr m k := (rightMul m A).restrictScalars ℝ
  have hd : f.det = Complex.normSq A.det ^ m := by
    change ((rightMul m A).restrictScalars ℝ).det = _
    rw [LinearMap.det_restrictScalars, ← LinearMap.det_conj (rightMul m A) e,
      he, left_det, det_transpose, Algebra.norm_complex_apply, map_pow]
  have hp := pow_pos (Complex.normSq_pos.mpr h) m
  let _ : IsAddHaarMeasure (volume : Measure (Arr m k)) := GrassmannChart.matrixVolumeHaar m k
  have eq := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Arr m k))
    (f := f) (by rw [hd]; exact hp.ne')
  rw [hd, abs_of_nonneg (inv_nonneg.mpr hp.le)] at eq
  exact eq

private def prodM {k m : ℕ} (p : Arr m k × Arr k k) : Arr m k :=
  Matrix.of p.1 * Matrix.of p.2
private def invM {k : ℕ} (A : Arr k k) : Arr k k := ((Matrix.of A)⁻¹ : ComplexMatrix k k)
private def chart {k m : ℕ} (p : Arr k k × Arr m k) : Arr m k := prodM (p.2, invM p.1)
private lemma prodCont (m k : ℕ) : Continuous (@prodM k m) :=
  (continuous_fst (X := Arr m k) (Y := Arr k k)).matrix_mul continuous_snd
private lemma chartMeas (k m : ℕ) : Measurable (@chart k m) := by
  have hi : Measurable (@invM k) := by
    have e : @invM k = fun A : Arr k k => (Matrix.det A)⁻¹ •
        (fun i j => (Matrix.adjugate A) i j) := by
      funext A
      have e := Matrix.inv_def (Matrix.of A)
      rw [Ring.inverse_eq_inv] at e
      exact e
    rw [e]
    have ha : Continuous (fun A : Arr k k => fun i j => Matrix.adjugate A i j) :=
      continuous_id.matrix_adjugate
    exact (continuous_id (X := Arr k k)).matrix_det.measurable.inv.smul ha.measurable
  exact (prodCont m k).measurable.comp (measurable_snd.prodMk (hi.comp measurable_fst))

private abbrev mu (k m : ℕ) := (volume : Measure (Arr k k)).prod (volume : Measure (Arr m k))
private def dens {k m : ℕ} (p : Arr k k × Arr m k) :=
  Real.exp (-(OMA.S_mo_136801.energy p.1 + OMA.S_mo_136801.energy p.2)) / Real.pi ^ (k*(k+m))
private lemma law (k m : ℕ) :
    haarChart k m = Measure.map (@chart k m)
      ((mu k m).withDensity (fun p => ENNReal.ofReal (dens p))) := by
  have h : ∀ᵐ p ∂(mu k m), Matrix.det p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (regular k)
  have he := (withDensity_absolutelyContinuous (mu k m)
    (fun p => ENNReal.ofReal (dens p))).ae_le h
  have hr := Measure.restrict_eq_self_of_ae_mem (μ := (mu k m).withDensity (fun p => ENNReal.ofReal (dens p))) (s := {p : Arr k k × Arr m k | Matrix.det p.1 ≠ 0}) he
  exact congrArg (Measure.map (@chart k m)) hr

private lemma prob (k m : ℕ) : IsProbabilityMeasure (haarChart k m) := by
  have hi : (∫ p, dens p ∂mu k m) = 1 := by
    unfold dens mu
    simp_rw [neg_add, Real.exp_add]
    rw [integral_div, integral_prod_mul
      (fun A : Arr k k => Real.exp (-OMA.S_mo_136801.energy A))
      (fun A : Arr m k => Real.exp (-OMA.S_mo_136801.energy A)),
      gauss, gauss, ← pow_add, ← Nat.mul_add, div_self (by positivity)]
  have hint : Integrable dens (mu k m) := by
    by_contra hn
    exact one_ne_zero (hi.symm.trans (integral_undef hn))
  have hn : 0 ≤ᵐ[mu k m] dens := Filter.Eventually.of_forall fun p => by
    change 0 ≤ dens p
    unfold dens
    positivity
  constructor
  have he : (Measure.map (@chart k m) ((mu k m).withDensity
      (fun p => ENNReal.ofReal (dens p)))) univ = 1 := by
    rw [Measure.map_apply (chartMeas k m) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hn, hi, ENNReal.ofReal_one]
  rw [law]
  exact he

private def weight {k m : ℕ} (p : Arr k k × Arr m k) :=
  ENNReal.ofReal (Real.exp (-(OMA.S_mo_136801.energy p.1 + OMA.S_mo_136801.energy p.2)))

private lemma weightMeas (k m : ℕ) : Measurable (@weight k m) := by
  have he (r : ℕ) : Continuous (fun A : Arr r k => OMA.S_mo_136801.energy A) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))
  exact (Real.continuous_exp.comp (((he k).comp continuous_fst).add
    ((he m).comp continuous_snd)).neg).measurable.ennreal_ofReal

private lemma slice {k m : ℕ} (A : Arr k k) (ha : Matrix.det A ≠ 0)
    (D : Set (Arr m k)) (hD : MeasurableSet D) :
    (∫⁻ B : Arr m k, (chart ⁻¹' D).indicator weight (A,B)) =
      ∫⁻ Z in D, chartIntegrand Z A := by
  let F := fun B : Arr m k => (chart ⁻¹' D).indicator weight (A,B)
  let T := fun Z : Arr m k => prodM (Z,A)
  let J := ENNReal.ofReal (Complex.normSq (Matrix.det A)) ^ m
  have fM : Measurable F := ((weightMeas k m).indicator ((chartMeas k m) hD)).comp
    (measurable_const.prodMk measurable_id)
  have tM : Measurable T := (prodCont m k).measurable.comp
    (measurable_id.prodMk measurable_const)
  have ht : Measure.map T volume = J⁻¹ • volume := by
    have e := rightChange (m := m) (Matrix.of A) ha
    have ha : (Matrix.of A).det ≠ 0 := ha
    rw [ENNReal.ofReal_inv_of_pos (pow_pos (Complex.normSq_pos.mpr ha) _),
      ENNReal.ofReal_pow (Complex.normSq_nonneg _)] at e
    exact e
  have hn : J ≠ 0 := pow_ne_zero m (ENNReal.ofReal_pos.mpr (Complex.normSq_pos.mpr ha)).ne'
  have hf : J ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hc (Z : Arr m k) : chart (A, T Z) = Z := by
    change Matrix.of Z * Matrix.of A * (Matrix.of A)⁻¹ = Matrix.of Z
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (Matrix.of A) (isUnit_iff_ne_zero.mpr ha), Matrix.mul_one]
  calc
    _ = J * ∫⁻ Z, F (T Z) := by
      rw [← lintegral_map fM tM, ht, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hn hf, one_mul]
    _ = _ := by
      rw [← lintegral_const_mul' _ _ hf, ← lintegral_indicator hD]
      apply lintegral_congr
      intro Z
      by_cases hz : Z ∈ D
      · rw [show F (T Z) = weight (A, T Z) from indicator_of_mem
          (show (A, T Z) ∈ chart ⁻¹' D by rw [mem_preimage, hc]; exact hz) _, indicator_of_mem hz]
        rfl
      · rw [show F (T Z) = 0 from indicator_of_notMem
          (show (A, T Z) ∉ chart ⁻¹' D by rw [mem_preimage, hc]; exact hz) _, indicator_of_notMem hz,
          mul_zero]

private lemma formula (k m : ℕ) (D : Set (Arr m k)) (hD : MeasurableSet D) :
    Measure.map (@chart k m) ((mu k m).withDensity (fun p => ENNReal.ofReal (dens p))) D =
      normalizer k m * ∫⁻ Z in D, ∫⁻ A : Arr k k, chartIntegrand Z A := by
  have hw := (weightMeas k m).indicator ((chartMeas k m) hD)
  have he (p : Arr k k × Arr m k) : ENNReal.ofReal (dens p) = normalizer k m * weight p := by
    unfold dens normalizer weight
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  rw [Measure.map_apply (chartMeas k m) hD, withDensity_apply _ ((chartMeas k m) hD)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (show normalizer k m ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_indicator ((chartMeas k m) hD), lintegral_prod _ hw.aemeasurable]
  congr 1
  have hm : Measurable (fun p : Arr k k × Arr m k => chartIntegrand p.2 p.1) := by
    have hd := (continuous_id (X := Arr k k)).matrix_det
    have h1 : Measurable (fun p : Arr k k × Arr m k => ENNReal.ofReal (Complex.normSq (Matrix.det p.1)) ^ m) :=
      (Complex.continuous_normSq.comp (hd.comp continuous_fst)).measurable.ennreal_ofReal.pow_const m
    have h2 : Measurable (fun p : Arr k k × Arr m k => weight (p.1, prodM (p.2,p.1))) :=
      (weightMeas k m).comp (measurable_fst.prodMk ((prodCont m k).measurable.comp measurable_swap))
    exact h1.mul h2
  calc
    _ = ∫⁻ A : Arr k k, ∫⁻ Z in D, chartIntegrand Z A := by
      apply lintegral_congr_ae
      filter_upwards [regular k] with A ha
      exact slice A ha D hD
    _ = _ := lintegral_lintegral_swap (f := fun (A : Arr k k) (Z : Arr m k) => chartIntegrand Z A) hm.aemeasurable
end
end OMA.R_mo_136801_R1

open OMA.S_mo_136801 OMA.R_mo_136801_R1 GrassmannProfile GrassmannGram
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped Matrix ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_136801.main := by
  intro k m hk hm
  have hp := prob k m
  have hd : haarChart k m = (matrixVolume m k).withDensity
      (fun Z => moment k m * shape Z) := by
    apply Measure.ext
    intro D hD
    have he := formula k m D hD
    rw [law]
    change _ = normalizer k m *
      ∫⁻ Z in D, (∫⁻ A, chartIntegrand Z A ∂matrixVolume k k) ∂matrixVolume m k at he
    have hn : normalizer k m ≠ ∞ := ENNReal.ofReal_ne_top
    refine he.trans ?_
    rw [withDensity_apply _ hD, ← lintegral_const_mul' _ _ hn]
    apply lintegral_congr
    intro Z
    rw [profile_scale]
    change _ = normalizer k m * (∫⁻ A, standardIntegrand m A ∂matrixVolume k k) *
      (ENNReal.ofReal (gram Z).det.re)⁻¹ ^ (k+m)
    ac_rfl
  have hzero : moment k m ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure (ComplexMatrix m k) => μ univ) hd
    simp [hz, hp.measure_univ] at h
  have hμ : matrixVolume m k univ ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure (ComplexMatrix m k) => μ univ) hd
    simp [measure_univ_eq_zero.mp hz, hp.measure_univ] at h
  have htop : moment k m ≠ ∞ := by
    intro ht
    have he := congrArg (fun μ : Measure (ComplexMatrix m k) => μ univ) hd
    change haarChart k m univ = (matrixVolume m k).withDensity
      (fun Z => moment k m * shape Z) univ at he
    rw [hp.measure_univ, withDensity_apply _ MeasurableSet.univ, restrict_univ] at he
    simp only [ht, ENNReal.top_mul (shape_ne_zero _), lintegral_const,
      ENNReal.top_mul hμ] at he
    exact ENNReal.one_ne_top he
  refine ⟨(moment k m).toReal, ENNReal.toReal_pos hzero htop, hp, ?_⟩
  rw [hd]
  congr 1
  funext Z
  rw [ENNReal.ofReal_div_of_pos (pow_pos (gram_positive Z) _), ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_pow (gram_positive Z).le, div_eq_mul_inv, ENNReal.inv_pow]
  rfl

