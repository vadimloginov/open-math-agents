import OMAStatements.S_mo_245543
import Mathlib
-- ID: mo-245543
-- UTC: 2026-12-25T22:05:40Z
-- SHA: 9ec0e1883c9abfded37cff55df65a64ae24d42fc
-- Model: unknown
-- Reality holds for every Grassmann projection. Constructing a closed,
-- strictly positive representative of type (p,p) still remains.
open OMA.S_mo_245543 Matrix
open scoped ComplexConjugate

variable {n N r : ℕ} {X : Type} [TopologicalSpace X]
  {A : Atlas n X} {G : Frames r X} {P : X → Mat N}

theorem OMA.partial_1 (h : Projection A G P) (a : X) (u v : E n) :
    (curvature A P a u v).IsHermitian := by
  obtain ⟨_,_,_,_,hp⟩ := h
  let D := fun w : E n => Matrix.of fun i j =>
    fderiv ℝ (fun z => P ((A a).symm z) i j) (A a a) w
  have hd (w : E n) : (D w)ᴴ = D w := by
    ext i j
    have e : (fun z => P ((A a).symm z) i j) =
        (fun z => star (P ((A a).symm z) j i)) := by
      funext z
      exact (congrArg (fun M : Mat N => M i j) (hp ((A a).symm z)).1.eq).symm
    simp only [D, conjTranspose_apply, of_apply]
    rw [e, fderiv_star]
    rfl
  change ((Complex.I / (2 * Real.pi : ℂ)) •
    (P a * (D u * D v - D v * D u) * P a))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hd, hd, (hp a).1.eq]
  rw [Complex.star_def, map_div₀, Complex.conj_I, map_mul, map_ofNat,
    Complex.conj_ofReal, neg_div, neg_smul, ← neg_sub (D u * D v) (D v * D u),
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, ← Matrix.mul_assoc]
  rfl

theorem OMA.partial_2 (p : ℕ) (B : Mat N) (hb : B.IsHermitian) :
    conj (chernPolynomial p B) = chernPolynomial p B := by
  let K : Matrix (Fin N) (Fin N) (PowerSeries ℂ) :=
    1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X)
  let φ := PowerSeries.map (starRingEnd ℂ)
  have he : φ.mapMatrix K = Kᵀ := by
    unfold K
    rw [map_add, map_one, transpose_add, transpose_one]
    congr 1
    ext i j : 1
    change φ (PowerSeries.C (B i j) * PowerSeries.X) =
      PowerSeries.C (B j i) * PowerSeries.X
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_X]
    have hij : star (B i j) = B j i := congrArg (fun M : Mat N => M j i) hb.eq
    rw [show starRingEnd ℂ (B i j) = B j i from hij]
  change starRingEnd ℂ (PowerSeries.coeff p K.det) = PowerSeries.coeff p K.det
  rw [← PowerSeries.coeff_map, φ.map_det, he, det_transpose]

theorem OMA.partial_3 (h : Projection A G P) (p : ℕ) (a : X) (v : Fin (2*p) → E n) :
    (chernForm A P p a v).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold chernForm
  simp only [map_div₀, map_pow, map_ofNat, map_natCast, map_sum, map_mul,
    map_intCast, map_neg, map_one]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  apply OMA.partial_2
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (OMA.partial_1 h a _ _).eq
