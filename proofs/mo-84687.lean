import OMAStatements.S_mo_84687
import Mathlib
-- ID: mo-84687
-- UTC: 2026-12-22T17:30:33Z
-- SHA: 81f2a799d7e9478931d1b1ceb9f03f94bca30ee5
-- Model: GPT-6

open MeasureTheory OMA.S_mo_84687
theorem OMA.solution : type_of% @OMA.S_mo_84687.main := by
  intro m x y hx
  classical
  let d : UpperIdx m → Prop := fun p => p.val.1 = p.val.2
  let b : UpperIdx m → ℝ := fun p => if d p then 1/2 else 1
  have diag (f : UpperIdx m → ℝ) :
      ∑ p ∈ Finset.univ.filter d, f p = ∑ i : Fin m, f ⟨(i,i),le_rfl⟩ := by
    symm
    apply Finset.sum_bij' (fun i _ => (⟨(i,i),le_rfl⟩ : UpperIdx m))
      (fun p _ => p.val.1)
    · simp [d]
    · simp
    · simp
    · intro p hp
      exact Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hp).2)
    · simp
  have half (f : Fin m → Fin m → ℝ) (hf : ∀ i j, f i j = f j i) :
      ∑ p : UpperIdx m, b p * f p.val.1 p.val.2 =
        (1/2:ℝ) * ∑ i, ∑ j, f i j := by
    let g : Fin m × Fin m → ℝ := fun p =>
      (if p.1 = p.2 then 1/2 else 1) * f p.1 p.2
    let q : Fin m → Fin m → ℝ := fun i j => if i ≤ j then g (i,j) else 0
    have e : ∑ p : UpperIdx m, g p.val = ∑ i, ∑ j, q i j := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≤ p.2))
        (by simp) g, Finset.sum_filter, Fintype.sum_prod_type]
    change ∑ p : UpperIdx m, g p.val = _
    rw [e]
    have h : ∑ i, ∑ j, f i j = (∑ i, ∑ j, q i j) + ∑ j, ∑ i, q i j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with l|rfl|l
      · simp [q,g,l.le,l.ne,not_le.mpr l]
      · simp [q,g]; ring
      · simp [q,g,l.le,l.ne,not_le.mpr l,hf i j]
    rw [h, Finset.sum_comm (f := fun j i => q i j)]
    ring
  have cd : (Finset.univ.filter d).card = m := by
    simpa using diag (fun _ => (1:ℝ))
  have co : 2 * (Finset.univ.filter (fun p => ¬d p)).card = m * (m-1) := by
    have h := half (fun _ _ => 1) (by simp)
    simp only [b, mul_one, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, cd, nsmul_eq_mul, nsmul_eq_mul] at h
    rw [Nat.mul_sub, mul_one]
    have he : 2 * (Finset.univ.filter (fun p => ¬d p)).card + m = m*m := by
      exact_mod_cast (show (2:ℝ) * ((Finset.univ.filter (fun p => ¬d p)).card : ℝ) + m =
        (m:ℝ)*m by linarith)
    omega
  have w (a : UpperIdx m → ℝ) : weight 0 a =
      ∏ p, Real.exp (-(b p) * a p ^ 2) := by
    rw [← Real.exp_sum]
    have hh := half (fun i j => toSymm a i j * toSymm a j i) (fun _ _ => mul_comm _ _)
    unfold weight
    dsimp only
    rw [zero_mul, sub_zero, neg_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [← hh, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    rintro ⟨⟨i,j⟩,h⟩ _
    change i ≤ j at h
    rcases h.eq_or_lt with rfl|l
    · simp [toSymm, sq]
    · simp [toSymm,l.le,not_le.mpr l,sq]
  have z : Z m 0 = Real.rpow (2 * Real.pi) ((m : ℝ) / 2) *
        Real.rpow Real.pi ((m * (m - 1) : ℕ) / 4 : ℝ) := by
    unfold Z
    simp_rw [w]
    rw [integral_fintype_prod_volume_eq_prod (f := fun p t => Real.exp (-(b p) * t ^ 2))]
    simp_rw [integral_gaussian]
    have bb (p : UpperIdx m) : Real.sqrt (Real.pi / b p) =
        if d p then Real.sqrt (2*Real.pi) else Real.sqrt Real.pi := by
      unfold b
      split <;> congr 1 <;> ring
    simp_rw [bb]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, cd, ← co,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast (by positivity)]
    push_cast
    congr 2 <;> ring
  have zpos : 0 < Z m 0 := by rw [z]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos Real.pi_pos _)
  let s := Real.sqrt (1 + 2 * (m:ℝ) * x)
  have sp : 0 < s := by unfold s; positivity
  let c := 2*x/(s+1)
  have cs : 1 + (m:ℝ)*c = s := by
    have e : s^2 = 1+2*(m:ℝ)*x := Real.sq_sqrt (by positivity)
    unfold c
    field_simp
    linarith
  have cc : 2*c + (m:ℝ)*c^2 = 2*x := by
    have e : c*(s+1) = 2*x := div_mul_cancel₀ _ (by positivity)
    rw [← cs] at e
    linarith
  let v : UpperIdx m → ℝ := fun p => if d p then 1 else 0
  let u : UpperIdx m → ℝ := fun p => c * v p
  let M : Matrix (UpperIdx m) (UpperIdx m) ℝ :=
    1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v
  have det : M.det = s := by
    unfold M
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow, ← cs]
    congr 1
    unfold dotProduct
    have e (p : UpperIdx m) : v p * u p = if d p then c else 0 := by
      simp only [u,v]; split <;> simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_const, cd, nsmul_eq_mul]
  have trans (a : UpperIdx m → ℝ) :
      toSymm (Matrix.toLin' M a) = toSymm a + (c * (toSymm a).trace) • 1 := by
    have dot : v ⬝ᵥ a = (toSymm a).trace := by
      simp only [dotProduct,v,ite_mul,one_mul,zero_mul]
      rw [← Finset.sum_filter,diag]
      simp [Matrix.trace,toSymm]
    have act (p : UpperIdx m) : Matrix.toLin' M a p =
        a p + u p * (toSymm a).trace := by
      rw [Matrix.toLin'_apply]
      unfold M
      rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← dot]
      simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
    ext i j
    rcases lt_trichotomy i j with l|rfl|l
    · simp [toSymm,l.le,act,u,v,d,l.ne]
    · simp [toSymm,act,u,v,d]
    · simp [toSymm,not_le.mpr l,act,u,v,d,l.ne,Ne.symm l.ne]
  have changeW (a : UpperIdx m → ℝ) : weight x a = weight 0 (Matrix.toLin' M a) := by
    unfold weight
    dsimp only
    rw [trans]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, zero_mul, sub_zero]
    congr 1
    linear_combination ((toSymm a).trace ^ 2 / 2) * cc
  have nd : M.det ≠ 0 := det.symm ▸ sp.ne'
  have emb : MeasurableEmbedding (Matrix.toLin' M) :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurableEmbedding
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr
        (isUnit_iff_ne_zero.mpr nd)))
  have zx : Z m x = s⁻¹ * Z m 0 := by
    unfold Z
    simp_rw [changeW]
    rw [← emb.integral_map (weight 0), Real.map_matrix_volume_pi_eq_smul_volume_pi nd,
      integral_smul_measure, det, abs_of_pos (inv_pos.mpr sp), ENNReal.toReal_ofReal (by positivity)]
    rfl
  have xp : 0 < Z m x := by rw [zx]; positivity
  refine ⟨xp,z,?_,?_⟩
  · rw [zx,mul_div_cancel_right₀ _ zpos.ne']
  · have eq (a : UpperIdx m → ℝ) :
        Real.exp (-x * (toSymm a).trace ^ 2) * weight 0 a = weight x a := by
      unfold weight
      rw [← Real.exp_add]
      congr 1
      ring
    unfold Fm expDet
    simp_rw [mul_assoc, eq]
    field_simp

