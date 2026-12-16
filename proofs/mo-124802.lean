import OMAStatements.S_mo_124802
import Mathlib

-- Problem: mo-124802
-- Upstream: https://mathoverflow.net/questions/124802
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_124802
open Matrix MvPolynomial OMA.S_mo_124802
variable {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]

noncomputable def pencil (A : I → Matrix n n ℤ) (R : Type) [CommRing R] :=
  ∑ i, (MvPolynomial.X i : MvPolynomial I R) • (A i).map (Int.cast : ℤ → MvPolynomial I R)

lemma monoSq (A : I → Matrix n n ℤ) (P : MvPolynomial I ℚ)
    (h : P ^ 2 = (pencil A ℚ).det) (hp : ∀ d, 0 ≤ P.coeff d)
    (he : eval (fun _ => 1) P = 1) :
    ∃ d ∈ P.support, P ^ 2 = monomial (d+d) 1 := by
  classical
  have hint : P ^ 2 = MvPolynomial.map (Int.castRingHom ℚ) (pencil A ℤ).det := by
    rw [h, RingHom.map_det]
    congr 1
    unfold pencil
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    ext a b : 2
    simp [RingHom.mapMatrix_apply]
  have hn (m) : 0 ≤ coeff m (P^2) := by
    rw [sq, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hp _)
  have hs : ∑ m ∈ (P^2).support, coeff m (P^2) = 1 := by
    have hh : eval (fun _ => 1) (P^2) = 1 := by rw [map_pow, he, one_pow]
    simpa [eval_eq] using hh
  obtain ⟨d,hd⟩ : P.support.Nonempty := by
    by_contra hh
    rw [eval_eq, Finset.not_nonempty_iff_eq_empty.mp hh, Finset.sum_empty] at he
    contradiction
  refine ⟨d,hd,?_⟩
  have ht : 0 < coeff (d+d) (P^2) := by
    rw [sq, coeff_mul]
    apply Finset.sum_pos' (fun x _ => mul_nonneg (hp _) (hp _))
    exact ⟨(d,d), by simp, mul_pos (lt_of_le_of_ne (hp d) (Ne.symm (mem_support_iff.mp hd)))
      (lt_of_le_of_ne (hp d) (Ne.symm (mem_support_iff.mp hd)))⟩
  have hm := mem_support_iff.mpr ht.ne'
  have hl : 1 ≤ coeff (d+d) (P^2) := by
    rw [hint, coeff_map, Int.coe_castRingHom] at ht ⊢
    simp only [Int.cast_pos] at ht
    change (1 : ℚ) ≤ (↑(coeff (d+d) (pencil A ℤ).det) : ℚ)
    norm_cast
  rw [← Finset.add_sum_erase _ _ hm] at hs
  have hz := Finset.sum_nonneg (s := (P^2).support.erase (d+d)) (fun m _ => hn m)
  ext m
  rw [coeff_monomial]
  split
  next e => subst m; linarith
  next e =>
    by_contra hh
    have hu := Finset.single_le_sum (f := fun m => coeff m (P^2)) (fun m _ => hn m)
      (Finset.mem_erase.mpr ⟨Ne.symm e, mem_support_iff.mpr hh⟩)
    linarith [lt_of_le_of_ne (hn m) (Ne.symm hh)]

lemma cp (A : I → Matrix n n ℤ) (ha : ∑ i, A i = 1)
    (d : I →₀ ℕ) (h : (pencil A ℚ).det = monomial (d+d) 1) (i : I) :
    ((A i).map (Int.cast : ℤ → ℚ)).charpoly =
      Polynomial.X ^ (2 * (∑ j, d j) - 2 * d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2*d i) := by
  let x := (Polynomial.X : Polynomial ℚ)
  let f := eval₂Hom Polynomial.C (fun j => x - if j = i then 1 else 0)
  let B := fun j => (Int.castRingHom (Polynomial ℚ)).mapMatrix (A j)
  have hb : ∑ j, B j = 1 := by unfold B; rw [← map_sum, ha, map_one]
  have hm : f.mapMatrix (pencil A ℚ) = ((A i).map (Int.cast : ℤ → ℚ)).charmatrix := by
    unfold pencil
    rw [map_sum]
    calc
      _ = ∑ j, (x - if j = i then 1 else 0) • B j := by
        apply Finset.sum_congr rfl
        intro j _
        ext a b : 2
        simp only [B, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_intCast]
        simp [f]
      _ = _ := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hb, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [charmatrix, scalar_apply, smul_one_eq_diagonal]
        congr 1
  unfold Matrix.charpoly
  rw [← hm, ← RingHom.map_det, h]
  unfold f
  rw [eval₂Hom_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, if_true, ← two_mul]
  congr 1
  have he : 2 * (∑ j, d j) - 2 * d i = ∑ j ∈ Finset.univ.erase i, 2 * d j := by
    rw [← Finset.mul_sum, ← Finset.sum_erase_add _ d (Finset.mem_univ i)]
    omega
  rw [he, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j hj
  simp [x, (Finset.mem_erase.mp hj).1]

omit [DecidableEq n] in
lemma form (G A : Matrix n n ℚ) (hs : G*A = Aᵀ*G) (v : n → ℚ) :
    (A *ᵥ v) ⬝ᵥ G *ᵥ (A *ᵥ v) = v ⬝ᵥ G *ᵥ ((A*A) *ᵥ v) := by
  rw [← mulVec_mulVec v A A, mulVec_mulVec (A *ᵥ v) G A, hs, ← mulVec_mulVec,
    dotProduct_mulVec v Aᵀ, vecMul_transpose]

lemma kill (G B : Matrix n n ℚ) (hp : ∀ v : n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ G *ᵥ v)
    (hs : G*B = Bᵀ*G) (k : ℕ) (hk : B^k = 0) : B = 0 := by
  have ht (l : ℕ) : G*B^l = (B^l)ᵀ*G := by
    rw [transpose_pow]
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hs, ← mul_assoc, pow_succ]
  induction k with
  | zero => simpa using congrArg (B * ·) hk
  | succ k ih =>
    cases k with
    | zero => simpa using hk
    | succ k =>
      apply ih
      have hh : B^(k+1)*B^(k+1) = 0 := by
        rw [← pow_add, show k+1+(k+1) = k+1+1+k by omega, pow_add, hk, zero_mul]
      apply Matrix.mulVec_injective
      funext v
      rw [zero_mulVec]
      by_contra hv
      have hh' := hp _ hv
      rw [form G _ (ht _) v, hh, zero_mulVec, mulVec_zero, dotProduct_zero] at hh'
      exact lt_irrefl _ hh'

lemma idem (G A : Matrix n n ℚ) (hp : ∀ v : n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ G *ᵥ v)
    (hs : G*A = Aᵀ*G) (a b : ℕ)
    (hc : A.charpoly = Polynomial.X^a * (Polynomial.X-1)^b) : A*A = A := by
  have hh := A.aeval_self_charpoly
  rw [hc, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_X, map_one] at hh
  apply sub_eq_zero.mp
  apply kill G _ hp _ (a+b)
  · have hcmm : Commute A (A-1) := (Commute.refl A).sub_right (Commute.one_right A)
    rw [show A*A-A = A*(A-1) by rw [mul_sub, mul_one], hcmm.mul_pow, pow_add, add_comm a b, pow_add (A-1), mul_assoc, ← mul_assoc (A^b), (hcmm.pow_pow b b).eq, ← mul_assoc, ← mul_assoc, hh, zero_mul, zero_mul]
  · rw [mul_sub, transpose_sub, transpose_mul, sub_mul, ← mul_assoc, hs, mul_assoc]
    rw [hs, mul_assoc]

lemma orth (G : Matrix n n ℚ) (A : I → Matrix n n ℚ)
    (hp : ∀ v : n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ G *ᵥ v)
    (hs : ∀ i, G*A i = (A i)ᵀ*G) (ha : ∑ i, A i = 1)
    (hi : ∀ i, A i*A i = A i) (i j : I) (h : i ≠ j) : A j*A i = 0 := by
  apply Matrix.mulVec_injective
  funext u
  rw [← mulVec_mulVec, zero_mulVec]
  let v := A i *ᵥ u
  have hv : A i *ᵥ v = v := by unfold v; rw [mulVec_mulVec, hi]
  have hn (k) : 0 ≤ v ⬝ᵥ G *ᵥ (A k *ᵥ v) := by
    rw [← hi k, ← form G _ (hs k)]
    by_cases hz : A k *ᵥ v = 0
    · simp [hz]
    exact (hp _ hz).le
  have ht : ∑ k, v ⬝ᵥ G *ᵥ (A k *ᵥ v) = v ⬝ᵥ G *ᵥ v := by
    simp_rw [dotProduct_mulVec v G]
    rw [← dotProduct_sum, ← sum_mulVec, ha, one_mulVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hv] at ht
  have hl := Finset.single_le_sum (f := fun k => v ⬝ᵥ G *ᵥ (A k *ᵥ v))
    (fun k _ => hn k) (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩)
  by_contra hz
  have hx := hp (A j *ᵥ v) hz
  rw [form G _ (hs j), hi] at hx
  linarith

variable {p g r : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (D : PPAVDecomposition p g r X Y)

lemma total : ∑ i, D.endElem i = 1 := by
  apply Subtype.ext
  change D.EndSub.subtype (∑ i, D.endElem i) = D.EndSub.subtype 1
  rw [map_sum, map_one]
  ext x
  let ev : AddMonoid.End X →+ X := { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i, D.EndSub.subtype (D.endElem i)) = x
  rw [map_sum]
  change ∑ i, D.phiL.symm (D.phiN i x) = x
  rw [← map_sum, D.phi_sum, AddEquiv.symm_apply_apply]

lemma dual (hi : ∀ i, D.endElem i * D.endElem i = D.endElem i)
    (ho : ∀ i j, i ≠ j → D.endElem j * D.endElem i = 0) :
    Function.Bijective D.dualProdMap := by
  have recover (y : ∀ i, (D.phiN i).range) (j) :
      D.phiN j (D.phiL.symm (D.dualProdMap y)) = y j := by
    change D.phiN j (D.phiL.symm (∑ i, (y i : Y))) = _
    rw [map_sum, map_sum, Finset.sum_eq_single j]
    · obtain ⟨x,hx⟩ := (y j).property
      rw [← hx]
      apply D.phiL.symm.injective
      exact DFunLike.congr_fun (congrArg Subtype.val (hi j)) x
    · intro i _ hij
      obtain ⟨x,hx⟩ := (y i).property
      rw [← hx]
      apply D.phiL.symm.injective
      rw [map_zero]
      exact DFunLike.congr_fun (congrArg Subtype.val (ho i j hij)) x
    · simp
  constructor
  · intro y z hy
    funext j
    apply Subtype.ext
    rw [← recover y j, ← recover z j, hy]
  · intro y
    refine ⟨fun i => ⟨D.phiN i (D.phiL.symm y), _, rfl⟩, ?_⟩
    exact (D.phi_sum _).trans (D.phiL.apply_symm_apply y)

end OMA.Aux_mo_124802

open OMA.Aux_mo_124802 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_124802.main := by
  intro p g r X Y _ _ D
  let A := fun i => D.rho (D.endElem i)
  have ha : ∑ i, A i = 1 := by unfold A; rw [← map_sum, total, map_one]
  obtain ⟨d,hd,hm⟩ := monoSq A D.P D.riemann_roch D.P_nonneg D.P_eval_one
  have hc := cp A ha d (D.riemann_roch.symm.trans hm)
  rw [D.P_homog d hd] at hc
  let F : D.EndSub →+* Matrix (Fin (2*g)) (Fin (2*g)) ℚ :=
    (Int.castRingHom ℚ).mapMatrix.comp D.rho
  have hf : Function.Injective F :=
    (Matrix.map_injective (Int.cast_injective (α := ℚ))).comp D.rho_injective
  let B := fun i => F (D.endElem i)
  have hp : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.G *ᵥ v := by
    intro v hv
    simpa only [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using D.G_posdef v hv
  have hs : ∀ i, D.G * B i = (B i)ᵀ * D.G := D.E_rosati_symm
  have hb : ∑ i, B i = 1 := by unfold B; rw [← map_sum, total, map_one]
  have hi (i) : B i * B i = B i := idem D.G _ hp (hs i) _ _ (hc i)
  have he (i) : D.endElem i * D.endElem i = D.endElem i := by
    apply hf
    rw [map_mul]
    exact hi i
  have ho (i j) (h : i ≠ j) : D.endElem j * D.endElem i = 0 := by
    apply hf
    rw [map_mul, map_zero]
    exact orth D.G B hp hs hb hi i j h
  have hu := dual D he ho
  let e := fun i => QuotientAddGroup.quotientKerEquivRange (D.phiN i)
  let E := Equiv.piCongrRight fun i => (e i).toEquiv
  have hcomp (x) : D.dualProdMap (E (D.prodMap x)) = D.phiL x := D.phi_sum x
  refine ⟨?_, hu, ⟨e, fun _ _ => rfl, hcomp⟩, he, ho, ⟨d, D.P_homog d hd, hc⟩⟩
  constructor
  · intro x y h
    apply D.phiL.injective
    rw [← hcomp, ← hcomp, h]
  · intro y
    refine ⟨D.phiL.symm (D.dualProdMap (E y)), E.injective (hu.1 ?_)⟩
    rw [hcomp, AddEquiv.apply_symm_apply]
