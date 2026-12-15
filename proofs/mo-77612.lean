import OMAStatements.S_mo_77612
import Mathlib

-- Problem: mo-77612
-- Upstream: https://mathoverflow.net/questions/77612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_77612 Matrix
namespace OMA.Aux_mo_77612
variable {K : Type} [Field K] {n : ℕ} {r : Fin (n+1) → ℕ}
abbrev I (r : Fin (n+1) → ℕ) (a : ℕ) := {p : TotalIdx r // p.1.val % 2 = a}
abbrev M (r : Fin (n+1) → ℕ) (K : Type) := Matrix (TotalIdx r) (TotalIdx r) K
def cut (a b : ℕ) (A : M r K) : Matrix (I r a) (I r b) K :=
  A.submatrix Subtype.val Subtype.val

lemma cm (a b c : ℕ) (A B : M r K)
    (h : ∀ i : I r a, ∀ j : I r c, ∀ k : TotalIdx r, k.1.val % 2 ≠ b →
      A i.val k * B k j.val = 0) :
    cut a b A * cut b c B = cut a c (A * B) := by
  ext i j
  simp only [cut, mul_apply, submatrix_apply]
  let s := Finset.univ.filter (fun k : TotalIdx r => k.1.val % 2 = b)
  refine (Finset.sum_subtype (p := fun k : TotalIdx r => k.1.val % 2 = b)
    s (by simp [s]) (fun k => A i.val k * B k j.val)).symm.trans ?_
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h i j k (by simpa [s] using hk)

lemma co (a : ℕ) : cut a a (1 : M r K) = 1 :=
  submatrix_one _ Subtype.val_injective

variable (C : FramedComplex K r) (S T : StrictContraction C)
lemma flipmul (a b : ℕ) (hab : a+b = 1) :
    cut a b (C.d + S.s) * cut b a (C.d + S.s) = 1 := by
  rw [cm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, C.d_sq, S.s_sq,
    zero_add, add_zero, S.homotopy, co]
  intro i j k hk
  have hi := i.property
  rw [Matrix.add_apply, C.deg_d _ _ (by omega), S.deg_s _ _ (by omega), zero_add, zero_mul]

lemma bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β K) (B : Matrix β α K) (h : A * B = 1) :
    Fintype.card α ≤ Fintype.card β := by
  have t := (rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [h, rank_one] at t

lemma nz (e : EvenIdx r ≃ OddIdx r) : torsion e C S ≠ 0 := by
  have h : oddToEven C S * evenToOdd C S = 1 := flipmul C S 0 1 rfl
  have t := submatrix_mul_equiv (oddToEven C S) (evenToOdd C S) id e id
  rw [h, submatrix_one _ Function.injective_id] at t
  have u := congrArg Matrix.det t
  rw [det_mul, det_one] at u
  exact left_ne_zero_of_mul_eq_one u

def graded (A : M r K) := ∀ i j : TotalIdx r, i.1 ≠ j.1 → A i j = 0

lemma gl (a c : ℕ) {A : M r K} (ha : graded A) (B : M r K) :
    cut a a A * cut a c B = cut a c (A * B) := by
  apply cm
  intro i j k hk
  rw [ha _ _ (fun h => hk (h ▸ i.property)), zero_mul]

lemma gr (a c : ℕ) (A : M r K) {B : M r K} (hb : graded B) :
    cut a c A * cut c c B = cut a c (A * B) := by
  apply cm
  intro i j k hk
  rw [hb _ _ (fun h => hk (h.symm ▸ j.property)), mul_zero]

lemma transport (e : EvenIdx r ≃ OddIdx r) (A B : M r K)
    (C' : FramedComplex K r) (S' : StrictContraction C')
    (h : cut 0 0 A * oddToEven C S = oddToEven C' S' * cut 1 1 B) :
    (cut 0 0 A).det * torsion e C S = torsion e C' S' * (cut 1 1 B).det := by
  unfold torsion
  rw [← det_mul, ← det_submatrix_equiv_self e (cut 1 1 B), ← det_mul,
    submatrix_mul_equiv, ← h]
  rfl

lemma sdg : graded (S.s * C.d) := by
  intro i j h
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases t : i.1.val = k.1.val + 1
  · rw [C.deg_d _ _ (by omega), mul_zero]
  · rw [S.deg_s _ _ t, zero_mul]

lemma dsd : C.d * S.s * C.d = C.d := by
  rw [eq_sub_of_add_eq S.homotopy, Matrix.sub_mul, Matrix.mul_assoc, C.d_sq,
    Matrix.mul_zero, sub_zero, Matrix.one_mul]

def U := C.d * S.s + T.s * C.d

lemma ug : graded (U C S T) := by
  intro i j h
  unfold U
  rw [eq_sub_of_add_eq S.homotopy, Matrix.add_apply, Matrix.sub_apply,
    sdg C S i j h, sdg C T i j h, Matrix.one_apply_ne (fun t => h (congrArg Sigma.fst t)),
    sub_zero, add_zero]

lemma ud (a : ℕ) : (cut a a (U C S T)).det = 1 := by
  let P := cut a a (S.s * C.d)
  let Q := cut a a (T.s * C.d)
  have f (V W : StrictContraction C) :
      cut a a (V.s * C.d) * cut a a (W.s * C.d) = cut a a (V.s * C.d) := by
    rw [gl _ _ (sdg C V), Matrix.mul_assoc, ← Matrix.mul_assoc C.d, dsd]
  have h : cut a a (U C S T) = 1 + (Q - P) := by
    unfold U
    rw [eq_sub_of_add_eq S.homotopy, sub_add_eq_add_sub, add_sub_assoc]
    change cut a a (1 : M r K) + (Q - P) = _
    rw [co]
  have l : (Q - P) * P = Q - P := by rw [Matrix.sub_mul, f T S, f S S]
  have m : P * (Q - P) = 0 := by rw [Matrix.mul_sub, f S T, f S S, sub_self]
  rw [h, ← l, det_one_add_mul_comm, m, add_zero, det_one]

lemma indep (e : EvenIdx r ≃ OddIdx r) : torsion e C S = torsion e C T := by
  have t : U C S T * (C.d + S.s) = (C.d + T.s) * U C S T := by
    unfold U
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, C.d_sq, S.s_sq,
      Matrix.mul_zero, add_zero, zero_add]
    rw [← Matrix.mul_assoc C.d S.s, dsd, ← Matrix.mul_assoc C.d T.s, dsd]
    rw [← Matrix.mul_assoc C.d C.d, ← Matrix.mul_assoc T.s T.s, C.d_sq, T.s_sq,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero, add_comm]
  have h := transport C S e (U C S T) (U C S T) C T (by
    change cut 0 0 _ * cut 0 1 (C.d + S.s) = cut 0 1 (C.d + T.s) * cut 1 1 _
    rw [gl _ _ (ug C S T), gr _ _ _ (ug C S T), t])
  simpa only [ud, one_mul, mul_one] using h

variable (g v : ∀ k, Matrix (Fin (r k)) (Fin (r k)) K)
lemma bg : graded (blockDiagMatrix g) := by
  intro i j h
  simp [blockDiagMatrix, h]

abbrev D (n a : ℕ) := {k : Fin (n+1) // k.val % 2 = a}
def deg (a : ℕ) (i : I r a) : D n a := ⟨i.val.1,i.property⟩
def fiber (r : Fin (n+1) → ℕ) (a : ℕ) (k : D n a) :
    Fin (r k.val) ≃ {i : I r a // deg a i = k} where
  toFun j := ⟨⟨⟨k.val,j⟩, k.property⟩, rfl⟩
  invFun i := Fin.cast (congrArg r (congrArg Subtype.val i.property)) i.val.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, rfl⟩
    rfl

lemma bd (a : ℕ) :
    (cut a a (blockDiagMatrix g)).det = ∏ k : D n a, (g k.val).det := by
  have h : (cut a a (blockDiagMatrix g)).BlockTriangular (deg a) := by
    intro i j hij
    apply bg
    intro h
    exact (ne_of_lt hij) (Subtype.ext h.symm)
  rw [h.det_fintype]
  apply Finset.prod_congr rfl
  intro k _
  rw [← det_submatrix_equiv_self (fiber r a k)]
  congr 1
  ext i j
  change blockDiagMatrix g ⟨k.val,i⟩ ⟨k.val,j⟩ = _
  simp [blockDiagMatrix]

lemma gauge (e : EvenIdx r ≃ OddIdx r) (hv : ∀ k, v k * g k = 1)
    (C' : FramedComplex K r) (S' : StrictContraction C')
    (hd : C'.d = blockDiagMatrix g * C.d * blockDiagMatrix v)
    (hs : S'.s = blockDiagMatrix g * S.s * blockDiagMatrix v) :
    torsion e C' S' = (∏ k : EvenDeg n, (g k.val).det) *
      (∏ k : OddDeg n, (g k.val).det)⁻¹ * torsion e C S := by
  have h : oddToEven C' S' =
      cut 0 0 (blockDiagMatrix g) * oddToEven C S * cut 1 1 (blockDiagMatrix v) := by
    change cut 0 1 (C'.d + S'.s) = _ * cut 0 1 (C.d + S.s) * _
    rw [gl _ _ (bg g), gr _ _ _ (bg v), hd, hs, Matrix.mul_add, Matrix.add_mul]
  have hi (k : Fin (n+1)) : (v k).det = (g k).det⁻¹ := by
    have t : (v k).det * (g k).det = 1 := by rw [← det_mul, hv, det_one]
    rw [← one_mul ((g k).det⁻¹), ← t, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one t), mul_one]
  unfold torsion
  rw [h, submatrix_mul _ _ id e e e.bijective, det_mul, det_submatrix_equiv_self,
    submatrix_mul _ _ id id e Function.bijective_id, det_mul]
  change (cut 0 0 (blockDiagMatrix g)).det * torsion e C S *
    (cut 1 1 (blockDiagMatrix v)).det = _
  rw [bd, bd, mul_right_comm]
  simp only [hi, Finset.prod_inv_distrib]
  rfl

abbrev ranks : Fin 3 → ℕ := ![1,2,1]
def ix : Fin 4 ≃ TotalIdx ranks where
  toFun := ![⟨0,⟨0,by decide⟩⟩,⟨1,⟨0,by decide⟩⟩,⟨1,⟨1,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩]
  invFun p := if p.1 = 0 then 0 else if p.1 = 2 then 3 else if p.2.val = 0 then 1 else 2
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def ev : Fin 2 ≃ EvenIdx ranks where
  toFun := ![⟨ix 0,rfl⟩,⟨ix 3,rfl⟩]
  invFun p := if p.val.1 = 0 then 0 else 1
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def od : Fin 2 ≃ OddIdx ranks where
  toFun := ![⟨ix 1,rfl⟩,⟨ix 2,rfl⟩]
  invFun p := if p.val.2.val = 0 then 0 else 1
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

variable (t : {x : K // x ≠ 0})
def dm : Matrix (Fin 4) (Fin 4) K :=
  !![0,t.val,0,0; 0,0,0,0; 0,0,0,1; 0,0,0,0]
def sm : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,0,0; t.val⁻¹,0,0,0; 0,0,0,0; 0,0,1,0]

lemma dsq : dm t * dm t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_succ, dm]

lemma ssq : sm t * sm t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_succ, sm]

lemma dh : dm t * sm t + sm t * dm t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dm, sm, t.property]

def exampleC : FramedComplex K ranks where
  d := (dm t).submatrix ix.symm ix.symm
  deg_d := by
    intro p q
    obtain ⟨i,rfl⟩ := ix.surjective p
    obtain ⟨j,rfl⟩ := ix.surjective q
    simp only [submatrix_apply, Equiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun h => (h rfl).elim
  d_sq := by rw [submatrix_mul_equiv, dsq]; rfl

def exampleS : StrictContraction (exampleC t) where
  s := (sm t).submatrix ix.symm ix.symm
  deg_s := by
    intro p q
    obtain ⟨i,rfl⟩ := ix.surjective p
    obtain ⟨j,rfl⟩ := ix.surjective q
    simp only [submatrix_apply, Equiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun h => (h rfl).elim
  s_sq := by rw [submatrix_mul_equiv, ssq]; rfl
  homotopy := by
    change (dm t).submatrix ix.symm ix.symm * _ + _ * (dm t).submatrix ix.symm ix.symm = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    exact (congrArg (fun A => Matrix.submatrix A ix.symm ix.symm) (dh t)).trans
      (submatrix_one _ ix.symm.injective)

lemma exampleT : torsion (ev.symm.trans od) (exampleC t) (exampleS t) = t.val := by
  unfold torsion
  rw [← det_submatrix_equiv_self ev, det_fin_two]
  change (t.val + 0) * (0 + 1) - (0 + 0) * (0 + 0) = t.val
  simp

end OMA.Aux_mo_77612

open OMA.Aux_mo_77612

theorem OMA.solution : type_of% @OMA.S_mo_77612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n r C S
    have h : evenToOdd C S * oddToEven C S = 1 := flipmul C S 1 0 rfl
    have k : oddToEven C S * evenToOdd C S = 1 := flipmul C S 0 1 rfl
    exact ⟨h, k, le_antisymm (bound _ _ k) (bound _ _ h), nz C S⟩
  · intro K _ n r e C S T
    exact indep C S T e
  · intro K _ n r e C S g v _ hv
    exact gauge C S g v e hv
  · intro X _ K _ _ _ n r e C S hd hs
    refine ⟨?_, fun x => nz (C x) (S x) e⟩
    unfold torsion
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (hd i.val (e j).val).add (hs i.val (e j).val)
  · intro K _
    exact ⟨ev.symm.trans od, exampleC, exampleS, exampleT⟩
