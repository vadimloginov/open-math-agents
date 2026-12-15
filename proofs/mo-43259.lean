import OMAStatements.S_mo_43259
import Mathlib

-- Problem: mo-43259
-- Upstream: https://mathoverflow.net/questions/43259
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_43259
namespace OMA.Aux_mo_43259
variable {C : Cat} (T : Comonad C) (X : C.Obj)

lemma ff : ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
        C.comp (faceMap T m i X) (faceMap T (m + 1) j.succ X) =
          C.comp (faceMap T m j X) (faceMap T (m + 1) i.castSucc X) := by
  intro m i j h
  induction m with
  | zero =>
    fin_cases i; fin_cases j
    exact (T.eps_nat (T.eps X)).symm
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact (T.eps_nat (faceMap T (m+1) j X)).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih i j (Nat.le_of_succ_le_succ h))).trans (T.G.map_comp _ _))

lemma ss : ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
        C.comp (degenMap T (m + 1) j.succ X) (degenMap T m i X) =
          C.comp (degenMap T (m + 1) i.castSucc X) (degenMap T m j X) := by
  intro m i j h
  induction m with
  | zero =>
    fin_cases i; fin_cases j
    exact (T.coassoc X).symm
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>  
      cases j using Fin.cases with
      | zero => exact (T.coassoc _).symm
      | succ j => exact T.delta_nat (degenMap T m j X)
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih i j (Nat.le_of_succ_le_succ h))).trans (T.G.map_comp _ _))

lemma fs : ∀ (m : Nat) (j : Fin (m + 1)),
        C.comp (faceMap T (m + 1) j.castSucc X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) ∧
        C.comp (faceMap T (m + 1) j.succ X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) := by
  intro m j
  induction m with
  | zero =>
    fin_cases j
    exact ⟨T.left_counit X, T.right_counit X⟩
  | succ m ih =>
    cases j using Fin.cases with
    | zero => exact ⟨T.left_counit _, T.right_counit _⟩
    | succ j =>
      constructor
      · exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih j).1).trans (T.G.map_id _))
      · exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih j).2).trans (T.G.map_id _))
lemma fl : ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
        C.comp (faceMap T (m + 2) i.castSucc.castSucc X) (degenMap T (m + 1) j.succ X) =
          C.comp (degenMap T m j X) (faceMap T (m + 1) i.castSucc X) := by
  intro m i j h
  induction m with
  | zero =>
    fin_cases i; fin_cases j
    exact (T.eps_nat (T.delta X)).symm
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact (T.eps_nat (degenMap T (m+1) j X)).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih i j (Nat.le_of_succ_le_succ h))).trans (T.G.map_comp _ _))

lemma fr : ∀ (m : Nat) (i j : Fin (m + 1)), j.val ≤ i.val →
        C.comp (faceMap T (m + 2) i.succ.succ X) (degenMap T (m + 1) j.castSucc X) =
          C.comp (degenMap T m j X) (faceMap T (m + 1) i.succ X) := by
  intro m j i h
  induction m with
  | zero =>
    fin_cases i; fin_cases j
    exact T.delta_nat (T.eps X)
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact T.delta_nat (faceMap T (m+1) j X)
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih j i (Nat.le_of_succ_le_succ h))).trans (T.G.map_comp _ _))

instance (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩
instance (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma natural {Y : C.Obj} (f : C.Hom X Y) (m : ℕ) (i : Fin (m+1)) :
    C.comp (faceMap T m i Y) (iterMap T.G (m+1) f) =
    C.comp (iterMap T.G m f) (faceMap T m i X) := by
  induction m with
  | zero => fin_cases i; exact (T.eps_nat f).symm
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact (T.eps_nat (iterMap T.G (m+1) f)).symm
    | succ i =>
      exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih i)).trans (T.G.map_comp _ _))

lemma extra (m : ℕ) (i : Fin (m+1)) :
    C.comp (faceMap T (m+1) i.castSucc (T.G.obj X)) (extraDegen T (m+1) X) =
    C.comp (extraDegen T m X) (faceMap T m i (T.G.obj X)) := by
  induction m with
  | zero => fin_cases i; exact (T.eps_nat (T.delta X)).symm
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact (T.eps_nat (extraDegen T (m+1) X)).symm
    | succ i =>
      exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map (ih i)).trans (T.G.map_comp _ _))

lemma last (m : ℕ) :
    C.comp (faceMap T m (Fin.last m) (T.G.obj X)) (extraDegen T m X) =
    C.id (iterObj T.G m (T.G.obj X)) := by
  induction m with
  | zero => exact T.left_counit X
  | succ m ih =>
    exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map ih).trans (T.G.map_id _))

lemma cancelMatrix {B : Type} [AddCommGroup B] (n : ℕ) (a : Fin n → Fin (n+1) → B)
    (h : ∀ i j : Fin n, i.val ≤ j.val → a i j.succ = -a j i.castSucc) :
    ∑ i, ∑ j, a i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := ih (fun i j => a i.castSucc j.castSucc)
      (fun i j hij => h i.castSucc j.castSucc hij)
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin n, ∑ j, a i.castSucc j =
        (∑ j : Fin (n+1), a i.castSucc j.castSucc) + a i.castSucc (Fin.last (n+1))
        from fun i => Fin.sum_univ_castSucc _]
    rw [Finset.sum_add_distrib, e, zero_add, Fin.sum_univ_castSucc (fun j => a (Fin.last n) j),
      add_comm (∑ j : Fin (n+1), a (Fin.last n) j.castSucc), ← add_assoc,
      ← Fin.sum_univ_castSucc (fun i => a i (Fin.last (n+1))), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    exact (congrArg (· + a (Fin.last n) i.castSucc) (h i (Fin.last n) (Nat.le_of_lt_succ i.isLt))).trans (neg_add_cancel _)

variable {A B : AbGrp}
lemma sums {k : ℕ} (f : Fin k → A.Carrier) : abSum f = ∑ i, f i := by
  induction k with
  | zero => simp [abSum]; rfl
  | succ k ih => rw [abSum, ih, Fin.sum_univ_castSucc]; rfl

def hom (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

lemma alt (i : ℕ) (x : A.Carrier) :
    altSign i x = (-1 : ℤ)^i • x := by
  unfold altSign
  split
  next h =>
    obtain ⟨k, rfl⟩ := Nat.even_iff.mpr h
    rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  next h =>
    have e : i = 2 * (i/2) + 1 := by omega
    rw [e, pow_succ, pow_mul]
    change -x = _
    simp

lemma mapped {k : ℕ} (f : AbHom A B) (a : Fin k → A.Carrier) :
    f.toFun (∑ i, a i) = ∑ i, f.toFun (a i) := map_sum (hom f) _ _
lemma scaled (f : AbHom A B) (r : ℤ) (x : A.Carrier) :
    f.toFun (r • x) = r • f.toFun x := map_zsmul (hom f) _ _

variable (E : ContraAbFunctor C)
lemma contraction (m : ℕ) (x : (E.obj (iterObj T.G (m+1) (T.G.obj X))).Carrier) :
    contractingHomotopy T E X m (cochainDiff T E (T.G.obj X) m x) +
      (∑ i : Fin (m+1), (-1 : ℤ)^i.val •
        (E.map (faceMap T m i (T.G.obj X))).toFun
          ((-1 : ℤ)^m • (E.map (extraDegen T m X)).toFun x)) = x := by
  unfold contractingHomotopy cochainDiff
  simp only [sums, alt, mapped, scaled, Finset.smul_sum, ← E.map_comp]
  rw [Fin.sum_univ_castSucc]
  simp only [extra, last, E.map_id, Fin.val_last, Fin.val_castSucc]
  rw [← mul_smul, ← pow_two, ← pow_mul, mul_comm (m+1) 2, pow_mul, neg_one_sq,
    one_pow, one_smul, add_right_comm, ← Finset.sum_add_distrib]
  refine Eq.trans (congrArg (· + x) ?_) (zero_add x)
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_comm, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_add_cancel]

lemma square (n : ℕ) (x : (E.obj (iterObj T.G (n+1) X)).Carrier) :
    cochainDiff T E X (n+1) (cochainDiff T E X n x) = 0 := by
  unfold cochainDiff
  simp only [sums, alt, mapped, scaled, Finset.smul_sum, ← E.map_comp]
  rw [Finset.sum_comm]
  apply cancelMatrix
  intro i j hij
  simp only [Fin.val_succ, Fin.val_castSucc, ff T X _ i j hij]
  rw [pow_succ, mul_neg_one, neg_smul, smul_comm]

lemma functorial {Y : C.Obj} (f : C.Hom X Y) (n : ℕ)
    (y : (E.obj (iterObj T.G (n+1) Y)).Carrier) :
    (E.map (iterMap T.G (n+2) f)).toFun (cochainDiff T E Y n y) =
      cochainDiff T E X n ((E.map (iterMap T.G (n+1) f)).toFun y) := by
  unfold cochainDiff
  simp only [sums, alt, mapped, scaled, ← E.map_comp, natural]

def beck (A : C.Obj) (M : BeckMod C A) : ContraAbFunctor (SliceCat C A) where
  obj := M.homGrp
  map {U V} f :=
    { toFun := fun x => cast (M.homCarrier_eq U).symm
        ((SliceCat C A).comp (cast (M.homCarrier_eq V) x) f)
      map_zero := M.precomp_zero f
      map_add := M.precomp_add f
      map_neg := M.precomp_neg f }
  map_id U x := by
    dsimp only
    erw [(SliceCat C A).comp_id (cast (M.homCarrier_eq U) x), cast_cast]
    rfl
  map_comp g f x := by
    dsimp only
    erw [cast_cast, (SliceCat C A).assoc]

end OMA.Aux_mo_43259
open OMA.Aux_mo_43259

theorem OMA.solution : type_of% @OMA.S_mo_43259.main := by
  refine ⟨fun _ T X => ⟨ff T X, ss T X, fs T X, fl T X, fr T X⟩,
    fun _ T E => ⟨fun X => square T X E, fun {_ _} f => functorial T _ E f⟩,
    ?_, fun _ A M => ⟨beck A M, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro C T E X
    constructor
    · intro n x
      have h := contraction T X E (n+1) x
      unfold cochainDiff contractingHomotopy at *
      simp only [sums, alt] at *
      exact h
    · intro x hx
      have h := contraction T X E 0 x
      rw [hx] at h
      have z (A : AbGrp) : A.zero = 0 := rfl
      unfold contractingHomotopy at h
      rw [AbHom.map_zero, z, alt, smul_zero, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, one_smul] at h
      simp only [zero_add] at h
      exact h.symm
  · intro M
    obtain ⟨a, _⟩ := M.term_uniq (1 : Fin 3)
    obtain ⟨b, _⟩ := M.term_uniq (2 : Fin 3)
    have p : (1 : Fin 3) = M.term := a.down.resolve_right (by decide)
    have q : (2 : Fin 3) = M.term := b.down.resolve_right (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) (p.trans q.symm)
  · exact (by decide : (0 : Fin 3) ≠ 1)
  · decide
  · rfl
