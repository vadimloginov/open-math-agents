import OMAStatements.S_mo_198948
import Mathlib
-- ID: mo-198948
-- UTC: 2026-12-22T08:51:13Z
-- SHA: 469e591684ee20356107d495f0d180917b71f6d0
-- Model: GPT-6

open OMA.S_mo_198948 TrivSqZeroExt
open scoped TensorProduct


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_198948.main := by
  classical
  intro k _ _
  let P (R : Type _) [Ring R] [Algebra k R] (n : ℤ) : Submodule k (TrivSqZeroExt R R) :=
    { carrier := {x | (n ≠ 0 → x.fst = 0) ∧ (n ≠ 1 → x.snd = 0)}
      zero_mem' := by simp
      add_mem' := by
        rintro a b ⟨ha,hb⟩ ⟨hc,hd⟩
        exact ⟨fun h => by simp [ha h,hc h], fun h => by simp [hb h,hd h]⟩
      smul_mem' := by
        rintro c a ⟨ha,hb⟩
        exact ⟨fun h => by simp [ha h], fun h => by simp [hb h]⟩ }
  let D (R : Type _) [Ring R] [Algebra k R] : DGAlg k (TrivSqZeroExt R R) :=
    { deg := P R
      isInternal := by
        apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        · rw [iSupIndep_def]
          intro i
          have h : (⨆ (j : ℤ) (_ : j ≠ i), P R j) ≤ (if i = 0 then P R 1 else if i = 1 then P R 0 else ⊤) := by
            refine iSup₂_le fun j hj x hx => ?_
            split
            · exact ⟨fun _ => hx.1 (by omega), by simp⟩
            split
            · exact ⟨by simp, fun _ => hx.2 (by omega)⟩
            exact Submodule.mem_top
          apply Disjoint.mono_right h
          apply Submodule.disjoint_def.mpr
          intro x hx hy
          apply TrivSqZeroExt.ext
          · by_cases hi : i = 0
            · simp [hi] at hy; exact hy.1 (by decide)
            · exact hx.1 hi
          · by_cases hi : i = 1
            · simp [hi] at hy; exact hy.2 (by decide)
            · exact hx.2 hi
        · apply eq_top_iff.mpr
          intro x _
          have ha : inl x.fst ∈ P R 0 := ⟨by simp, by simp⟩
          have hb : inr x.snd ∈ P R 1 := ⟨by simp, by simp⟩
          exact (show inl x.fst + inr x.snd = x by ext <;> simp) ▸
            Submodule.add_mem (⨆ n, P R n) ((le_iSup (P R) 0) ha) ((le_iSup (P R) 1) hb)
      one_mem := ⟨by simp, by simp⟩
      mul_mem := by
        intro m n a b ha hb
        constructor
        · intro h
          by_cases hm : m = 0
          · simp [hb.1 (by omega)]
          · simp [ha.1 hm]
        · intro h
          rw [snd_mul]
          refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : R))
          · by_cases hm : m = 0
            · rw [hb.2 (by omega), smul_zero]
            · rw [ha.1 hm, zero_smul]
          · by_cases hn : n = 0
            · rw [ha.2 (by omega), smul_zero]
            · rw [hb.1 hn, MulOpposite.op_zero, zero_smul]
      d := { toFun := fun x => inl x.snd
             map_add' := by intros; ext <;> simp
             map_smul' := by intros; ext <;> simp }
      d_mem := by
        intro n a ha
        exact ⟨fun h => ha.2 (by omega), fun _ => rfl⟩
      d_d := by intro a; rfl
      leibniz := by
        intro n a ha b
        change inl (a*b).snd = inl a.snd * b + n.negOnePow • (a * inl b.snd)
        by_cases h : n = 0
        · subst n
          ext <;> simp [ha.2 (by decide)]
        by_cases h' : n = 1
        · subst n
          ext <;> simp [ha.1 (by decide), smul_eq_mul]
        have e : a = 0 := TrivSqZeroExt.ext (ha.1 h) (ha.2 h')
        simp [e] }
  have bd (R : Type _) [Ring R] [Algebra k R] (n : ℤ) (x : TrivSqZeroExt R R)
      (hx : x ∈ (D R).deg n) (hd : (D R).d x = 0) :
      ∃ y ∈ (D R).deg (n+1), x = (D R).d y :=
    ⟨inr x.fst, ⟨fun _ => rfl, fun _ => hx.1 (by omega)⟩,
      TrivSqZeroExt.ext rfl (congrArg TrivSqZeroExt.fst hd)⟩
  have eqv (A : Type _) [Ring A] [Algebra k A] :
      IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A := by
    constructor
    · intro cof R S _ _ _ _ f hf g
      let F : TrivSqZeroExt R R →ₐ[k] TrivSqZeroExt S S :=
        { toFun := fun x => ⟨f x.fst, f x.snd⟩
          map_zero' := by ext <;> simp
          map_one' := by ext <;> simp
          map_add' := by intro a b; exact TrivSqZeroExt.ext (map_add f a.fst b.fst) (map_add f a.snd b.snd)
          map_mul' := by
            intro a b
            apply TrivSqZeroExt.ext
            · exact map_mul f _ _
            · change f (a.fst * b.snd + a.snd * b.fst) = f a.fst * f b.snd + f a.snd * f b.fst
              simp
          commutes' := by intro c; exact TrivSqZeroExt.ext (f.commutes c) (map_zero f) }
      have fib : IsAcyclicFibration (D R) (D S) F := by
        refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
        · intro n x hx
          exact ⟨fun h => (congrArg f (hx.1 h)).trans (map_zero f),
            fun h => (congrArg f (hx.2 h)).trans (map_zero f)⟩
        · intro x
          exact TrivSqZeroExt.ext rfl (map_zero f)
        · intro n x hx
          obtain ⟨a,ha⟩ := hf x.fst
          obtain ⟨b,hb⟩ := hf x.snd
          refine ⟨⟨if n = 0 then a else 0, if n = 1 then b else 0⟩,
            ⟨fun h => if_neg h, fun h => if_neg h⟩, TrivSqZeroExt.ext ?_ ?_⟩
          · change f (if n = 0 then a else 0) = x.fst
            split
            · exact ha
            · exact (map_zero f).trans (hx.1 ‹_›).symm
          · change f (if n = 1 then b else 0) = x.snd
            split
            · exact hb
            · exact (map_zero f).trans (hx.2 ‹_›).symm
        · intro n x hx hd
          obtain ⟨y,hy,e⟩ := bd S n x hx hd
          exact ⟨0, Submodule.zero_mem _, map_zero _, -y, Submodule.neg_mem _ hy, by rw [map_zero,map_neg,← e,add_neg_cancel]⟩
        · intro n x hx hd _
          exact bd R n x hx hd
      have hg : IsDGHom (degZero k A) (D S) ((inlAlgHom k S S).comp g) := by
        constructor
        · intro n a ha
          refine ⟨fun hn => ?_, fun _ => rfl⟩
          simp [degZero,hn] at ha
          exact (congrArg g ha).trans (map_zero g)
        · intro a
          rw [show (degZero k A).d a = 0 from rfl, map_zero]
          rfl
      obtain ⟨h,_,e⟩ := cof _ _ F fib _ hg
      exact ⟨(fstHom k R R).comp h, AlgHom.ext fun a =>
        congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e a)⟩
    · intro ll R S _ _ _ _ dr ds f fib g hg
      let Z {B : Type _} [Ring B] [Algebra k B] (d : DGAlg k B) : Subalgebra k B :=
        { carrier := {x | x ∈ d.deg 0 ∧ d.d x = 0}
          zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
          add_mem' := by
            rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
            exact ⟨Submodule.add_mem _ hx hy, by rw [map_add,ex,ey,zero_add]⟩
          one_mem' := by
            have e := d.leibniz d.one_mem 1
            exact ⟨d.one_mem, by simpa using e.symm⟩
          mul_mem' := by
            rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
            exact ⟨by simpa using d.mul_mem hx hy, by rw [d.leibniz hx,ex,ey]; simp⟩
          algebraMap_mem' := by
            intro c
            have e := d.leibniz d.one_mem 1
            have h : d.d 1 = 0 := by simpa using e.symm
            rw [Algebra.algebraMap_eq_smul_one]
            exact ⟨Submodule.smul_mem _ c d.one_mem, by rw [map_smul,h,smul_zero]⟩ }
      let F : Z dr →ₐ[k] Z ds := (f.comp (Z dr).val).codRestrict (Z ds) fun x =>
        ⟨fib.1.1 0 _ x.property.1, (fib.1.2 x.val).symm.trans
          ((congrArg f x.property.2).trans (map_zero f))⟩
      have sur : Function.Surjective F := by
        intro s
        obtain ⟨r,hr,er,t,ht,e⟩ := fib.2.2.1 0 s.val s.property.1 s.property.2
        obtain ⟨u,hu,eu⟩ := fib.2.1 _ _ ht
        refine ⟨⟨r - dr.d u, Submodule.sub_mem _ hr (dr.d_mem hu), by rw [map_sub,er,dr.d_d,sub_zero]⟩, Subtype.ext ?_⟩
        change f (r - dr.d u) = s.val
        rw [map_sub,e,fib.1.2,eu,add_sub_cancel_right]
      let G := g.codRestrict (Z ds) fun x =>
        ⟨hg.1 0 x (by simp [degZero]), (hg.2 x).symm.trans (map_zero g)⟩
      obtain ⟨h,eh⟩ := ll F sur G
      refine ⟨(Z dr).val.comp h, ⟨?_,?_⟩, AlgHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun eh x)⟩
      · intro n a ha
        by_cases hn : n = 0
        · subst n; exact (h a).property.1
        simp [degZero,hn] at ha
        rw [ha,map_zero]
        exact Submodule.zero_mem _
      · intro a
        exact (map_zero ((Z dr).val.comp h)).trans (h a).property.2.symm
  let E : Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k :=
    (polyEquivTensor k (Polynomial k)).symm.trans
      ((Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm).trans
        (MvPolynomial.finSuccEquiv k 1).symm)
  have bad : ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
    intro ll
    let B : Subalgebra k (Matrix (Fin 3) (Fin 3) k) :=
      { carrier := {x | x 1 0 = 0 ∧ x 2 0 = 0 ∧ x 2 1 = 0 ∧ x 1 1 = x 0 0 ∧ x 2 2 = x 0 0}
        zero_mem' := by simp
        one_mem' := by simp
        algebraMap_mem' := by intro c; simp [Algebra.algebraMap_eq_smul_one]
        add_mem' := by
          rintro a b ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
          simp [a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
        mul_mem' := by
          rintro a b ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
          simp [Matrix.mul_apply, Fin.sum_univ_succ,a1,a2,a3,a4,a5,b1,b2,b3,b4,b5] }
    let F : B →ₐ[k] TrivSqZeroExt k (k × k) :=
      { toFun := fun x => ⟨x.val 0 0, (x.val 0 1,x.val 1 2)⟩
        map_zero' := by rfl
        map_one' := by
          apply TrivSqZeroExt.ext
          · change (1 : Matrix (Fin 3) (Fin 3) k) 0 0 = 1
            simp
          · change ((1 : Matrix (Fin 3) (Fin 3) k) 0 1,(1 : Matrix (Fin 3) (Fin 3) k) 1 2) = (0,0)
            simp
        map_add' := by intros; rfl
        map_mul' := by
          rintro ⟨a,a1,a2,a3,a4,a5⟩ ⟨b,b1,b2,b3,b4,b5⟩
          apply TrivSqZeroExt.ext
          · change (a*b) 0 0 = a 0 0 * b 0 0
            simp [Matrix.mul_apply, Fin.sum_univ_succ,b1,b2]
          · change ((a*b) 0 1, (a*b) 1 2) =
              (a 0 0 * b 0 1 + a 0 1 * b 0 0, a 0 0 * b 1 2 + a 1 2 * b 0 0)
            simp [Matrix.mul_apply, Fin.sum_univ_succ,a1,a4,b3,b4,b5]
        commutes' := by
          intro c
          apply TrivSqZeroExt.ext
          · change (algebraMap k (Matrix (Fin 3) (Fin 3) k) c) 0 0 = c
            simp [Algebra.algebraMap_eq_smul_one]
          · change ((algebraMap k (Matrix (Fin 3) (Fin 3) k) c) 0 1,
              (algebraMap k (Matrix (Fin 3) (Fin 3) k) c) 1 2) = (0,0)
            simp [Algebra.algebraMap_eq_smul_one] }
    have sur : Function.Surjective F := by
      rintro ⟨a,b,c⟩
      exact ⟨⟨!![a,b,0; 0,a,c; 0,0,a], by
        change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩⟩, rfl⟩
    let v : Fin 2 → TrivSqZeroExt k (k × k) := ![inr (1,0),inr (0,1)]
    obtain ⟨h,eh⟩ := ll F sur (MvPolynomial.aeval v)
    let a := h (MvPolynomial.X 0)
    let b := h (MvPolynomial.X 1)
    have ha : F a = inr (1,0) := (DFunLike.congr_fun eh (MvPolynomial.X 0)).trans
      (MvPolynomial.aeval_X v 0)
    have hb : F b = inr (0,1) := (DFunLike.congr_fun eh (MvPolynomial.X 1)).trans
      (MvPolynomial.aeval_X v 1)
    have a0 : a.val 0 0 = 0 := congrArg TrivSqZeroExt.fst ha
    have b0 : b.val 0 0 = 0 := congrArg TrivSqZeroExt.fst hb
    have ax : a.val 0 1 = 1 := congrArg (fun x => x.snd.1) ha
    have bx : b.val 0 1 = 0 := congrArg (fun x => x.snd.1) hb
    have byy : b.val 1 2 = 1 := congrArg (fun x => x.snd.2) hb
    have e : a * b = b * a := (map_mul h _ _).symm.trans
      ((congrArg h (mul_comm _ _)).trans (map_mul h _ _))
    have z : (a.val * b.val) 0 2 = (b.val * a.val) 0 2 :=
      congrArg (fun x : B => x.val 0 2) e
    simp [Matrix.mul_apply, Fin.sum_univ_succ, a.property.2.2.2.2, b.property.2.2.2.2,
      a0,b0,ax,bx,byy] at z
  refine ⟨eqv, (eqv _).mpr ?_, fun α => (eqv _).mpr ?_, ⟨E⟩, bad,
    fun h => bad ((eqv _).mp h), ?_, ?_⟩
  · intro R S _ _ _ _ f hf g
    obtain ⟨x,hx⟩ := hf (g Polynomial.X)
    exact ⟨Polynomial.aeval x, Polynomial.algHom_ext (by simp [hx])⟩
  · intro R S _ _ _ _ f hf g
    choose v hv using fun i : α => hf (g (FreeAlgebra.ι k i))
    exact ⟨FreeAlgebra.lift k v, FreeAlgebra.hom_ext (by funext i; simp [hv])⟩
  · intro hc
    apply bad
    intro R S _ _ _ _ f hf g
    obtain ⟨h,hh⟩ := (eqv _).mp hc f hf (g.comp E.toAlgHom)
    refine ⟨h.comp E.symm.toAlgHom, AlgHom.ext fun x => ?_⟩
    exact (DFunLike.congr_fun hh (E.symm x)).trans (congrArg g (E.apply_symm_apply x))
  · intro R S _ _ _ _ f hf g
    choose v hv using fun i : Fin 2 => hf (g (MvPolynomial.X i))
    exact ⟨MvPolynomial.aeval v, MvPolynomial.algHom_ext (by intro i; simp [hv])⟩
