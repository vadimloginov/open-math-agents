import OMAStatements.S_mo_251944
import Mathlib

-- Problem: mo-251944
-- Upstream: https://mathoverflow.net/questions/251944
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_251944
open OMA.S_mo_251944
variable {k A : Type*} [CommRing k] [Ring A] {n : ℕ}

lemma rot0 (a : Fin (n+2) → A) :
    faceTuple 0 (cycTuple a) = faceTuple (Fin.last (n+1)) a := by
  funext m
  simp [faceTuple, cycTuple]

lemma rot (a : Fin (n+2) → A) (i : Fin (n+1)) :
    faceTuple i.succ (cycTuple a) = cycTuple (faceTuple i.castSucc a) := by
  funext m
  simp only [faceTuple, cycTuple, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | rfl | contradiction | omega | (congr 2 <;> first | omega | (apply Fin.ext; simp only; omega))

lemma unit0 (a : Fin (n+1) → A) : faceTuple 0 (Fin.cons 1 a) = a := by
  funext m
  cases m using Fin.cases
  · simp [faceTuple]
  · rename_i i
    simp [faceTuple]
    exact (Fin.cons_succ (α := fun _ => A) 1 a i.succ)

lemma unitS (a : Fin (n+2) → A) (i : Fin (n+1)) :
    faceTuple i.succ.castSucc (Fin.cons 1 a) = Fin.cons 1 (faceTuple i.castSucc a) := by
  funext m
  cases m using Fin.cases
  · simp [faceTuple, show i.val ≤ n by omega]
  · simp only [faceTuple, Fin.val_castSucc, Fin.val_succ]
    have hc (j : ℕ) (h : j+1 < n+3) :
        Fin.cons (α := fun _ => A) 1 a ⟨j+1,h⟩ = a ⟨j,by omega⟩ :=
      Fin.cons_succ (α := fun _ => A) 1 a ⟨j,by omega⟩
    rw [Fin.cons_succ]
    simp only [hc, faceTuple, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega

omit [Ring A] in
lemma shift (a : Fin (n+1) → A) (i : Fin (n+1)) :
    cycTuple a i = a (i - 1) := by
  unfold cycTuple
  split
  · rename_i h
    have e : i = 0 := Fin.ext h
    subst i
    congr 1
    symm
    rw [sub_eq_iff_eq_add]
    exact (Fin.last_add_one n).symm
  · congr 1
    apply Fin.ext
    rw [Fin.val_sub_one_of_ne_zero (by intro e; exact ‹¬i.val = 0› (congrArg Fin.val e))]

open Fin.NatCast Fin.CommRing
omit [Ring A] in
lemma cp (r : ℕ) (f : Cochain k A n) (a : Fin (n+1) → A) :
    cycOpPow r f a = signPow k n ^ r * f (fun i => a (i - (r : Fin (n+1)))) := by
  induction r generalizing a with
  | zero => simp [cycOpPow]
  | succ r ih =>
    rw [cycOpPow, cycOp, ih, pow_succ', mul_assoc]
    simp only [shift, Nat.cast_add, Nat.cast_one, sub_sub]

omit [Ring A] in
lemma period (f : Cochain k A n) : cycOpPow (n+1) f = f := by
  funext a
  rw [cp, signPow, ← pow_mul, (Nat.even_mul_succ_self n).neg_one_pow]
  simp only [Fin.natCast_self, sub_zero, one_mul]

omit [Ring A] in
lemma commPow (r : ℕ) (f : Cochain k A n) :
    cycOpPow r (cycOp f) = cycOpPow (r+1) f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [cycOpPow, ih, ← cycOpPow]

omit [Ring A] in
lemma normT (f : Cochain k A n) : normOp (cycOp f) = normOp f := by
  funext a
  unfold normOp
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i : Fin (n+1) => cycOpPow i.val f a)]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, commPow, period,
    add_comm]
  rfl

omit [Ring A] in
lemma tNorm (f : Cochain k A n) : cycOp (normOp f) = normOp f := by
  conv => rhs; rw [← normT f]
  funext a
  simp only [cycOp, normOp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (commPow i.val f).symm a

omit [Ring A] in
lemma normSub (f g : Cochain k A n) : normOp (f - g) = normOp f - normOp g := by
  funext a
  simp only [normOp, cp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma facesreg (i j : Fin (n+2)) (h : i ≤ j) (hj : j.val ≤ n) (a : Fin (n+3) → A) :
    faceTuple i (faceTuple j.succ a) = faceTuple j (faceTuple i.castSucc a) := by
  funext m
  simp (disch := omega) only [faceTuple, Fin.val_succ, Fin.val_castSucc, if_pos, if_neg,
    dif_pos]
  repeat' first | rfl | (split <;> try omega)
  all_goals try rw [mul_assoc]
  all_goals (congr 3; first | omega | (apply Fin.ext; simp only; omega))

lemma faceswrap (i j : Fin (n+2)) (_h : i ≤ j) (hi : i.val ≤ n) (hj : n < j.val) (a : Fin (n+3) → A) :
    faceTuple i (faceTuple j.succ a) = faceTuple j (faceTuple i.castSucc a) := by
  funext m
  simp (disch := omega) only [faceTuple, Fin.val_succ, Fin.val_castSucc, if_pos, if_neg,
    dif_pos, dif_neg]
  repeat' first | rfl | (split <;> try omega)
  all_goals try rw [mul_assoc]
  all_goals (congr 3; first | omega | (apply Fin.ext; simp only; omega))

lemma facesboth (i j : Fin (n+2)) (h : i ≤ j) (hi : n < i.val) (a : Fin (n+3) → A) :
    faceTuple i (faceTuple j.succ a) = faceTuple j (faceTuple i.castSucc a) := by
  funext m
  simp (disch := omega) only [faceTuple, Fin.val_succ, Fin.val_castSucc, if_pos, if_neg,
    dif_pos, dif_neg]
  repeat' first | contradiction | rfl | (split <;> try omega)
  all_goals try rw [mul_assoc]
  all_goals congr 3 <;> first | omega | (apply Fin.ext; simp only; omega)

lemma faces (i j : Fin (n+2)) (h : i ≤ j) (a : Fin (n+3) → A) :
    faceTuple i (faceTuple j.succ a) = faceTuple j (faceTuple i.castSucc a) := by
  by_cases hj : j.val ≤ n
  · exact facesreg i j h hj a
  by_cases hi : i.val ≤ n
  · exact faceswrap i j h hi (by omega) a
  exact facesboth i j h (by omega) a

def D (i : Fin (n+2)) (f : Cochain k A n) : Cochain k A (n+1) :=
  fun a => signPow k i.val * f (faceTuple i a)

lemma td0 (f : Cochain k A n) : cycOp (D 0 f) = D (Fin.last _) f := by
  funext a
  simp [D, cycOp, rot0, signPow]

lemma td (i : Fin (n+1)) (f : Cochain k A n) :
    cycOp (D i.succ f) = D i.castSucc (cycOp f) := by
  funext a
  simp only [D, cycOp, rot, signPow, Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

lemma hd (f : Cochain k A n) : hochCoboundary f = ∑ i, D i f := by
  funext a
  simp only [Finset.sum_apply]
  rfl

lemma bd (f : Cochain k A n) :
    barCoboundary f = ∑ i : Fin (n+1), D i.castSucc f := by
  funext a
  simp only [Finset.sum_apply]
  rfl

omit [Ring A] in
lemma ts {ι : Type} [Fintype ι] (g : ι → Cochain k A n) :
    cycOp (∑ i, g i) = ∑ i, cycOp (g i) := by
  funext a
  simp [cycOp, Finset.sum_apply, Finset.mul_sum]

omit [Ring A] in
lemma ns {ι : Type} [Fintype ι] (g : ι → Cochain k A n) :
    normOp (∑ i, g i) = ∑ i, normOp (g i) := by
  funext a
  simp only [normOp, cp, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma compat (f : Cochain k A n) :
    hochCoboundary f - cycOp (hochCoboundary f) = barCoboundary (f - cycOp f) := by
  have ht : cycOp (hochCoboundary f) = D (Fin.last _) f + barCoboundary (cycOp f) := by
    rw [hd, ts, Fin.sum_univ_succ, td0, bd]
    simp only [td]
  rw [ht, hd, Fin.sum_univ_castSucc, ← bd]
  have hs : barCoboundary (f - cycOp f) = barCoboundary f - barCoboundary (cycOp f) := by
    funext a
    simp [barCoboundary, mul_sub, Finset.sum_sub_distrib]
  rw [hs]
  abel

lemma nd (i : Fin (n+2)) (f : Cochain k A n) :
    normOp (D i f) = normOp (D 0 (cycOpPow i.val f)) := by
  induction i using Fin.induction generalizing f with
  | zero => rfl
  | succ i ih =>
    rw [← normT (D i.succ f), td, ih, commPow]
    rfl

lemma orbit (i : Fin (n+2)) (f : Cochain k A n) :
    cycOpPow i.val (D (Fin.last _) (normOp f)) = D i.rev (normOp f) := by
  induction i using Fin.induction with
  | zero =>
    have e : (0 : Fin (n+2)).rev = Fin.last _ := by ext; simp
    rw [e]
    rfl
  | succ i ih =>
    have e : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    have d : i.succ.rev = i.rev.castSucc := by ext; simp
    rw [Fin.val_succ, cycOpPow, ← Fin.val_castSucc i, ih, e, td, tNorm, d]

lemma bnorm (f : Cochain k A n) :
    hochCoboundary (normOp f) = normOp (barCoboundary f) := by
  have he : hochCoboundary (normOp f) = normOp (D (Fin.last _) (normOp f)) := by
    rw [hd, ← Equiv.sum_comp Fin.revPerm (fun i => D i (normOp f))]
    funext a
    simp only [Finset.sum_apply]
    conv => rhs; unfold normOp
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (orbit i f).symm a
  rw [he, ← td0, normT, bd, ns]
  have e : D 0 (normOp f) = ∑ i : Fin (n+1), D 0 (cycOpPow i.val f) := by
    funext a
    simp [D, normOp, Finset.sum_apply, signPow]
  rw [e, ns]
  exact Finset.sum_congr rfl fun i _ => (nd i.castSucc f).symm

def swapFace (p : Fin (n+3) × Fin (n+2)) : Fin (n+3) × Fin (n+2) :=
  if h : p.1.val ≤ p.2.val then (p.2.succ, ⟨p.1.val, by omega⟩)
  else (p.2.castSucc, ⟨p.1.val-1, by omega⟩)

lemma square (f : Cochain k A n) (a : Fin (n+3) → A) :
    hochCoboundary (hochCoboundary f) a = 0 := by
  let g (p : Fin (n+3) × Fin (n+2)) :=
    signPow k p.1.val * (signPow k p.2.val * f (faceTuple p.2 (faceTuple p.1 a)))
  have cancel (i j : Fin (n+2)) (h : i ≤ j) :
      g (i.castSucc, j) + g (j.succ, i) = 0 := by
    simp only [g, faces i j h, signPow, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  change (∑ i : Fin (n+3), signPow k i.val * ∑ j : Fin (n+2),
    signPow k j.val * f (faceTuple j (faceTuple i a))) = 0
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product _ _ g]
  apply Finset.sum_involution (fun p _ => swapFace p)
  · rintro ⟨x,y⟩ _
    unfold swapFace
    dsimp only
    split
    · exact cancel ⟨x.val, by omega⟩ y (by omega)
    · rw [add_comm]
      let z : Fin (n+2) := ⟨x.val-1, by omega⟩
      have e : x = z.succ := by ext; simp [z]; omega
      exact (congrArg (fun t => g (y.castSucc,z) + g (t,y)) e).trans
        (cancel y z (by simp [z, Fin.le_def]; omega))
  · rintro ⟨x,y⟩ _ _
    simp only [swapFace, ne_eq]
    split <;> intro e <;> have := congrArg (fun p => p.1.val) e <;> simp at this <;> omega
  · intro p _
    simp
  · rintro ⟨x,y⟩ _
    conv => lhs; arg 1; unfold swapFace
    dsimp only
    split <;> simp only [swapFace, Fin.val_succ, Fin.val_castSucc] <;> split <;>
      first | omega | (ext <;> simp <;> omega)

lemma contract (f : Cochain k A (n+1)) :
    barCoboundary (extraDeg f) + extraDeg (barCoboundary f) = f := by
  funext a
  change (∑ i : Fin (n+1), signPow k i.val * f (Fin.cons 1 (faceTuple i.castSucc a))) +
    (∑ i : Fin (n+2), signPow k i.val * f (faceTuple i.castSucc (Fin.cons 1 a))) = f a
  rw [Fin.sum_univ_succ (n := n+1)]
  have e : (0 : Fin (n+2)).castSucc = 0 := rfl
  simp only [e, unit0, unitS, Fin.val_zero, Fin.val_succ, signPow, pow_zero, one_mul,
    pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  abel

lemma mixed (f : Cochain k A (n+1)) :
    hochCoboundary (connesB f) + connesB (hochCoboundary f) = 0 := by
  change hochCoboundary (normOp (extraDeg (f - cycOp f))) +
    normOp (extraDeg (hochCoboundary f - cycOp (hochCoboundary f))) = 0
  have ha (u v : Cochain k A (n+1)) : normOp u + normOp v = normOp (u+v) := by
    funext a
    simp only [normOp, Pi.add_apply, cp, mul_add, Finset.sum_add_distrib]
  rw [bnorm, compat, ha, contract, normSub, normT, sub_self]

lemma twice (f : Cochain k A (n+2)) : connesB (connesB f) = 0 := by
  have h : cycOp (connesB f) = connesB f := tNorm _
  change normOp (extraDeg (connesB f - cycOp (connesB f))) = 0
  rw [h, sub_self]
  funext a
  simp [normOp, cp, extraDeg]

omit [Ring A] in
lemma kernel [Nontrivial k] (l : LinearFormTruncPoly2 k) :
    ∃ v : TruncPoly2 k, v ≠ TruncPoly2.zero ∧ ∀ w, l.toFun (v.mul w) = 0 := by
  let x : TruncPoly2 k := ⟨0,1,0⟩
  let y : TruncPoly2 k := ⟨0,0,1⟩
  have orth (v : TruncPoly2 k) (h : v.c0 = 0) (e : l.toFun v = 0) (w : TruncPoly2 k) :
      l.toFun (v.mul w) = 0 := by
    have eq : v.mul w = TruncPoly2.smul w.c0 v := by
      simp [TruncPoly2.mul, TruncPoly2.smul, h, mul_comm]
    rw [eq, l.map_smul, e, mul_zero]
  by_cases hx : l.toFun x = 0
  · exact ⟨x, by simp [x, TruncPoly2.zero], orth x rfl hx⟩
  let v := (TruncPoly2.smul (-l.toFun y) x).add (TruncPoly2.smul (l.toFun x) y)
  refine ⟨v, ?_, orth v ?_ ?_⟩
  · intro e
    apply hx
    simpa [v, x, y, TruncPoly2.add, TruncPoly2.smul, TruncPoly2.zero] using
      congrArg TruncPoly2.c2 e
  · simp [v, x, y, TruncPoly2.add, TruncPoly2.smul]
  · unfold v
    rw [l.map_add, l.map_smul, l.map_smul]
    ring

def shearDerivation (k : Type*) [CommRing k] : DerTruncPoly2 k where
  toFun w := ⟨0,0,w.c1⟩
  map_add u v := by simp [TruncPoly2.add]
  map_smul r u := by simp [TruncPoly2.smul]
  leibniz u v := by simp [TruncPoly2.mul, TruncPoly2.add]

end OMA.Aux_mo_251944

open OMA.S_mo_251944 OMA.Aux_mo_251944

theorem OMA.solution : type_of% @OMA.S_mo_251944.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _
    refine ⟨kernel, ?_⟩
    rintro ⟨δ, -, h⟩
    let x : TruncPoly2 k := ⟨0,1,0⟩
    have e : DerTruncPoly2.act x (shearDerivation k) =
        DerTruncPoly2.act TruncPoly2.zero (shearDerivation k) := by
      unfold DerTruncPoly2.act
      congr 1
      funext w
      simp [x, shearDerivation, TruncPoly2.mul, TruncPoly2.zero]
    have hx := congrArg TruncPoly2.c2 (h x (shearDerivation k))
    have hz := congrArg TruncPoly2.c2 (h TruncPoly2.zero (shearDerivation k))
    rw [e] at hx
    simp only [x, shearDerivation, TruncPoly2.add, TruncPoly2.neg, TruncPoly2.mul, TruncPoly2.zero,
      zero_mul, add_zero, neg_zero] at hx hz
    exact one_ne_zero (hx.trans hz.symm)
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp only [DualNum.trace, DualNum.mul]
      ring
    · rintro ⟨x,y⟩ h
      have h₀ := h ⟨0,1⟩
      have h₁ := h ⟨1,0⟩
      simp [DualNum.trace, DualNum.mul] at h₀ h₁
      rw [h₀,h₁]
    · intro c z
      simp [DualNum.eulerDer, DualNum.add, DualNum.neg, DualNum.mul, mul_comm]
  · intro k A _ _ n
    refine ⟨fun f a => congrFun (contract f) a, ?_, ?_, square, fun f a =>
      congrFun (twice f) a, fun f a => congrFun (mixed f) a⟩
    · intro f a
      constructor
      · rw [tNorm, sub_self]
      · change normOp (f - cycOp f) a = 0
        rw [normSub, normT, sub_self]
        rfl
    · intro f a
      exact ⟨congrFun (compat f) a, congrFun (bnorm f) a⟩
