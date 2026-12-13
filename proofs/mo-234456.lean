import OMAStatements.S_mo_234456
import Mathlib

-- Problem: mo-234456
-- Upstream: https://mathoverflow.net/questions/234456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_234456.Aux

section R0
variable (R : Ring0)

theorem r0_add_zero (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem r0_add_neg (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm]; exact R.neg_add_cancel a

theorem r0_add_left_cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have h' := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h'
  exact h'

theorem r0_eq_zero_of_add_self {a : R.Carrier} (h : R.add a a = a) : a = R.zero := by
  apply r0_add_left_cancel R (a := a)
  rw [h, r0_add_zero]

theorem r0_eq_neg_of_add_eq_zero {a b : R.Carrier} (h : R.add a b = R.zero) : a = R.neg b := by
  apply r0_add_left_cancel R (a := b)
  rw [R.add_comm b a, h, r0_add_neg]

theorem r0_mul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r0_eq_zero_of_add_self R
  rw [← R.left_distrib, R.zero_add]

theorem r0_zero_mul (a : R.Carrier) : R.mul R.zero a = R.zero := by
  apply r0_eq_zero_of_add_self R
  rw [← R.right_distrib, R.zero_add]

theorem r0_mul_neg (a b : R.Carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r0_eq_neg_of_add_eq_zero R
  rw [← R.left_distrib, R.neg_add_cancel, r0_mul_zero]

theorem r0_neg_mul (a b : R.Carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply r0_eq_neg_of_add_eq_zero R
  rw [← R.right_distrib, R.neg_add_cancel, r0_zero_mul]

theorem r0_add4 (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d]

theorem r0_neg_add (a b : R.Carrier) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply r0_eq_neg_of_add_eq_zero R
  rw [r0_add4, R.neg_add_cancel, R.neg_add_cancel, R.zero_add]

theorem r0_neg_zero : R.neg R.zero = R.zero := by
  symm
  apply r0_eq_neg_of_add_eq_zero R
  exact R.zero_add _

theorem qsum_add {α : Type} (l : List α) (f g : α → R.Carrier) :
    ringSumList R (l.map (fun v => R.add (f v) (g v))) =
      R.add (ringSumList R (l.map f)) (ringSumList R (l.map g)) := by
  induction l with
  | nil => exact (R.zero_add R.zero).symm
  | cons x xs ih =>
    simp only [List.map_cons, ringSumList]
    rw [ih, r0_add4]

theorem qsum_neg {α : Type} (l : List α) (f : α → R.Carrier) :
    ringSumList R (l.map (fun v => R.neg (f v))) = R.neg (ringSumList R (l.map f)) := by
  induction l with
  | nil => exact (r0_neg_zero R).symm
  | cons x xs ih =>
    simp only [List.map_cons, ringSumList]
    rw [ih, r0_neg_add]

theorem qsum_mul_right {α : Type} (l : List α) (f : α → R.Carrier) (z : R.Carrier) :
    ringSumList R (l.map (fun v => R.mul (f v) z)) = R.mul (ringSumList R (l.map f)) z := by
  induction l with
  | nil => exact (r0_zero_mul R z).symm
  | cons x xs ih =>
    simp only [List.map_cons, ringSumList]
    rw [ih, R.right_distrib]

theorem qmul_sum_left {α : Type} (l : List α) (f : α → R.Carrier) (c : R.Carrier) :
    ringSumList R (l.map (fun v => R.mul c (f v))) = R.mul c (ringSumList R (l.map f)) := by
  induction l with
  | nil => exact (r0_mul_zero R c).symm
  | cons x xs ih =>
    simp only [List.map_cons, ringSumList]
    rw [ih, R.left_distrib]

theorem qsum_congr {α : Type} (l : List α) (f g : α → R.Carrier) (h : ∀ v, f v = g v) :
    ringSumList R (l.map f) = ringSumList R (l.map g) :=
  congrArg (fun k => ringSumList R (l.map k)) (funext h)

theorem qsum_zero_of {α : Type} (l : List α) (g : α → R.Carrier) (h : ∀ v ∈ l, g v = R.zero) :
    ringSumList R (l.map g) = R.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ringSumList]
    rw [h x (by simp), ih (fun v hv => h v (by simp [hv])), R.zero_add]

theorem qF_add {V : Type} (l : List V) (e : V → R.Carrier) (X Y : R.Carrier) :
    ringSumList R (l.map (fun v => R.mul (R.mul (e v) (R.add X Y)) (e v))) =
      R.add (ringSumList R (l.map (fun v => R.mul (R.mul (e v) X) (e v))))
        (ringSumList R (l.map (fun v => R.mul (R.mul (e v) Y) (e v)))) := by
  rw [← qsum_add R l (fun v => R.mul (R.mul (e v) X) (e v)) (fun v => R.mul (R.mul (e v) Y) (e v))]
  apply qsum_congr
  intro v
  rw [R.left_distrib, R.right_distrib]

theorem qF_neg {V : Type} (l : List V) (e : V → R.Carrier) (X : R.Carrier) :
    ringSumList R (l.map (fun v => R.mul (R.mul (e v) (R.neg X)) (e v))) =
      R.neg (ringSumList R (l.map (fun v => R.mul (R.mul (e v) X) (e v)))) := by
  rw [← qsum_neg R l (fun v => R.mul (R.mul (e v) X) (e v))]
  apply qsum_congr
  intro v
  rw [r0_mul_neg, r0_neg_mul]

theorem qF_fix {V : Type} (l : List V) (e : V → R.Carrier)
    (hs : ∀ v, R.mul (e v) (e v) = e v) (hd : ∀ v w, v ≠ w → R.mul (e v) (e w) = R.zero)
    (hsum : ringSumList R (l.map e) = R.one)
    (t : V) (Z : R.Carrier) (h1 : R.mul (e t) Z = Z) (h2 : R.mul Z (e t) = Z) :
    ringSumList R (l.map (fun v => R.mul (R.mul (e v) Z) (e v))) = Z := by
  have key : ∀ v, R.mul (R.mul (e v) Z) (e v) = R.mul (R.mul (e t) (e v)) Z := by
    intro v
    by_cases hv : v = t
    · subst hv
      rw [h1, h2, hs, h1]
    · have e1 : R.mul (e v) Z = R.zero := by
        rw [← h1, ← R.mul_assoc, hd v t hv, r0_zero_mul]
      rw [e1, r0_zero_mul, hd t v (Ne.symm hv), r0_zero_mul]
  rw [qsum_congr R l _ _ key, qsum_mul_right R l (fun v => R.mul (e t) (e v)) Z,
    qmul_sum_left R l e (e t), hsum, R.mul_one, h1]

theorem qF_sum {V W : Type} (l : List V) (e : V → R.Carrier) (arr : List W) (F : W → R.Carrier)
    (hF : ∀ a, ringSumList R (l.map (fun v => R.mul (R.mul (e v) (F a)) (e v))) = F a) :
    ringSumList R (l.map (fun v => R.mul (R.mul (e v) (ringSumList R (arr.map F))) (e v))) =
      ringSumList R (arr.map F) := by
  induction arr with
  | nil =>
    show ringSumList R (l.map (fun v => R.mul (R.mul (e v) R.zero) (e v))) = R.zero
    apply qsum_zero_of
    intro v _
    rw [r0_mul_zero, r0_zero_mul]
  | cons a as ih =>
    show ringSumList R (l.map (fun v => R.mul (R.mul (e v) (R.add (F a) (ringSumList R (as.map F)))) (e v))) =
      R.add (F a) (ringSumList R (as.map F))
    rw [qF_add R l e, hF, ih]

theorem qrho_gen {V E : Type} (vs : List V) (es : List E) (e : V → R.Carrier)
    (Ain Aout : E → R.Carrier) (src tgt : E → V)
    (hs : ∀ v, R.mul (e v) (e v) = e v) (hd : ∀ v w, v ≠ w → R.mul (e v) (e w) = R.zero)
    (hsum : ringSumList R (vs.map e) = R.one)
    (hl1 : ∀ α, R.mul (e (tgt α)) (Ain α) = Ain α) (hr1 : ∀ α, R.mul (Aout α) (e (tgt α)) = Aout α)
    (hl2 : ∀ α, R.mul (e (src α)) (Aout α) = Aout α) (hr2 : ∀ α, R.mul (Ain α) (e (src α)) = Ain α) :
    ringSumList R (vs.map (fun v => R.mul (R.mul (e v) (ringSumList R (es.map (fun α =>
      R.add (R.mul (Ain α) (Aout α)) (R.neg (R.mul (Aout α) (Ain α))))))) (e v))) =
      ringSumList R (es.map (fun α => R.add (R.mul (Ain α) (Aout α)) (R.neg (R.mul (Aout α) (Ain α))))) := by
  have hW : ∀ α, ringSumList R (vs.map (fun v => R.mul (R.mul (e v)
      (R.add (R.mul (Ain α) (Aout α)) (R.neg (R.mul (Aout α) (Ain α))))) (e v))) =
      R.add (R.mul (Ain α) (Aout α)) (R.neg (R.mul (Aout α) (Ain α))) := by
    intro α
    rw [qF_add R vs e, qF_neg R vs e,
      qF_fix R vs e hs hd hsum (tgt α) (R.mul (Ain α) (Aout α))
        (by rw [← R.mul_assoc, hl1]) (by rw [R.mul_assoc, hr1]),
      qF_fix R vs e hs hd hsum (src α) (R.mul (Aout α) (Ain α))
        (by rw [← R.mul_assoc, hl2]) (by rw [R.mul_assoc, hr2])]
  exact qF_sum R vs e es (fun α => R.add (R.mul (Ain α) (Aout α)) (R.neg (R.mul (Aout α) (Ain α)))) hW

end R0

theorem qhom_zero {A B : Ring0} (f : RingHom A B) : f.toFun A.zero = B.zero := by
  apply r0_eq_zero_of_add_self B
  rw [← f.map_add, A.zero_add]

theorem qhom_neg {A B : Ring0} (f : RingHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply r0_eq_neg_of_add_eq_zero B
  rw [← f.map_add, A.neg_add_cancel, qhom_zero]

theorem qhom_sum {A B : Ring0} (f : RingHom A B) {α : Type} (l : List α) (g : α → A.Carrier) :
    f.toFun (ringSumList A (l.map g)) = ringSumList B (l.map (fun v => f.toFun (g v))) := by
  induction l with
  | nil => exact qhom_zero f
  | cons x xs ih =>
    simp only [List.map_cons, ringSumList]
    rw [f.map_add, ih]

theorem qringHom_ext {A B : Ring0} (h1 h2 : RingHom A B) (e : h1.toFun = h2.toFun) : h1 = h2 := by
  cases h1; cases h2; cases e; rfl

def qcomp {A B C : Ring0} (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun x := g.toFun (f.toFun x)
  map_one := (congrArg g.toFun f.map_one).trans g.map_one
  map_add x y := (congrArg g.toFun (f.map_add x y)).trans (g.map_add _ _)
  map_mul x y := (congrArg g.toFun (f.map_mul x y)).trans (g.map_mul _ _)

def qid (A : Ring0) : RingHom A A where
  toFun x := x
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-! Part 1 -/

def qpm (Q : FinQuiver) (x : PathExpr Q) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) x

def qe (Q : FinQuiver) (v : Q.V) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) (PathExpr.idemp v)

def qa (Q : FinQuiver) (a : DoubleArrow Q) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) (PathExpr.arrow a)

theorem qsum_mk (Q : FinQuiver) {α : Type} (l : List α) (W : α → (doublePathAlg Q).Carrier)
    (Wx : α → PathExpr Q) (hW : ∀ a, W a = qpm Q (Wx a)) :
    ringSumList (doublePathAlg Q) (l.map W) = qpm Q (PathExpr.sumList (l.map Wx)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (doublePathAlg Q).add (W x) (ringSumList (doublePathAlg Q) (xs.map W)) =
      qpm Q (PathExpr.add (Wx x) (PathExpr.sumList (xs.map Wx)))
    rw [ih, hW]; rfl

theorem part1a (Q : FinQuiver) :
    rhoElem Q = ringSumList (doublePathAlg Q) (Q.verts.map (rhoVertexElem Q)) := by
  have hsum : ringSumList (doublePathAlg Q) (Q.verts.map (qe Q)) = (doublePathAlg Q).one :=
    (qsum_mk Q Q.verts (qe Q) PathExpr.idemp (fun _ => rfl)).trans
      (Quotient.sound PathAlgRel.idemp_sum_one)
  have hrho : rhoElem Q = ringSumList (doublePathAlg Q) (Q.arrows.map (fun α =>
      (doublePathAlg Q).add ((doublePathAlg Q).mul (qa Q (Sum.inl α)) (qa Q (Sum.inr α)))
        ((doublePathAlg Q).neg ((doublePathAlg Q).mul (qa Q (Sum.inr α)) (qa Q (Sum.inl α)))))) :=
    (qsum_mk Q Q.arrows _ (fun α =>
      PathExpr.add (PathExpr.mul (PathExpr.arrow (Sum.inl α)) (PathExpr.arrow (Sum.inr α)))
        (PathExpr.neg (PathExpr.mul (PathExpr.arrow (Sum.inr α)) (PathExpr.arrow (Sum.inl α)))))
      (fun _ => rfl)).symm
  have main := qrho_gen (doublePathAlg Q) Q.verts Q.arrows (qe Q)
    (fun α => qa Q (Sum.inl α)) (fun α => qa Q (Sum.inr α)) Q.src Q.tgt
    (fun v => Quotient.sound (PathAlgRel.idemp_mul_same v))
    (fun v w h => Quotient.sound (PathAlgRel.idemp_mul_diff v w h))
    hsum
    (fun α => Quotient.sound (PathAlgRel.arrow_left_idemp (Sum.inl α)))
    (fun α => Quotient.sound (PathAlgRel.arrow_right_idemp (Sum.inr α)))
    (fun α => Quotient.sound (PathAlgRel.arrow_left_idemp (Sum.inr α)))
    (fun α => Quotient.sound (PathAlgRel.arrow_right_idemp (Sum.inl α)))
  rw [← hrho] at main
  exact main.symm

theorem part1b (Q : FinQuiver) (R : Ring0) (f : RingHom (doublePathAlg Q) R) :
    f.toFun (rhoElem Q) = R.zero ↔ ∀ v ∈ Q.verts, f.toFun (rhoVertexElem Q v) = R.zero := by
  constructor
  · intro h v _
    show f.toFun ((doublePathAlg Q).mul ((doublePathAlg Q).mul (qe Q v) (rhoElem Q)) (qe Q v)) = R.zero
    rw [f.map_mul, f.map_mul, h, r0_mul_zero, r0_zero_mul]
  · intro h
    rw [part1a Q, qhom_sum f]
    exact qsum_zero_of R _ _ h

def qdsw (Q : FinQuiver) (a : DoubleArrow Q) : DoubleArrow Q :=
  match a with
  | Sum.inl x => Sum.inr x
  | Sum.inr x => Sum.inl x

def qsig (Q : FinQuiver) : PathExpr Q → PathExpr Q
  | .zero => .zero
  | .one => .one
  | .idemp v => .idemp v
  | .arrow a => .arrow (qdsw Q a)
  | .add x y => .add (qsig Q x) (qsig Q y)
  | .neg x => .neg (qsig Q x)
  | .mul x y => .mul (qsig Q y) (qsig Q x)

theorem qsig_sig (Q : FinQuiver) (x : PathExpr Q) : qsig Q (qsig Q x) = x := by
  induction x with
  | zero => rfl
  | one => rfl
  | idemp v => rfl
  | arrow a => cases a <;> rfl
  | add x y ihx ihy => simp only [qsig, ihx, ihy]
  | neg x ih => simp only [qsig, ih]
  | mul x y ihx ihy => simp only [qsig, ihx, ihy]

theorem qsig_idemp_sum (Q : FinQuiver) (l : List Q.V) :
    qsig Q (PathExpr.sumList (l.map PathExpr.idemp)) = PathExpr.sumList (l.map PathExpr.idemp) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, PathExpr.sumList, qsig, ih]

theorem qsig_rho (Q : FinQuiver) : qsig Q (rhoExpr Q) = rhoExpr Q := by
  unfold rhoExpr
  generalize Q.arrows = l
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, PathExpr.sumList, qsig, qdsw, ih]

theorem qsig_path (Q : FinQuiver) {x y : PathExpr Q} (h : PathAlgRel Q x y) :
    PathAlgRel Q (qsig Q x) (qsig Q y) := by
  induction h with
  | refl x => exact PathAlgRel.refl _
  | symm _ ih => exact PathAlgRel.symm ih
  | trans _ _ ih1 ih2 => exact PathAlgRel.trans ih1 ih2
  | add_cong _ _ ih1 ih2 => exact PathAlgRel.add_cong ih1 ih2
  | neg_cong _ ih => exact PathAlgRel.neg_cong ih
  | mul_cong _ _ ih1 ih2 => exact PathAlgRel.mul_cong ih2 ih1
  | add_assoc x y z => exact PathAlgRel.add_assoc (qsig Q x) (qsig Q y) (qsig Q z)
  | zero_add x => exact PathAlgRel.zero_add (qsig Q x)
  | add_comm x y => exact PathAlgRel.add_comm (qsig Q x) (qsig Q y)
  | neg_add_cancel x => exact PathAlgRel.neg_add_cancel (qsig Q x)
  | mul_assoc x y z => exact PathAlgRel.symm (PathAlgRel.mul_assoc (qsig Q z) (qsig Q y) (qsig Q x))
  | one_mul x => exact PathAlgRel.mul_one (qsig Q x)
  | mul_one x => exact PathAlgRel.one_mul (qsig Q x)
  | left_distrib x y z => exact PathAlgRel.right_distrib (qsig Q y) (qsig Q z) (qsig Q x)
  | right_distrib x y z => exact PathAlgRel.left_distrib (qsig Q z) (qsig Q x) (qsig Q y)
  | idemp_mul_same v => exact PathAlgRel.idemp_mul_same v
  | idemp_mul_diff v w h => exact PathAlgRel.idemp_mul_diff w v (Ne.symm h)
  | idemp_sum_one => rw [qsig_idemp_sum]; exact PathAlgRel.idemp_sum_one
  | arrow_left_idemp a =>
    cases a with
    | inl x => exact PathAlgRel.arrow_right_idemp (Q := Q) (Sum.inr x)
    | inr x => exact PathAlgRel.arrow_right_idemp (Q := Q) (Sum.inl x)
  | arrow_right_idemp a =>
    cases a with
    | inl x => exact PathAlgRel.arrow_left_idemp (Q := Q) (Sum.inr x)
    | inr x => exact PathAlgRel.arrow_left_idemp (Q := Q) (Sum.inl x)

theorem qsig_pre (Q : FinQuiver) {x y : PathExpr Q} (h : PreprojRel Q x y) :
    PreprojRel Q (qsig Q x) (qsig Q y) := by
  induction h with
  | of_path h => exact PreprojRel.of_path (qsig_path Q h)
  | rho_zero => rw [qsig_rho]; exact PreprojRel.rho_zero
  | symm _ ih => exact PreprojRel.symm ih
  | trans _ _ ih1 ih2 => exact PreprojRel.trans ih1 ih2
  | add_cong _ _ ih1 ih2 => exact PreprojRel.add_cong ih1 ih2
  | neg_cong _ ih => exact PreprojRel.neg_cong ih
  | mul_cong _ _ ih1 ih2 => exact PreprojRel.mul_cong ih2 ih1

def qsigHom (Q : FinQuiver) : RingHom (preprojAlg Q) (oppositeRing (preprojAlg Q)) where
  toFun := @Quotient.lift _ _ (preprojSetoid Q) (fun x => Quotient.mk (preprojSetoid Q) (qsig Q x))
    (fun _ _ h => Quotient.sound (qsig_pre Q h))
  map_one := rfl
  map_add x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)
  map_mul x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)

def qsigHom' (Q : FinQuiver) : RingHom (oppositeRing (preprojAlg Q)) (preprojAlg Q) where
  toFun := @Quotient.lift _ _ (preprojSetoid Q) (fun x => Quotient.mk (preprojSetoid Q) (qsig Q x))
    (fun _ _ h => Quotient.sound (qsig_pre Q h))
  map_one := rfl
  map_add x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)
  map_mul x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem part1c (Q : FinQuiver) : Nonempty (RingIso (preprojAlg Q) (oppositeRing (preprojAlg Q))) :=
  ⟨⟨qsigHom Q, qsigHom' Q,
    fun a => Quotient.inductionOn a (fun x => congrArg (Quotient.mk (preprojSetoid Q)) (qsig_sig Q x)),
    fun a => Quotient.inductionOn a (fun x => congrArg (Quotient.mk (preprojSetoid Q)) (qsig_sig Q x))⟩⟩

/-! Part 2 -/

def qtlift (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier) :
    TensorExpr A M → B.Carrier
  | .ofA a => f.toFun a
  | .ofM m => g m
  | .add x y => B.add (qtlift A B M f g x) (qtlift A B M f g y)
  | .neg x => B.neg (qtlift A B M f g x)
  | .mul x y => B.mul (qtlift A B M f g x) (qtlift A B M f g y)

theorem qtlift_rel (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hadd : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hl : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hr : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a))
    {x y : TensorExpr A M} (h : TensorRel A M x y) : qtlift A B M f g x = qtlift A B M f g y := by
  induction h with
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 => simp only [qtlift]; rw [ih1, ih2]
  | neg_cong _ ih => simp only [qtlift]; rw [ih]
  | mul_cong _ _ ih1 ih2 => simp only [qtlift]; rw [ih1, ih2]
  | add_assoc x y z => simp only [qtlift]; exact B.add_assoc _ _ _
  | zero_add x => simp only [qtlift]; rw [qhom_zero f, B.zero_add]
  | add_comm x y => simp only [qtlift]; exact B.add_comm _ _
  | neg_add_cancel x => simp only [qtlift]; rw [qhom_zero f, B.neg_add_cancel]
  | mul_assoc x y z => simp only [qtlift]; exact B.mul_assoc _ _ _
  | one_mul x => simp only [qtlift]; rw [f.map_one, B.one_mul]
  | mul_one x => simp only [qtlift]; rw [f.map_one, B.mul_one]
  | left_distrib x y z => simp only [qtlift]; exact B.left_distrib _ _ _
  | right_distrib x y z => simp only [qtlift]; exact B.right_distrib _ _ _
  | ofA_add a b => exact f.map_add a b
  | ofA_mul a b => exact f.map_mul a b
  | ofM_add m n => exact hadd m n
  | ofM_lsmul a m => exact hl a m
  | ofM_rsmul m a => exact hr m a

def qtm (A : Ring0) (M : Bimod A) (e : TensorExpr A M) : (tensorAlg A M).Carrier :=
  Quotient.mk (tensorSetoid A M) e

theorem qt_ext {A B : Ring0} {M : Bimod A} (h1 h2 : RingHom (tensorAlg A M) B)
    (ga : ∀ a, h1.toFun ((tensorInA A M).toFun a) = h2.toFun ((tensorInA A M).toFun a))
    (gm : ∀ m, h1.toFun (tensorInM A M m) = h2.toFun (tensorInM A M m)) :
    ∀ x, h1.toFun x = h2.toFun x := by
  intro x
  refine Quotient.inductionOn x (fun e => ?_)
  show h1.toFun (qtm A M e) = h2.toFun (qtm A M e)
  induction e with
  | ofA a => exact ga a
  | ofM m => exact gm m
  | add x y ihx ihy =>
    show h1.toFun ((tensorAlg A M).add (qtm A M x) (qtm A M y)) =
      h2.toFun ((tensorAlg A M).add (qtm A M x) (qtm A M y))
    rw [h1.map_add, h2.map_add, ihx, ihy]
  | neg x ih =>
    show h1.toFun ((tensorAlg A M).neg (qtm A M x)) = h2.toFun ((tensorAlg A M).neg (qtm A M x))
    rw [qhom_neg h1, qhom_neg h2, ih]
  | mul x y ihx ihy =>
    show h1.toFun ((tensorAlg A M).mul (qtm A M x) (qtm A M y)) =
      h2.toFun ((tensorAlg A M).mul (qtm A M x) (qtm A M y))
    rw [h1.map_mul, h2.map_mul, ihx, ihy]

theorem qump : ∀ (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier),
      (∀ x y, g (M.add x y) = B.add (g x) (g y)) →
      (∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x)) →
      (∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) →
      ∃ h : RingHom (tensorAlg A M) B,
        ((∀ a, h.toFun ((tensorInA A M).toFun a) = f.toFun a) ∧
         (∀ m, h.toFun (tensorInM A M m) = g m)) ∧
        ∀ h' : RingHom (tensorAlg A M) B,
          (∀ a, h'.toFun ((tensorInA A M).toFun a) = f.toFun a) →
          (∀ m, h'.toFun (tensorInM A M m) = g m) →
          h' = h := by
  intro A B M f g hadd hl hr
  let h : RingHom (tensorAlg A M) B :=
    { toFun := @Quotient.lift _ _ (tensorSetoid A M) (qtlift A B M f g)
        (fun _ _ e => qtlift_rel A B M f g hadd hl hr e)
      map_one := f.map_one
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
      map_mul := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl) }
  refine ⟨h, ⟨fun a => rfl, fun m => rfl⟩, fun h' h1 h2 => ?_⟩
  apply qringHom_ext
  funext x
  exact qt_ext h' h h1 h2 x

theorem part2b {A B : Ring0} (φ : RingIso A B) (M : Bimod A) (N : Bimod B)
    (ψ : BimodIsoAlong φ M N) : Nonempty (RingIso (tensorAlg A M) (tensorAlg B N)) := by
  have inj : ∀ a b, ψ.toFun a = ψ.toFun b → a = b := fun a b h => by
    rw [← ψ.left_inv a, h, ψ.left_inv]
  have iadd : ∀ x y, ψ.invFun (N.add x y) = M.add (ψ.invFun x) (ψ.invFun y) := fun x y => by
    apply inj; rw [ψ.map_add, ψ.right_inv, ψ.right_inv, ψ.right_inv]
  have il : ∀ b y, ψ.invFun (N.lsmul b y) = M.lsmul (φ.invHom.toFun b) (ψ.invFun y) := fun b y => by
    apply inj; rw [ψ.map_lsmul, φ.right_inv, ψ.right_inv, ψ.right_inv]
  have ir : ∀ y b, ψ.invFun (N.rsmul y b) = M.rsmul (ψ.invFun y) (φ.invHom.toFun b) := fun y b => by
    apply inj; rw [ψ.map_rsmul, φ.right_inv, ψ.right_inv, ψ.right_inv]
  obtain ⟨F, ⟨Fa, Fm⟩, -⟩ := qump A (tensorAlg B N) M (qcomp (tensorInA B N) φ.toHom)
    (fun m => tensorInM B N (ψ.toFun m))
    (fun x y => by
      show tensorInM B N (ψ.toFun (M.add x y)) = _
      rw [ψ.map_add]; exact Quotient.sound (TensorRel.ofM_add (ψ.toFun x) (ψ.toFun y)))
    (fun a x => by
      show tensorInM B N (ψ.toFun (M.lsmul a x)) = _
      rw [ψ.map_lsmul]; exact Quotient.sound (TensorRel.ofM_lsmul (φ.toHom.toFun a) (ψ.toFun x)))
    (fun x a => by
      show tensorInM B N (ψ.toFun (M.rsmul x a)) = _
      rw [ψ.map_rsmul]; exact Quotient.sound (TensorRel.ofM_rsmul (ψ.toFun x) (φ.toHom.toFun a)))
  obtain ⟨G, ⟨Ga, Gm⟩, -⟩ := qump B (tensorAlg A M) N (qcomp (tensorInA A M) φ.invHom)
    (fun n => tensorInM A M (ψ.invFun n))
    (fun x y => by
      show tensorInM A M (ψ.invFun (N.add x y)) = _
      rw [iadd]; exact Quotient.sound (TensorRel.ofM_add (ψ.invFun x) (ψ.invFun y)))
    (fun a x => by
      show tensorInM A M (ψ.invFun (N.lsmul a x)) = _
      rw [il]; exact Quotient.sound (TensorRel.ofM_lsmul (φ.invHom.toFun a) (ψ.invFun x)))
    (fun x a => by
      show tensorInM A M (ψ.invFun (N.rsmul x a)) = _
      rw [ir]; exact Quotient.sound (TensorRel.ofM_rsmul (ψ.invFun x) (φ.invHom.toFun a)))
  refine ⟨⟨F, G, ?_, ?_⟩⟩
  · intro x
    exact qt_ext (qcomp G F) (qid _) (fun a => by
      show G.toFun (F.toFun ((tensorInA A M).toFun a)) = (tensorInA A M).toFun a
      rw [Fa]
      show G.toFun ((tensorInA B N).toFun (φ.toHom.toFun a)) = (tensorInA A M).toFun a
      rw [Ga]
      show (tensorInA A M).toFun (φ.invHom.toFun (φ.toHom.toFun a)) = (tensorInA A M).toFun a
      rw [φ.left_inv]) (fun m => by
      show G.toFun (F.toFun (tensorInM A M m)) = tensorInM A M m
      rw [Fm]
      show G.toFun (tensorInM B N (ψ.toFun m)) = tensorInM A M m
      rw [Gm]
      show tensorInM A M (ψ.invFun (ψ.toFun m)) = tensorInM A M m
      rw [ψ.left_inv]) x
  · intro y
    exact qt_ext (qcomp F G) (qid _) (fun b => by
      show F.toFun (G.toFun ((tensorInA B N).toFun b)) = (tensorInA B N).toFun b
      rw [Ga]
      show F.toFun ((tensorInA A M).toFun (φ.invHom.toFun b)) = (tensorInA B N).toFun b
      rw [Fa]
      show (tensorInA B N).toFun (φ.toHom.toFun (φ.invHom.toFun b)) = (tensorInA B N).toFun b
      rw [φ.right_inv]) (fun n => by
      show F.toFun (G.toFun (tensorInM B N n)) = tensorInM B N n
      rw [Gm]
      show F.toFun (tensorInM A M (ψ.invFun n)) = tensorInM B N n
      rw [Fm]
      show tensorInM B N (ψ.toFun (ψ.invFun n)) = tensorInM B N n
      rw [ψ.right_inv]) y

theorem part2c (A : Ring0) : Nonempty (RingIso (tensorAlg A (zeroBimod A)) A) := by
  obtain ⟨F, ⟨Fa, Fm⟩, -⟩ := qump A A (zeroBimod A) (qid A) (fun _ => A.zero)
    (fun _ _ => (A.zero_add A.zero).symm)
    (fun a _ => (r0_mul_zero A a).symm)
    (fun _ a => (r0_zero_mul A a).symm)
  refine ⟨⟨F, tensorInA A (zeroBimod A), ?_, fun a => Fa a⟩⟩
  intro x
  exact qt_ext (qcomp (tensorInA A (zeroBimod A)) F) (qid _) (fun a => by
    show (tensorInA A (zeroBimod A)).toFun (F.toFun ((tensorInA A (zeroBimod A)).toFun a)) =
      (tensorInA A (zeroBimod A)).toFun a
    rw [Fa]; rfl) (fun m => by
    show (tensorInA A (zeroBimod A)).toFun (F.toFun (tensorInM A (zeroBimod A) m)) =
      tensorInM A (zeroBimod A) m
    rw [Fm]
    have h : tensorInM A (zeroBimod A) m = (tensorAlg A (zeroBimod A)).mul
        (tensorAlg A (zeroBimod A)).zero (tensorInM A (zeroBimod A) m) :=
      Quotient.sound (TensorRel.ofM_lsmul A.zero m)
    rw [r0_zero_mul] at h
    rw [h]; rfl) x

/-! Part 3 -/

def qswI : RingHom boundAlgI boundAlgJ where
  toFun a := (⟨a.c1, a.cy, a.cx, a.csq⟩ : Bound4)
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def qswJ : RingHom boundAlgJ boundAlgI where
  toFun a := (⟨a.c1, a.cy, a.cx, a.csq⟩ : Bound4)
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem part3 : (∃ u : TwoLoop7,
        projBoundI.toFun u = boundAlgI.zero ∧ projBoundJ.toFun u ≠ boundAlgJ.zero) ∧
      (∀ u : TwoLoop7, projBoundI.toFun u = boundAlgI.zero → inArrowSq u) ∧
      (∀ u : TwoLoop7, projBoundJ.toFun u = boundAlgJ.zero → inArrowSq u) ∧
      Nonempty (RingIso boundAlgI boundAlgJ) :=
  ⟨⟨⟨false, false, false, true, false, false, false⟩, rfl,
      fun h => absurd (congrArg Bound4.csq h) (by decide)⟩,
    fun _ h => ⟨congrArg Bound4.c1 h, congrArg Bound4.cx h, congrArg Bound4.cy h⟩,
    fun _ h => ⟨congrArg Bound4.c1 h, congrArg Bound4.cx h, congrArg Bound4.cy h⟩,
    ⟨⟨qswI, qswJ, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-! Part 4 -/

theorem qproj_of_gen {A : Ring0} (P : LeftMod A) (g : P.Carrier) (rep : P.Carrier → A.Carrier)
    (h1 : ∀ u v, rep (P.add u v) = A.add (rep u) (rep v))
    (h2 : ∀ a u, rep (P.smul a u) = A.mul a (rep u))
    (h3 : ∀ u, P.smul (rep u) g = u) : IsProjectiveMod P := by
  intro L M ses
  obtain ⟨y, hy⟩ := ses.p_surj g
  refine ⟨⟨fun u => M.smul (rep u) y, ?_, ?_⟩, ?_⟩
  · intro u v
    show M.smul (rep (P.add u v)) y = M.add (M.smul (rep u) y) (M.smul (rep v) y)
    rw [h1, M.add_smul]
  · intro a u
    show M.smul (rep (P.smul a u)) y = M.smul a (M.smul (rep u) y)
    rw [h2, M.mul_smul]
  · intro z
    show ses.p.toFun (M.smul (rep z) y) = z
    rw [ses.p.map_smul, hy, h3]

def qphiA (a : Bool × Bool) : DualFuncA where
  toFun s := xor (s.1 && a.2) (s.2 && a.1)
  map_add x y := by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    cases a1 <;> cases a2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem qdfa_ext (φ ψ : DualFuncA) (h : ∀ s, φ.toFun s = ψ.toFun s) : φ = ψ := by
  obtain ⟨f, hf⟩ := φ
  obtain ⟨g, hg⟩ := ψ
  have e : f = g := funext h
  subst e
  rfl

theorem qdfa_val (φ : DualFuncA) (a b : Bool) :
    φ.toFun (a, b) = xor (a && φ.toFun (true, false)) (b && φ.toFun (false, true)) := by
  have h0 : φ.toFun (false, false) = false := by
    have h := φ.map_add (false, false) (false, false)
    change φ.toFun (false, false) = xor (φ.toFun (false, false)) (φ.toFun (false, false)) at h
    rw [Bool.xor_self] at h
    exact h
  have h3 : φ.toFun (true, true) = xor (φ.toFun (true, false)) (φ.toFun (false, true)) :=
    φ.map_add (true, false) (false, true)
  cases a <;> cases b
  · rw [h0]; cases φ.toFun (true, false) <;> cases φ.toFun (false, true) <;> rfl
  · cases φ.toFun (true, false) <;> cases φ.toFun (false, true) <;> rfl
  · cases φ.toFun (true, false) <;> cases φ.toFun (false, true) <;> rfl
  · rw [h3]; cases φ.toFun (true, false) <;> cases φ.toFun (false, true) <;> rfl

def qinvF (φ : DualFuncA) : Bool × Bool := (φ.toFun (false, true), φ.toFun (true, false))

theorem qinvF_phiA (c : Bool × Bool) : qinvF (qphiA c) = c := by
  obtain ⟨c1, c2⟩ := c
  cases c1 <;> cases c2 <;> rfl

theorem qphiA_invF (φ : DualFuncA) : qphiA (qinvF φ) = φ := by
  apply qdfa_ext
  intro s
  obtain ⟨a, b⟩ := s
  show xor (a && φ.toFun (true, false)) (b && φ.toFun (false, true)) = φ.toFun (a, b)
  exact (qdfa_val φ a b).symm

theorem qphiA_smul (r c : Bool × Bool) :
    dualNumDualMod.smul r (qphiA c) = qphiA (dualNumRing.mul r c) := by
  apply qdfa_ext
  intro s
  obtain ⟨r1, r2⟩ := r
  obtain ⟨c1, c2⟩ := c
  obtain ⟨s1, s2⟩ := s
  cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;> cases s1 <;> cases s2 <;> rfl

theorem qinvF_smul (r : Bool × Bool) (φ : DualFuncA) :
    qinvF (dualNumDualMod.smul r φ) = dualNumRing.mul r (qinvF φ) :=
  (congrArg (fun ψ => qinvF (dualNumDualMod.smul r ψ)) (qphiA_invF φ).symm).trans
    ((congrArg qinvF (qphiA_smul r (qinvF φ))).trans (qinvF_phiA _))

def qisoHom : ModHom dualNumRegMod dualNumDualMod where
  toFun := qphiA
  map_add x y := by
    apply qdfa_ext
    intro s
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain ⟨s1, s2⟩ := s
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases s1 <;> cases s2 <;> rfl
  map_smul a x := (qphiA_smul a x).symm

def qisoInv : ModHom dualNumDualMod dualNumRegMod where
  toFun := qinvF
  map_add _ _ := rfl
  map_smul r φ := qinvF_smul r φ

theorem iso4a : Nonempty (ModIso dualNumRegMod dualNumDualMod) :=
  ⟨⟨qisoHom, qisoInv, qinvF_phiA, qphiA_invF⟩⟩

theorem proj4a : IsProjectiveMod dualNumDualMod :=
  qproj_of_gen dualNumDualMod (qphiA (true, false)) qinvF (fun _ _ => rfl)
    (fun r φ => qinvF_smul r φ)
    (fun φ => by
      show dualNumDualMod.smul (qinvF φ) (qphiA (true, false)) = φ
      rw [qphiA_smul]
      rw [show dualNumRing.mul (qinvF φ) (true, false) = qinvF φ from dualNumRing.mul_one _]
      exact qphiA_invF φ)

theorem nonsplit4a : ¬ dualNumNonSplitSES.Splits := by
  rintro ⟨s, hs⟩
  have h0 : s.toFun false = (false, false) := s.map_smul (false, false) true
  have h1 : s.toFun false = (false, xor false (s.toFun true).1) := s.map_smul (false, true) true
  have h2 : (s.toFun true).1 = true := hs true
  rw [h2, h0] at h1
  exact absurd (congrArg Prod.snd h1) (by decide)

theorem projP1 : IsProjectiveMod a3P1 :=
  qproj_of_gen a3P1 (true, false) (fun u => (⟨u.1, false, false, u.2, false⟩ : BoundA3))
    (fun _ _ => rfl)
    (fun a u => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := a
      obtain ⟨u1, u2⟩ := u
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases u1 <;> cases u2 <;> rfl)
    (fun u => by
      obtain ⟨u1, u2⟩ := u
      cases u1 <;> cases u2 <;> rfl)

theorem projP2 : IsProjectiveMod a3P2 :=
  qproj_of_gen a3P2 (true, false) (fun u => (⟨false, u.1, false, false, u.2⟩ : BoundA3))
    (fun _ _ => rfl)
    (fun a u => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := a
      obtain ⟨u1, u2⟩ := u
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases u1 <;> cases u2 <;> rfl)
    (fun u => by
      obtain ⟨u1, u2⟩ := u
      cases u1 <;> cases u2 <;> rfl)

theorem projP3 : IsProjectiveMod a3P3 :=
  qproj_of_gen a3P3 true (fun u => (⟨false, false, u, false, false⟩ : BoundA3))
    (fun _ _ => rfl)
    (fun a u => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := a
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases u <;> rfl)
    (fun u => by cases u <;> rfl)

theorem nonsplit4b : ¬ a3ResSES2.Splits := by
  rintro ⟨s, hs⟩
  have h0 : s.toFun false = (false, false) := s.map_smul ⟨false, false, false, false, false⟩ true
  have h1 : s.toFun false = (false, xor false (s.toFun true).1) :=
    s.map_smul ⟨false, false, false, false, true⟩ true
  have h2 : (s.toFun true).1 = true := hs true
  rw [h2, h0] at h1
  exact absurd (congrArg Prod.snd h1) (by decide)

end OMA.S_mo_234456.Aux

theorem OMA.solution : type_of% @OMA.S_mo_234456.main := by
  refine ⟨fun Q => ⟨OMA.S_mo_234456.Aux.part1a Q, fun R f => OMA.S_mo_234456.Aux.part1b Q R f,
      OMA.S_mo_234456.Aux.part1c Q⟩,
    OMA.S_mo_234456.Aux.qump,
    fun φ M N ψ => OMA.S_mo_234456.Aux.part2b φ M N ψ,
    OMA.S_mo_234456.Aux.part2c,
    OMA.S_mo_234456.Aux.part3,
    ⟨OMA.S_mo_234456.Aux.iso4a, OMA.S_mo_234456.Aux.proj4a, OMA.S_mo_234456.Aux.nonsplit4a⟩,
    OMA.S_mo_234456.Aux.projP1, OMA.S_mo_234456.Aux.projP2, OMA.S_mo_234456.Aux.projP3,
    OMA.S_mo_234456.a3ResSES1.exact, OMA.S_mo_234456.Aux.nonsplit4b⟩
