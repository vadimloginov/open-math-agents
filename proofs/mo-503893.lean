import OMAStatements.S_mo_503893
import Mathlib

-- Problem: mo-503893
-- Upstream: https://mathoverflow.net/questions/503893
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_503893
namespace OMA.Aux_mo_503893

theorem alb (C : VarCat) (D : ModuliDetData C) :
    (∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p) ∧ IsAlbanese C D.det := by
  have sur : ∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p := by
    intro p
    obtain ⟨m, hm⟩ := D.divisible_r (D.shiftInv p)
    exact ⟨D.cover D.baseFiber m, by rw [D.det_cover, hm, D.shift_right]⟩
  refine ⟨sur, D.P_abelian, ?_⟩
  intro A ha f
  have he : ∀ m e e', C.eval f (D.cover e m) = C.eval f (D.cover e' m) := by
    intro m e e'
    obtain ⟨s, hs⟩ := D.slice_hom m
    simpa only [C.eval_comp, hs] using
      C.ratConn_to_abelian_const D.F_ratConn ha (C.comp f s) e e'
  obtain ⟨g, hg⟩ := D.descend_isogeny A ha f he (by
    intro m xi hx
    rw [he _ _ (D.twistF xi D.baseFiber), D.cover_torsion _ _ _ hx])
  constructor
  · refine ⟨g, C.hom_ext ?_⟩
    intro x
    obtain ⟨e, m, rfl⟩ := D.cover_surj x
    rw [C.eval_comp, D.det_cover, hg, he m D.baseFiber e]
  · intro u v hu hv
    apply C.hom_ext
    intro p
    obtain ⟨x, rfl⟩ := sur p
    rw [← C.eval_comp, ← C.eval_comp, hu, hv]

theorem cancel (C : VarCat) {M P N Q : C.Obj}
    {p : C.Hom M P} {q : C.Hom N Q} {u : C.Hom M N} {v : C.Hom N M}
    {a : C.Hom P Q} {b : C.Hom Q P} (hp : IsAlbanese C p)
    (ha : C.comp a p = C.comp q u) (hb : C.comp b q = C.comp p v)
    (h : C.comp v u = C.id M) : C.comp b a = C.id P := by
  apply (hp.2 P hp.1 p).2
  · apply C.hom_ext
    intro x
    rw [C.eval_comp, C.eval_comp, ← C.eval_comp a p, ha, C.eval_comp,
      ← C.eval_comp b q, hb, C.eval_comp, ← C.eval_comp v u, h, C.eval_id]
  · apply C.hom_ext
    intro x
    rw [C.eval_comp, C.eval_id]

theorem square (C : VarCat) {M P N Q : C.Obj}
    (p : C.Hom M P) (q : C.Hom N Q) (u : C.Hom M N)
    (hp : IsAlbanese C p) (hq : IsAlbanese C q) (hu : IsIso C u) :
    ∃ a : C.Hom P Q, C.comp a p = C.comp q u ∧ IsIso C a ∧
      ∀ a', C.comp a' p = C.comp q u → a' = a := by
  obtain ⟨v, h, k⟩ := hu
  obtain ⟨⟨a, ha⟩, uniq⟩ := hp.2 Q hq.1 (C.comp q u)
  obtain ⟨b, hb⟩ := (hq.2 P hp.1 (C.comp p v)).1
  exact ⟨a, ha, ⟨b, cancel C hp ha hb h, cancel C hq hb ha k⟩,
    fun a' h' => uniq a' a h' ha⟩

abbrev cat (O : Type) (T : O → Type) (R : ∀ i, T i → T i → Prop) : VarCat where
  Obj := O
  pt := T
  Hom i j := {f : T i → T j // ∀ x y, R i x y → R j (f x) (f y)}
  eval f := f.val
  id _ := ⟨id, fun _ _ h => h⟩
  comp g f := ⟨g.val ∘ f.val, fun x y h => g.property _ _ (f.property x y h)⟩
  eval_id _ := rfl
  eval_comp _ _ _ := rfl
  hom_ext h := Subtype.ext (funext h)
  IsAbelian i := ∀ x y, R i x y → x = y
  IsRatConn i := ∀ x y, R i x y
  ratConn_to_abelian_const h k f x y := k _ _ (f.property x y (h x y))

abbrev J := AddCircle (1 : ℚ)

abbrev grp : AbelianGrp :=
  ⟨J, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_neg_cancel, add_comm⟩

lemma twice (x : J) : zsmul grp 2 x = x + x := by
  change 0 + x + x = x + x
  rw [zero_add]

lemma divTwo (x : J) : ∃ y : J, y + y = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨↑(a / 2), ?_⟩
  rw [← AddCircle.coe_add, show a / 2 + a / 2 = a by ring]

lemma tors : ∃ x : grp.carrier, x ≠ grp.zero ∧ IsTorsion grp 2 x := by
  refine ⟨((1 / 2 : ℚ) : J), ?_, ?_⟩
  · change ((1 / 2 : ℚ) : J) ≠ 0
    rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℚ) ∈ Set.Ico 0 1)]
    norm_num
  · unfold IsTorsion
    rw [twice, ← AddCircle.coe_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
    exact AddCircle.coe_period _

abbrev pts : ConcreteObj → Type
  | .fiber => Bool
  | .mod _ => Bool × J
  | .jac | .pic _ => J

abbrev rel : ∀ i, pts i → pts i → Prop
  | .fiber => fun _ _ => True
  | .mod _ => fun x y => x.2 = y.2
  | .jac | .pic _ => Eq

abbrev model := cat ConcreteObj pts rel

abbrev dataD (d : QModZ) : ModuliDetData model where
  rank := 2
  M := ConcreteObj.mod d
  P := ConcreteObj.pic d
  F := ConcreteObj.fiber
  J := ConcreteObj.jac
  P_abelian := fun _ _ h => h
  F_ratConn := fun _ _ => trivial
  baseFiber := false
  Jgrp := grp
  J_carrier := rfl
  divisible_r := by
    intro y
    obtain ⟨m, hm⟩ := divTwo y
    exact ⟨m, (twice m).trans hm⟩
  shift := fun (x : J) => x + (d.val : J)
  shiftInv := fun (x : J) => x - (d.val : J)
  shift_left := fun (x : J) => add_sub_cancel_right x _
  shift_right := fun (x : J) => sub_add_cancel x _
  det := ⟨fun (x : Bool × J) => x.2, fun _ _ h => h⟩
  cover := fun e (m : J) => (e, m + m + (d.val : J))
  cover_surj := by
    rintro ⟨e, y⟩
    obtain ⟨m, hm⟩ := divTwo (y - (d.val : J))
    exact ⟨e, m, congrArg (fun z : J => (e, z)) ((eq_sub_iff_add_eq).mp hm)⟩
  det_cover := by
    intro e m
    rw [twice]
  twistF := fun _ e => e
  cover_torsion := by
    intro e m xi h
    have hx : (xi : J) + xi = 0 := (twice xi).symm.trans h
    change (e, ((m : J) + xi) + (m + xi) + (d.val : J)) = (e, (m : J) + m + (d.val : J))
    rw [add_add_add_comm (m : J) xi, hx, add_zero]
  slice_hom := fun m => ⟨⟨fun e => (e, (m : J) + m + (d.val : J)), fun _ _ _ => rfl⟩,
    fun _ => rfl⟩
  descend_isogeny := by
    intro A _ f _ _
    refine ⟨⟨fun y => f.val (false, y), ?_⟩, ?_⟩
    · intro x y h
      exact f.property _ _ h
    · intro m
      rw [twice]

abbrev prodPts : ProdObj → Type
  | .base => Bool
  | .total => Bool × Bool

abbrev prodCat := cat ProdObj prodPts (fun _ => Eq)

end OMA.Aux_mo_503893

open OMA.Aux_mo_503893

theorem OMA.solution : type_of% @OMA.S_mo_503893.main := by
  refine ⟨?_, square, ?_, ?_, ?_⟩
  · intro C D
    refine ⟨?_, alb C D⟩
    intro A ha f x y h
    obtain ⟨g, rfl⟩ := ((alb C D).2.2 A ha f).1
    rw [C.eval_comp, C.eval_comp, h]
  · intro C M P Q p q hp hq
    have h : IsIso C (C.id M) := by
      have e : C.comp (C.id M) (C.id M) = C.id M := by
        apply C.hom_ext
        intro x
        rw [C.eval_comp, C.eval_id]
      exact ⟨_, e, e⟩
    have k := square C p q (C.id M) hp hq h
    rwa [show C.comp q (C.id M) = q by
      apply C.hom_ext
      intro x
      rw [C.eval_comp, C.eval_id]] at k
  · let d : QModZ := ⟨1/3, by norm_num, by norm_num⟩
    let e : QModZ := ⟨1/5, by norm_num, by norm_num⟩
    refine ⟨model, rfl, d, e, dataD d, dataD e, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      tors, ?_, ?_, (alb _ _).2, (alb _ _).2⟩
    · intro h
      have k := congrArg QModZ.val h
      norm_num [d, e] at k
    · exact ⟨(false, (0 : J)), (true, (0 : J)), fun h => Bool.false_ne_true
        (congrArg (Prod.fst : Bool × J → Bool) h), rfl⟩
    · exact ⟨⟨id, fun _ _ h => h⟩, ⟨id, fun _ _ h => h⟩, rfl, rfl⟩
  · refine ⟨prodCat, rfl, ⟨Prod.snd, fun _ _ h => congrArg Prod.snd h⟩,
      fun _ _ h => h, ?_⟩
    intro h
    obtain ⟨g, hg⟩ := (h.2 ProdObj.base h.1
      ⟨Prod.fst, fun _ _ k => congrArg Prod.fst k⟩).1
    have he (b : Bool) : g.val false = b :=
      congrArg (fun f : prodCat.Hom ProdObj.total ProdObj.base => f.val (b, false)) hg
    exact Bool.false_ne_true ((he false).symm.trans (he true))
