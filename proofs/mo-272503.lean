import OMAStatements.S_mo_272503
import Mathlib

-- Problem: mo-272503
-- Upstream: https://mathoverflow.net/questions/272503
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_272503
open OMA.S_mo_272503

theorem strictIso {k L : Type} [Field k] [Field L] {s : k →+* L}
    {X : FieldStack k} {x : X.Obj L s} {F : Subfield L}
    (h : IsFieldOfDef X x F) : IsIsoFieldOfDef X x F := by
  obtain ⟨t, ht, y, ⟨e⟩⟩ := h
  refine ⟨t, ht, y, L, inferInstance, s, RingHom.id L, RingHom.id_comp s, ?_⟩
  exact ⟨X.isoTrans e (X.isoSymm (X.pullId x))⟩

theorem compareMaps {k L K F E : Type} [Field k] [Field L] [Field K] [Field F] [Field E]
    {s : k →+* L} {t : k →+* K} {u : k →+* F} {v : k →+* E}
    {X : FieldStack k} {x : X.Obj L s} (G : ResidualGerbe X x K t)
    (hx : G.inGerbe x) (y : X.Obj F u)
    (f : F →+* E) (hf : f.comp u = v) (g : L →+* E) (hg : g.comp s = v)
    (e : X.Iso (X.pull f hf y) (X.pull g hg x)) :
    ∃ hy : G.inGerbe y, f.comp (G.resMap y hy) = g.comp (G.resMap x hx) := by
  have hy := G.mem_of_samePoint y ⟨E, inferInstance, v, f, hf, g, hg, ⟨e⟩⟩
  have ha := G.mem_of_samePoint (X.pull f hf y)
    ⟨E, inferInstance, v, RingHom.id E, RingHom.id_comp v, g, hg,
      ⟨X.isoTrans (X.pullId _) e⟩⟩
  have hb := G.mem_of_samePoint (X.pull g hg x)
    ⟨E, inferInstance, v, RingHom.id E, RingHom.id_comp v, g, hg, ⟨X.pullId _⟩⟩
  exact ⟨hy, (G.resMap_pull f hf y hy ha).symm.trans
    ((G.resMap_iso ha hb e).trans (G.resMap_pull g hg x hx hb))⟩

def mm {F E : Type} [Field F] [Field E] (f : F →+* E) (m : Mat2 F) : Mat2 E :=
  ⟨f m.a, f m.b, f m.c, f m.d⟩

def qm {F E : Type} [Field F] [Field E] (f : F →+* E) (z : QuatObj F) : QuatObj E where
  I := mm f z.I
  J := mm f z.J
  hI := by simpa [mm, Mat2.mul] using congrArg (mm f) z.hI
  hJ := by simpa [mm, Mat2.mul] using congrArg (mm f) z.hJ
  hIJ := by simpa [mm, Mat2.mul, Mat2.add] using congrArg (mm f) z.hIJ

def stack : FieldStack ℚ where
  Obj F _ _ := QuatObj F
  Iso _ _ := Unit
  isoRefl _ := ()
  isoSymm _ := ()
  isoTrans _ _ := ()
  pull f _ := qm f
  pullIso := by intros; exact ()
  pullId _ := ()
  pullComp _ _ _ _ _ := ()

def gerbe {L : Type} [Field L] {s : ℚ →+* L} (x : stack.Obj L s) :
    ResidualGerbe stack x ℚ (RingHom.id ℚ) where
  inGerbe _ := True
  mem_of_samePoint _ _ := trivial
  resMap {_F} _ {u} _ _ := u
  resMap_base _ _ := RingHom.comp_id _
  resMap_pull _ h _ _ _ := h.symm
  resMap_iso _ _ _ := rfl

theorem impossible (z : QuatObj ℚ) : False := by
  obtain ⟨⟨a,b,c,d⟩, ⟨p,q,r,s⟩, h, j, k⟩ := z
  simp only [Mat2.mul, Mat2.add, Mat2.mk.injEq] at h j k
  have eq : (a*r-p*c)^2 + c^2 + r^2 = 0 := by
    linear_combination r^2 * h.1 + c^2 * j.1 - c*r * k.1
  have hc : c = 0 := by nlinarith [sq_nonneg (a*r-p*c), sq_nonneg r]
  have := h.1
  rw [hc, mul_zero] at this
  nlinarith

noncomputable section

def equivQi : Qi ≃ QuadraticAlgebra ℚ (-1) 0 where
  toFun x := ⟨x.re, x.im⟩
  invFun x := ⟨x.re, x.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance factQi : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r => by nlinarith⟩

local instance qiField : Field Qi := equivQi.field

def base : ℚ →+* Qi where
  toFun a := ⟨a,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by change Qi.mk _ 0 = Qi.mk (a+b) (0+0); simp
  map_mul' a b := by
    change Qi.mk (a*b) 0 = Qi.mk (a*b + -1*0*0) (a*0+0*b+0*0*0)
    simp

def ii : Qi := ⟨0,1⟩

theorem mulQ (a b c d : ℚ) : Qi.mk a b * Qi.mk c d =
    Qi.mk (a*c + -1*b*d) (a*d+b*c+0*b*d) := rfl

theorem addQ (a b c d : ℚ) : Qi.mk a b + Qi.mk c d =
    Qi.mk (a+c) (b+d) := rfl

theorem iiSq : ii * ii = -1 := by
  change Qi.mk 0 1 * Qi.mk 0 1 = Qi.mk (-1) (-0)
  rw [mulQ]
  norm_num

def point : QuatObj Qi where
  I := ⟨ii,0,0,-ii⟩
  J := ⟨0,1,-1,0⟩
  hI := by simp [Mat2.mul, iiSq]
  hJ := by simp [Mat2.mul]
  hIJ := by simp [Mat2.mul, Mat2.add]

def conjQ : Qi →+* Qi where
  toFun x := ⟨x.re,-x.im⟩
  map_zero' := by change Qi.mk 0 (-0) = Qi.mk 0 0; simp
  map_one' := by change Qi.mk 1 (-0) = Qi.mk 1 0; simp
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [addQ, add_comm]
  map_mul' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [mulQ]
    ring

theorem allMem (F : Subfield Qi) (s : ℚ →+* F) (hs : F.subtype.comp s = base)
    (z : QuatObj F) (x : Qi) : x ∈ F := by
  have hb (a : ℚ) : Qi.mk a 0 ∈ F := by
    change base a ∈ F
    rw [← hs]
    exact (s a).property
  have hex : ∃ y : F, (y.val).im ≠ 0 := by
    by_contra! h
    let f : F →+* ℚ := {
      toFun := fun y => y.val.re
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun y w => by
        change y.val.re * w.val.re + -1*y.val.im*w.val.im = _
        rw [h y, mul_zero, zero_mul, add_zero] }
    exact impossible (qm f z)
  obtain ⟨⟨⟨a,b⟩,hy⟩,hne⟩ := hex
  change b ≠ 0 at hne
  obtain ⟨c,d⟩ := x
  have hm := F.add_mem (hb (c-a*(d/b))) (F.mul_mem hy (hb (d/b)))
  rw [mulQ, addQ] at hm
  convert hm using 1
  simp
  field_simp

end
end OMA.Aux_mo_272503

open OMA.S_mo_272503 OMA.Aux_mo_272503

theorem OMA.solution : type_of% @OMA.S_mo_272503.main := by
  constructor
  · intro k L K _ _ _ s t X x G
    have hx := G.mem_of_samePoint x
      ⟨L, inferInstance, s, RingHom.id L, RingHom.id_comp s,
        RingHom.id L, RingHom.id_comp s, ⟨X.isoRefl _⟩⟩
    let i := G.resMap x hx
    have hi : i.comp t = s := G.resMap_base x hx
    have sub : Set.range i ⊆ isoFieldIntersection X x := by
      rintro _ ⟨a,rfl⟩ F ⟨u,hu,y,E,inst,v,g,hg,⟨e⟩⟩
      obtain ⟨hy, eq⟩ := compareMaps G hx y (g.comp F.subtype)
        (by rw [RingHom.comp_assoc, hu, hg]) g hg e
      have ha : (G.resMap y hy a).val = i a :=
        g.injective (DFunLike.congr_fun eq a)
      rw [← ha]
      exact (G.resMap y hy a).property
    refine ⟨i, i.injective, hi, sub, fun _ h F hf => h F (strictIso hf), ?_, ?_⟩
    · rintro _ ⟨a,rfl⟩ f _ hf ⟨e⟩
      obtain ⟨_,eq⟩ := compareMaps G hx x f hf (RingHom.id L) (RingHom.id_comp s)
        (X.isoTrans e (X.isoSymm (X.pullId x)))
      exact DFunLike.congr_fun eq a
    · rintro ⟨y,E,inst,v,g,hg,hgi,⟨e⟩⟩
      apply Set.Subset.antisymm sub
      intro a ha
      let u := i.rangeRestrictField.comp t
      have hu : i.fieldRange.subtype.comp u = s := hi
      refine ha i.fieldRange ⟨u, hu, X.pull i.rangeRestrictField rfl y,
        E, inst, v, g, hg, ⟨?_⟩⟩
      exact X.isoTrans (X.pullComp i.rangeRestrictField rfl (g.comp i.fieldRange.subtype)
        (by rw [RingHom.comp_assoc, hu, hg]) y) e
  · let _ := qiField
    let x : stack.Obj Qi base := point
    have H (a : Qi) : a ∈ isoFieldIntersection stack x := by
      rintro F ⟨s,hs,z,_⟩
      exact allMem F s hs z a
    have D (a : Qi) : a ∈ fieldOfModuliDef stack x :=
      fun F h => H a F (strictIso h)
    have hn : ii ∉ Set.range base := by
      rintro ⟨a,ha⟩
      have h : (0 : ℚ) = 1 := congrArg Qi.im ha
      exact zero_ne_one h
    refine ⟨qiField, base, stack, x, gerbe x, fun _ _ _ => rfl, base.injective,
      ⟨fun a _ => H a, fun h => hn (h (H ii))⟩,
      ⟨fun a _ => D a, fun h => hn (h (D ii))⟩,
      Set.eq_univ_of_forall H, Set.eq_univ_of_forall D, ?_⟩
    ext a
    constructor
    · intro h
      have inv : Function.Involutive conjQ := by
        rintro ⟨b,c⟩
        change Qi.mk b (- -c) = _
        rw [neg_neg]
      have hb : conjQ.comp base = base := by
        ext b
        change Qi.mk b (-0) = Qi.mk b 0
        rw [neg_zero]
      have he := h conjQ inv.bijective hb ⟨()⟩
      obtain ⟨b,c⟩ := a
      have hc : -c = c := congrArg Qi.im he
      refine ⟨b, ?_⟩
      change Qi.mk b 0 = Qi.mk b c
      rw [show c = 0 by linarith]
    · rintro ⟨b,rfl⟩ f _ hf _
      exact DFunLike.congr_fun hf b
