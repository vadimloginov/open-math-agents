import OMAStatements.S_mo_425376
import Mathlib

-- Problem: mo-425376
-- Upstream: https://mathoverflow.net/questions/425376
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_425376
open OMA.S_mo_425376
universe v

def bad : Cat.{v} 1 where
  C := ULift.{v} Bool
  s i x := if i = 0 then ⟨false⟩ else x
  t i x := if i = 0 then ⟨false⟩ else x
  m i x y := if i = 0 then ⟨x.down || y.down⟩ else x
  top := by intro i hi x; simp [show i ≠ 0 by omega]
  glob := by
    intro i j x
    cases i <;> cases j <;> simp [min_def]; split <;> simp_all
  unit := by intro i x; cases i <;> simp
  ends := by intro i x y h; cases i <;> simp_all
  assoc := by intro i x y z _ _; cases i <;> simp [Bool.or_assoc]
  faces := by intro i j h x y _; simp [show j ≠ 0 by omega]
  exchange := by intro i j h a b c d _ _ _ _; simp [show j ≠ 0 by omega]

def pairCat (α : Type v) : Cat.{v} 1 where
  C := α × α
  s i x := if i = 0 then (x.1,x.1) else x
  t i x := if i = 0 then (x.2,x.2) else x
  m i x y := if i = 0 then (x.1,y.2) else x
  top := by intro i hi x; simp [show i ≠ 0 by omega]
  glob := by
    intro i j x
    cases i <;> cases j <;> simp [min_def]; split <;> simp_all
  unit := by intro i x; cases i <;> simp
  ends := by intro i x y h; cases i <;> simp_all
  assoc := by intro i x y z _ _; cases i <;> simp
  faces := by intro i j h x y _; simp [show j ≠ 0 by omega]
  exchange := by intro i j h a b c d _ _ _ _; simp [show j ≠ 0 by omega]

def constMap (X : Cat.{v} 1) {α : Type v} (a : α) : Hom X (pairCat α) where
  f _ := (a,a)
  faces := by intro i x; cases i <;> exact ⟨rfl,rfl⟩
  comp := by intro i x y _; cases i <;> rfl

abbrev D := ULift.{v} Bool
def zero : D.{v} := ⟨false⟩
def one : D.{v} := ⟨true⟩
abbrev pt := pairCat PUnit.{v+1}
abbrev interval := pairCat D.{v}
def inc := constMap pt.{v} zero

theorem faithful {U V : Cat.{v} 1} {p : Hom U V} (hp : covers p (fun _ => Eq))
    {a b : U.C} (hs : U.s 0 a = U.s 0 b) (ht : U.t 0 a = U.t 0 b)
    (he : p.f a = p.f b) : a = b := by
  obtain ⟨c, ⟨_, h1, h2⟩, _⟩ := hp.2 1 le_rfl a b (U.top 1 le_rfl a).1
    (U.top 1 le_rfl b).1 (by intro j hj; obtain rfl : j = 0 := (by omega); exact ⟨hs,ht⟩)
    (p.f a) ⟨(V.top 2 (by decide) _).1, (V.top 1 le_rfl _).1,
      (V.top 1 le_rfl _).2.trans he⟩
  rw [(U.top 1 le_rfl c).1] at h1
  rw [(U.top 1 le_rfl c).2] at h2
  exact h1.symm.trans h2

theorem cof : cofibration inc.{v} := by
  intro U V p hp g h comm
  let e : pt.{v}.C := (PUnit.unit,PUnit.unit)
  have gs : U.s 0 (g.f e) = g.f e := (g.faces 0 e).1.symm
  have obj (x : D.{v}) : ∃ a, U.s 0 a = a ∧ p.f a = h.f (x,x) ∧
      (x = zero → a = g.f e) := by
    by_cases hx : x = zero
    · subst x
      exact ⟨_, gs, congrFun comm e, fun _ => rfl⟩
    obtain ⟨a, ha, hb⟩ := hp.1 (h.f (x,x)) (h.faces 0 (x,x)).1.symm
    exact ⟨a, ha, hb, fun he => (hx he).elim⟩
  choose o os op og using obj
  have arr (x y : D.{v}) : ∃ a, U.s 0 a = o x ∧ U.t 0 a = o y ∧
      p.f a = h.f (x,y) := by
    obtain ⟨a, ⟨_, ha, hb⟩, hc⟩ := hp.2 0 (by decide) (o x) (o y) (os x) (os y)
      (by intro j hj; omega) (h.f (x,y))
      ⟨(V.top 1 le_rfl _).1, (h.faces 0 (x,y)).1.symm.trans (op x).symm,
        (h.faces 0 (x,y)).2.symm.trans (op y).symm⟩
    exact ⟨a, ha, hb, hc⟩
  choose f fs ft fp using arr
  have diag (x : D.{v}) : f x x = o x := by
    apply faithful hp
    · rw [fs, os]
    · rw [ft]
      symm
      simpa [os] using (U.glob 0 0 (o x)).2.2.2
    · rw [fp, op]
  refine ⟨{ f := fun z => f z.1 z.2
            faces := ?_
            comp := ?_ }, ?_, ?_⟩
  · rintro (_ | i) ⟨x,y⟩
    · exact ⟨(diag x).trans (fs x y).symm, (diag y).trans (ft x y).symm⟩
    · exact ⟨(U.top _ (by omega) (f x y)).1.symm, (U.top _ (by omega) (f x y)).2.symm⟩
  · rintro (_ | i) ⟨x,y⟩ ⟨z,w⟩ he
    · have hy : y = z := congrArg Prod.fst he
      subst z
      have hc := (ft x y).trans (fs y w).symm
      change f x w = U.m 0 (f x y) (f y w)
      apply faithful hp
      · rw [(U.ends _ _ _ hc).1, fs, fs]
      · rw [(U.ends _ _ _ hc).2, ft, ft]
      · rw [p.comp _ _ _ hc, fp, fp, fp]
        exact h.comp 0 (x,y) (y,w) rfl
    · change (x,y) = (z,w) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ((U.unit (i+1) (f x y)).1.trans rfl |>.symm).trans
        (by rw [(U.top (i+1) (by omega) _).1])
  · funext a
    have ha : a = e := by cases a; rfl
    subst a
    exact (diag zero).trans (og zero rfl)
  · funext a
    exact fp a.1 a.2

theorem cov : covers inc.{v} (fun i => interval.equiv (1-i) i) := by
  constructor
  · rintro ⟨x,y⟩ hy
    have hxy : x = y := congrArg Prod.snd hy
    subst y
    refine ⟨(PUnit.unit,PUnit.unit), rfl, ?_⟩
    change interval.equiv 1 0 (zero,zero) (x,x)
    exact ⟨(zero,x), (x,zero), ⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl⟩
  · intro i hi x y _ _ _ b hb
    have hxy : x = y := by cases x; cases y; rfl
    subst y
    interval_cases i
    · have he : inc.f x = b := by
        apply Prod.ext
        · exact (congrArg Prod.fst hb.2.1).symm
        · exact (congrArg Prod.snd hb.2.2).symm
      exact ⟨x, by cases x; exact ⟨rfl,rfl,rfl⟩, he⟩
    · exact ⟨x, ⟨rfl,rfl,rfl⟩, hb.2.1.symm⟩

theorem nongrp : ¬ bad.{v}.groupoid := by
  intro h
  obtain ⟨b, _, he, _⟩ := h 0 (by decide) one rfl
  change zero = one at he
  cases he

theorem noLift : ¬ folkFibration (constMap bad.{v} zero) := by
  intro h
  let g : Hom pt.{v} bad := {
    f := fun _ => zero
    faces := by intro i x; cases i <;> exact ⟨rfl,rfl⟩
    comp := by intro i x y _; cases i <;> rfl }
  let k : Hom interval.{v} interval := {
    f := id
    faces := fun _ _ => ⟨rfl,rfl⟩
    comp := fun _ _ _ _ => rfl }
  obtain ⟨d, _, he⟩ := h _ _ inc cof cov g k rfl
  have hn : (zero,zero) = (one,one) := congrFun he (one,one)
  cases hn

end OMA.Aux_mo_425376

open OMA.Aux_mo_425376

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425376.main) := by
  intro h
  exact noLift ((h 1 bad interval (constMap bad zero)).mp (fun hg => (nongrp hg).elim))
