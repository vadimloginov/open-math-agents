import OMAStatements.S_mo_54860
import Mathlib

-- Problem: mo-54860
-- Upstream: https://mathoverflow.net/questions/54860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_54860
open OMA.S_mo_54860

abbrev square : TropicalCurve where
  numV := 4
  numH := 8
  anchor := ![0,0,1,1,2,2,3,3]
  weight := fun _ => 1
  opp := fun h => some (![3,6,5,0,7,2,1,4] h)
  hweight_pos := by decide
  hopp_symm := by decide
  hopp_ne := by decide
  hopp_weight := by decide
  hno_leaves := by decide

abbrev legs : TropicalCurve where
  numV := 1
  numH := 4
  anchor := fun _ => 0
  weight := fun _ => 1
  opp := fun _ => none
  hweight_pos := by decide
  hopp_symm := by decide
  hopp_ne := by decide
  hopp_weight := by decide
  hno_leaves := by decide

def rotation : CurveAction square z2Group where
  actV := fun g u => if g then ![2,3,0,1] u else u
  actH := fun g h => if g then ![4,5,6,7,0,1,2,3] h else h
  actV_one := by decide
  actV_mul := by decide
  actH_one := by decide
  actH_mul := by decide
  act_anchor := by decide
  act_weight := by decide
  act_opp := by decide

def swap : CurveAction legs z2Group where
  actV := fun g u => if g then ![0] u else u
  actH := fun g h => if g then ![1,0,3,2] h else h
  actV_one := by decide
  actV_mul := by decide
  actH_one := by decide
  actH_mul := by decide
  act_anchor := by decide
  act_weight := by decide
  act_opp := by decide

def mirror : CurveAction square z2Group where
  actV := fun g u => if g then ![0,3,2,1] u else u
  actH := fun g h => if g then ![1,0,7,6,5,4,3,2] h else h
  actV_one := by decide
  actV_mul := by decide
  actH_one := by decide
  actH_mul := by decide
  act_anchor := by decide
  act_weight := by decide
  act_opp := by decide

def fold : CurveAction square z2Group where
  actV := fun g u => if g then ![1,0,3,2] u else u
  actH := fun g h => if g then ![3,2,1,0,7,6,5,4] h else h
  actV_one := by decide
  actV_mul := by decide
  actH_one := by decide
  actH_mul := by decide
  act_anchor := by decide
  act_weight := by decide
  act_opp := by decide

variable {Γ : TropicalCurve} {G : Type} {p : GroupOps G} (a : CurveAction Γ p)

lemma criterion : QuotientHasNoFiniteLeaves a ↔
    (∀ g h k, Γ.opp h = some k → a.actH g h ≠ k) ∧
    ∀ u, HasTwoStabilizerOrbits a u := by
  apply and_congr_right
  intro _
  constructor
  · intro H u
    obtain ⟨h,k,⟨b,hb⟩,⟨c,hc⟩,hne⟩ := H u
    refine ⟨a.actH b h, a.actH c k, (a.act_anchor b h).symm.trans hb,
      (a.act_anchor c k).symm.trans hc, ?_⟩
    intro g _ he
    apply hne
    refine ⟨p.mul (p.inv c) (p.mul g b), ?_⟩
    rw [a.actH_mul, a.actH_mul, he, ← a.actH_mul, p.inv_mul, a.actH_one]
  · intro H u
    obtain ⟨h,k,hb,hc,hne⟩ := H u
    refine ⟨h,k,⟨p.e,(a.actV_one _).trans hb⟩,⟨p.e,(a.actV_one _).trans hc⟩,?_⟩
    rintro ⟨g,he⟩
    apply hne g _ he
    rw [← hb, a.act_anchor, he, hc, hb]

lemma free (F : ∀ g u, a.actV g u = u → g = p.e)
    (N : ∀ g h k, Γ.opp h = some k → a.actH g h ≠ k) :
    QuotientHasNoFiniteLeaves a := by
  refine (criterion a).mpr ⟨N, fun u => ?_⟩
  obtain ⟨h,k,hb,hc,hne⟩ := Γ.hno_leaves u
  refine ⟨h,k,hb,hc,?_⟩
  intro g hg
  rw [F g u hg, a.actH_one]
  exact hne

lemma oddOrder (O : ∀ g, ∃ m, p.pow g (2 * m + 1) = p.e) :
    ∀ g h k, Γ.opp h = some k → a.actH g h ≠ k := by
  intro g h k hk he
  have back := a.act_opp g h k hk
  rw [he, Γ.hopp_symm h k hk] at back
  have rev := (Option.some.inj back).symm
  obtain ⟨m,hm⟩ := O g
  have even (n : Nat) : a.actH (p.pow g (2 * n)) k = k := by
    induction n with
    | zero => exact a.actH_one k
    | succ n ih =>
      rw [Nat.mul_succ, GroupOps.pow, GroupOps.pow, a.actH_mul, rev, a.actH_mul, he, ih]
  apply Γ.hopp_ne h k hk
  calc
    h = a.actH p.e h := (a.actH_one h).symm
    _ = k := by rw [← hm, GroupOps.pow, a.actH_mul, he, even]

end OMA.Aux_mo_54860

open OMA.S_mo_54860 OMA.Aux_mo_54860

theorem OMA.solution : type_of% @OMA.S_mo_54860.main := by
  refine ⟨fun _ _ _ a => criterion a, fun _ _ _ a => free a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ G p a O
    exact ⟨oddOrder a O, fun F => free a F (oddOrder a O)⟩
  · intro Γ G p a C u v
    have self (x) : sameVOrbit a x x := ⟨p.e, a.actV_one x⟩
    induction C u v with
    | refl x => exact .orbit (self x)
    | step e _ ih => exact .step ⟨_,_,self _,self _,e⟩ ih
  · refine ⟨square, rotation, rfl, by decide, ?_⟩
    rw [criterion]
    unfold HasTwoStabilizerOrbits
    decide
  · refine ⟨legs, OMA.Aux_mo_54860.swap, rfl, by decide, ?_⟩
    rw [criterion]
    unfold HasTwoStabilizerOrbits
    decide
  · refine ⟨square, mirror, rfl, by decide, ?_⟩
    rw [criterion]
    unfold HasTwoStabilizerOrbits
    decide
  · refine ⟨square, fold, rfl, by decide, ?_⟩
    intro H
    exact H.1 true 0 3 rfl rfl
