import OMAStatements.S_mo_343634
import Mathlib

-- Problem: mo-343634
-- Upstream: https://mathoverflow.net/questions/343634
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux343634
open OMA.S_mo_343634

universe u v w

section Transfer
variable {A : Type u} {B : Type v} {Y : Type w} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace Y]

theorem mapComponents_comp (f : C(B, Y)) (g : C(A, B)) :
    mapComponents (f.comp g) = mapComponents f ∘ mapComponents g := by
  funext z
  induction z with
  | mk x => rfl

theorem mapHomotopyGroup_comp (f : C(B, Y)) (g : C(A, B)) (n : ℕ) (x : A) :
    mapHomotopyGroup (f.comp g) n x = mapHomotopyGroup f n (g x) ∘ mapHomotopyGroup g n x := by
  funext z
  induction z using Quotient.ind
  rfl

theorem mapComponents_bij (e : A ≃ₜ B) :
    Function.Bijective (mapComponents (e : C(A, B))) := by
  constructor
  · intro z w hzw
    induction z with
    | mk a =>
    induction w with
    | mk b =>
    have h1 := congrArg (mapComponents (e.symm : C(B, A))) hzw
    have h2 : ∀ c : A, mapComponents (e.symm : C(B, A)) (mapComponents (e : C(A, B))
        (ZerothHomotopy.mk c)) = ZerothHomotopy.mk c := by
      intro c
      show ZerothHomotopy.mk (e.symm (e c)) = _
      rw [e.symm_apply_apply]
    rw [h2, h2] at h1
    exact h1
  · intro z
    induction z with
    | mk b =>
    refine ⟨ZerothHomotopy.mk (e.symm b), ?_⟩
    show ZerothHomotopy.mk (e (e.symm b)) = _
    rw [e.apply_symm_apply]

theorem mapHomotopyGroup_bij (e : A ≃ₜ B) (n : ℕ) (x : A) :
    Function.Bijective (mapHomotopyGroup (e : C(A, B)) n x) := by
  constructor
  · intro z w hzw
    induction z using Quotient.ind
    induction w using Quotient.ind
    rename_i p q
    have h := Quotient.exact hzw
    obtain ⟨H⟩ := h
    have H' := H.compContinuousMap (e.symm : C(B, A))
    refine Quotient.sound ⟨H'.cast ?_ ?_⟩
    · ext t; simp [mapGenLoop]
    · ext t; simp [mapGenLoop]
  · intro z
    induction z using Quotient.ind
    rename_i q
    refine ⟨Quotient.mk _ ⟨(e.symm : C(B, A)).comp q.1, fun a ha => ?_⟩, ?_⟩
    · simp [q.2 a ha]
    · apply congrArg (Quotient.mk _)
      apply Subtype.ext
      ext t
      simp [mapGenLoop]

theorem isWHE_comp (f : C(B, Y)) (e : A ≃ₜ B) (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (f.comp (e : C(A, B))) := by
  refine ⟨?_, fun x n hn => ?_⟩
  · rw [mapComponents_comp]
    exact hf.1.comp (mapComponents_bij e)
  · rw [mapHomotopyGroup_comp]
    exact (hf.2 (e x) n hn).comp (mapHomotopyGroup_bij e n x)

end Transfer

section Chen
variable {X : Type u} (S : ChenStructure X)

def ptDom : ConvexDomain 0 where
  carrier := Set.univ
  convex := convex_univ
  interior_nonempty := by rw [interior_univ]; exact Set.univ_nonempty

def ptPP (x : X) : PlotPoints S :=
  ⟨⟨0, ptDom, fun _ => x, S.constant ptDom x⟩, ⟨fun _ => 0, Set.mem_univ _⟩⟩

theorem rel_pt (a : PlotPoints S) : PlotRelation (ptPP S (evaluate a)) a :=
  ⟨fun _ => a.2, ⟨fun _ => a.2.val, contDiffOn_const, fun _ => rfl⟩, rfl, rfl⟩

theorem respects : ∀ a b : PlotPoints S, PlotRelation a b → evaluate a = evaluate b := by
  rintro a b ⟨f, _, commutes, mapsPoint⟩
  exact (congrFun commutes a.2).symm.trans (congrArg b.1.map mapsPoint)

def evalT : PlotPoints S → PlotTopology S := evaluate

theorem evalT_cont : Continuous (evalT S) := continuous_coinduced_rng

def eFun : PlotColimit S → PlotTopology S := Quot.lift (evalT S) (respects S)

def gFun (x : PlotTopology S) : PlotColimit S := Quot.mk _ (ptPP S x)

theorem g_eval : gFun S ∘ evalT S = Quot.mk _ := by
  funext a
  exact Quot.sound (rel_pt S a)

def E : PlotColimit S ≃ₜ PlotTopology S where
  toFun := eFun S
  invFun := gFun S
  left_inv q := by
    induction q using Quot.ind
    rename_i a
    exact congrFun (g_eval S) a
  right_inv x := rfl
  continuous_toFun := by unfold eFun; exact continuous_quot_lift (f := evalT S) (respects S) (evalT_cont S)
  continuous_invFun := by
    apply continuous_coinduced_dom.2
    change Continuous (gFun S ∘ evalT S)
    rw [g_eval]
    exact continuous_quot_mk

theorem colim_eq [TopologicalSpace X] (h : Compatible S) :
    colimitComparison S h = (topologyComparison S h).comp (E S : C(PlotColimit S, PlotTopology S)) := by
  ext q
  induction q using Quot.ind
  rfl

end Chen
end OMA.Aux343634

theorem OMA.solution : type_of% @OMA.S_mo_343634.main := by
  intro X _ S h hw
  rw [OMA.Aux343634.colim_eq S h]
  exact OMA.Aux343634.isWHE_comp _ _ hw
