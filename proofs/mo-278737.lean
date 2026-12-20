import OMAStatements.S_mo_278737
import Mathlib

-- Problem: mo-278737
-- Upstream: https://mathoverflow.net/questions/278737
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_278737
open OMA.S_mo_278737
open scoped ContDiff
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {k : ℕ} {C : Calculus E k} (w : PlotForm C)

def evalForm (x : E) (v : K k → E) := w.val (aff x v) 0 basis

lemma jet {I : Type} [Fintype I] (p : V I → E) (hp : C.plot p) (a : V I) (u : K k → V I) :
    w.val p a u = evalForm w (p a) (C.D p a ∘ u) := by
  obtain ⟨r, hr, ht⟩ := C.taylor p hp a u
  let q := extend (p a) (C.D p a ∘ u) r
  have hq : C.plot q := C.extendPlot _ _ _ hr
  have h1 : p ∘ aff a u = q ∘ graph true := by
    funext t
    exact ht t
  have h0 : q ∘ graph false = aff (p a) (C.D p a ∘ u) := by
    funext t
    simp [q, extend, graph, Function.comp_def]
  unfold evalForm
  rw [w.slice p hp, h1, w.graphs q hq true, ← w.graphs q hq false, h0]

lemma pull {I : Type} [Fintype I] (x : E) (v : I → E) (u : K k → V I) :
    w.val (aff x v) 0 u = evalForm w x (lin v ∘ u) := by
  rw [jet w _ (C.affine x v), show C.D (aff x v) 0 = lin v from funext (C.daff x v)]
  simp [aff, lin]

omit [TopologicalSpace E] in
lemma unitLin {I : Type} [Fintype I] [DecidableEq I] (v : I → E) (i : I) :
    lin v (Pi.single i 1) = v i := by
  simp [lin, Pi.single_apply, ite_smul]

omit [TopologicalSpace E] in
lemma lifts (v : K k → E) (a b : E) :
    ∃ (d : K k ⊕ Bool → E) (u : K k → V (K k ⊕ Bool)) (s t : V (K k ⊕ Bool)),
      lin d ∘ u = v ∧ lin d s = a ∧ lin d t = b := by
  let d := Sum.elim v (fun z : Bool => if z then a else b)
  exact ⟨d, fun i => Pi.single (.inl i) 1, Pi.single (.inr true) 1, Pi.single (.inr false) 1,
    funext fun i => unitLin d (.inl i), unitLin d (.inr true), unitLin d (.inr false)⟩

def form (x : E) : AlternatingMap ℝ E ℝ (K k) where
  toFun := evalForm w x
  map_update_add' := by
    intro inst v i a b
    obtain ⟨d,u,s,t,h,h1,h2⟩ := lifts v a b
    have e := (w.val (aff x d) 0).map_update_add u i s t
    have l : lin d (s+t) = lin d s + lin d t := by simp [lin, add_smul, Finset.sum_add_distrib]
    simp only [pull, Function.comp_update, l, h, h1, h2] at e
    exact e
  map_update_smul' := by
    intro inst v i c a
    obtain ⟨d,u,s,t,h,h1,_⟩ := lifts v a a
    have e := (w.val (aff x d) 0).map_update_smul u i c s
    have l : lin d (c • s) = c • lin d s := by simp [lin, Finset.smul_sum, mul_smul]
    simp only [pull, Function.comp_update, l, h, h1] at e
    exact e
  map_eq_zero_of_eq' := by
    intro v i j hij ne
    have e := (w.val (aff x v) 0).map_eq_zero_of_eq (Function.update basis i (basis j))
      (i := i) (j := j) (by simp [ne.symm]) ne
    have l : lin v ∘ basis = v := funext fun z => unitLin v z
    rw [pull, Function.comp_update, l, show lin v (basis j) = v j from unitLin v j,
      ← hij, Function.update_eq_self] at e
    exact e

lemma regular {I : Type} [Fintype I] (x : V I → E) (v : K k → V I → E)
    (hx : C.plot x) (hv : ∀ i, C.plot (v i)) :
    ContDiff ℝ ∞ (fun t => form w (x t) (fun i => v i t)) := by
  let a : V I → V (I ⊕ K k) := fun t => Sum.elim t 0
  let u : K k → V (I ⊕ K k) := fun i => Sum.elim 0 (basis i)
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_pi.mpr
    rintro (i | i)
    · exact contDiff_apply ℝ ℝ i
    · exact contDiff_const
  have hp := C.families x v hx hv
  have eq : (fun t => form w (x t) (fun i => v i t)) =
      (fun z => w.val (family x v) z u) ∘ a := by
    funext t
    change w.val (aff (x t) (fun i => v i t)) 0 basis = w.val (family x v) (a t) u
    rw [w.slice _ hp]
    have e : family x v ∘ aff (a t) u = aff (x t) (fun i => v i t) := by
      funext s
      have l : aff (a t) u s ∘ Sum.inl = t := by
        funext i
        simp [aff, lin, a, u, Finset.sum_apply]
      have r : aff (a t) u s ∘ Sum.inr = s := by
        funext i
        simp [aff, lin, a, u, Finset.sum_apply, basis, Pi.single_apply]
      simp only [Function.comp_apply, family, l, r]
    rw [e]
  rw [eq]
  exact (w.smooth _ hp u).comp ha

end OMA.Aux_mo_278737

open OMA.S_mo_278737 OMA.Aux_mo_278737

theorem OMA.solution : type_of% @OMA.S_mo_278737.main := by
  intro E _ _ _ k C w
  refine ⟨form w, ⟨?_, regular w, jet w⟩, ?_⟩
  · intro x
    apply C.detect
    intro I _ v hv
    exact regular w (fun _ : V I => x) v (C.constant x) hv
  · intro θ h
    funext x
    ext v
    have e := h.2.2 (aff x v) (C.affine x v) 0 basis
    have l : C.D (aff x v) 0 ∘ basis = v := by
      funext i
      rw [Function.comp_apply, C.daff]
      exact unitLin v i
    rw [l, show aff x v 0 = x by simp [aff, lin]] at e
    exact e.symm
