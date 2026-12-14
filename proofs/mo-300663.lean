import OMAStatements.S_mo_300663
import Mathlib

-- Problem: mo-300663
-- Upstream: https://mathoverflow.net/questions/300663
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_300663
open OMA.S_mo_300663
noncomputable section

structure X where
  pts : Set (UnitCube 1)

open Classical in
def flag (x : X) : Bool := decide x.pts.Nonempty

instance : TopologicalSpace X := TopologicalSpace.induced flag inferInstance

lemma cont : Continuous flag := continuous_induced_dom

def act {ι : Type} (f : Operation 1 ι) (x : ι → X) : X :=
  ⟨{p | ∃ i q, q ∈ (x i).pts ∧ (f.1 i).point q = p}⟩

lemma extX {a b : X} (h : ∀ p, p ∈ a.pts ↔ p ∈ b.pts) : a = b := by
  cases a
  cases b
  exact congrArg X.mk (Set.ext h)

def alg : Algebra 1 X where
  act := act
  continuous_act := by
    classical
    intro ι inst
    apply continuous_induced_rng.mpr
    let F : (ι → Bool) → Bool := fun b => decide (∃ i, b i = true)
    have hF : Continuous F := continuous_of_discreteTopology
    have h : Continuous (fun p : Operation 1 ι × (ι → X) => fun i => flag (p.2 i)) :=
      continuous_pi fun i => cont.comp ((continuous_apply i).comp continuous_snd)
    convert hF.comp h using 1
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp, flag, F, act, Set.Nonempty]
    exact exists_congr fun _ => decide_eq_true_iff.symm
  unit := by
    intro x
    apply extX
    intro p
    have hid (q : UnitCube 1) : (LittleCube.ident 1).point q = q := by
      funext i
      apply Subtype.ext
      simp [LittleCube.point, LittleCube.ident, Cube.offset, Cube.length]
    simp [act, Operation.unary, hid]
  reindex := by
    intro ι κ _ _ f e x
    apply extX
    intro p
    constructor
    · rintro ⟨j,q,h,r⟩
      exact ⟨e j,q,h,r⟩
    · rintro ⟨i,q,h,r⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,q,h,r⟩
  comp := by
    intro ι κ _ _ f g h x hh
    have eq (i : ι) (j : κ i) (q : UnitCube 1) :
        (h.1 ⟨i,j⟩).point q = (f.1 i).point (((g i).1 j).point q) := by
      rw [hh]
      funext l
      apply Subtype.ext
      simp only [LittleCube.point, LittleCube.comp, Cube.comp, Cube.offset, Cube.length]
      ring
    apply extX
    intro p
    constructor
    · rintro ⟨⟨i,j⟩,q,hq,rfl⟩
      exact ⟨i,_,⟨j,q,hq,rfl⟩,(eq i j q).symm⟩
    · rintro ⟨i,_,⟨j,q,hq,rfl⟩,rfl⟩
      exact ⟨⟨i,j⟩,q,hq,eq i j q⟩

def small (a : ℝ) (ha : 0 ≤ a) (hb : a + 1/3 ≤ 1) : LittleCube 1 :=
  ⟨⟨(fun _ => a, fun _ => 1/3), fun _ => by norm_num⟩, fun _ => ⟨ha,hb⟩⟩

lemma empty (g : Compatible alg) (c : Cube 1) : g.1 c = X.mk ∅ := by
  apply extX
  intro p
  suffices h : p ∉ (g.1 c).pts by exact iff_of_false h id
  intro hp
  have inside (d : LittleCube 1) : ∃ q, d.point q = p := by
    have hm := hp
    rw [← g.2 c d] at hm
    obtain ⟨_,q,_,hq⟩ := hm
    exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := inside (small 0 le_rfl (by norm_num))
  obtain ⟨r,hr⟩ := inside (small (2/3) (by norm_num) (by norm_num))
  have he := congrArg (fun z : UnitCube 1 => (z 0 : ℝ)) (hq.trans hr.symm)
  change 0 + 1/3 * (q 0 : ℝ) = 2/3 + 1/3 * (r 0 : ℝ) at he
  linarith [(q 0).2.2, (r 0).2.1]

end
end OMA.Aux_mo_300663

open OMA.Aux_mo_300663 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300663.main) := by
  intro h
  obtain ⟨e⟩ := h 1 X alg
  obtain ⟨H⟩ := e.right_inv
  have eq (x : X) : flag (e.toFun (e.invFun x)) = flag x := by
    have hc : Continuous (fun t : unitInterval => flag (H (t,x))) :=
      cont.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    simpa using PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
      hc (x := 0) (y := 1)
  have he : e.invFun ⟨∅⟩ = e.invFun ⟨Set.univ⟩ := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro c
    exact (empty _ c).trans (empty _ c).symm
  have hf := eq ⟨∅⟩
  rw [he, eq] at hf
  simp [flag] at hf
