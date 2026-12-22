import OMAStatements.S_mo_289631
import Mathlib
-- ID: mo-289631
-- UTC: 2026-12-22T13:47:03Z
-- SHA: e2972c0ba84c322224d0bb975a1caf3c3a55485e
-- Model: GPT-6
-- This handles covering spaces, including quotients covered by vector spaces.
-- General locally compact groups need not admit such a cover.
open scoped Topology unitInterval

theorem OMA.partial_1 {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (hp : IsCoveringMap p) (e : E)
    (h : Subsingleton (π_ 2 E e)) : Subsingleton (π_ 2 X (p e)) := by
  let A := Fin 2 → I
  have lift : ∀ f : GenLoop (Fin 2) X (p e), ∃ F : GenLoop (Fin 2) E e, p ∘ F = f := by
    intro f
    let B : C(I × A, X) := ⟨fun z => f.val (fun i => z.1 * z.2 i), by fun_prop⟩
    have b0 : ∀ a, B (0,a) = p ((ContinuousMap.const A e) a) :=
      fun a => f.property _ ⟨0, Or.inl (zero_mul _)⟩
    let L := hp.liftHomotopy B _ b0
    let F : C(A,E) := ⟨fun a => L (1,a), by fun_prop⟩
    have hf : p ∘ F = f.val := by
      funext a
      exact (congrFun (hp.liftHomotopy_lifts B _ b0) (1,a)).trans (by simp [B,A])
    have h0 : F 0 = e := by
      have c : Continuous (fun t : I => L (t,0)) := by fun_prop
      refine (hp.const_of_comp c ?_ 1 0).trans (hp.liftHomotopy_zero B _ b0 0)
      intro a b
      exact (congrFun (hp.liftHomotopy_lifts B _ b0) (a,0)).trans
        ((show B (a,0) = B (b,0) by simp [B,A]).trans (congrFun (hp.liftHomotopy_lifts B _ b0) (b,0)).symm)
    refine ⟨⟨F, ?_⟩, hf⟩
    have face (y : A) (i : Fin 2) (hi : y i = 0 ∨ y i = 1) :
        F y = F (Function.update (0 : A) i (y i)) := by
      let g := fun z : A => F (Function.update z i (y i))
      have c : Continuous g := F.continuous.comp (continuous_id.update i continuous_const)
      have k (z : A) : p (g z) = p e :=
        (congrFun hf _).trans (f.property _ ⟨i, by simpa using hi⟩)
      simpa [g] using hp.const_of_comp c (fun u v => (k u).trans (k v).symm) y 0
    rintro y ⟨i, hi⟩
    rw [face y i hi]
    obtain ⟨j,hj⟩ := exists_ne i
    have hz : Function.update (0 : A) i (y i) j = 0 := by simp [hj,A]
    rw [face _ j (Or.inl hz), hz]
    simpa [A] using h0
  constructor
  refine Quotient.ind₂ fun f g => Quotient.sound ?_
  obtain ⟨F,hF⟩ := lift f
  obtain ⟨G,hG⟩ := lift g
  have he : GenLoop.Homotopic F G := Quotient.exact
    (h.elim (Quotient.mk (GenLoop.Homotopic.setoid _ _) F) (Quotient.mk _ G))
  obtain ⟨H⟩ := he
  exact ⟨{ toFun := fun z => p (H z)
           continuous_toFun := hp.continuous.comp H.continuous
           map_zero_left := fun y => by simpa using congrFun hF y
           map_one_left := fun y => by simpa using congrFun hG y
           prop' := fun t y hy => by change p (H (t,y)) = f y; rw [H.eq_fst t hy]; exact congrFun hF y }⟩

theorem OMA.partial_2 {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E → X} (hp : IsCoveringMap p) (e : E) :
    Subsingleton (π_ 2 X (p e)) := by
  apply OMA.partial_1 hp e
  constructor
  refine Quotient.ind₂ fun f g => Quotient.sound ?_
  exact ⟨{ toFun := fun z => (1 - (z.1 : ℝ)) • f.val z.2 + (z.1 : ℝ) • g.val z.2
           continuous_toFun := by fun_prop
           map_zero_left := fun y => by simp
           map_one_left := fun y => by simp
           prop' := fun t y hy => by simp only [ContinuousMap.coe_mk, f.property y hy, g.property y hy, ← add_smul, sub_add_cancel, one_smul] }⟩
