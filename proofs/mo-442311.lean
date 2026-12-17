import OMAStatements.S_mo_442311
import Mathlib

-- Problem: mo-442311
-- Upstream: https://mathoverflow.net/questions/442311
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_442311
open OMA.S_mo_442311
universe u

-- This proof uses Mathlib's well-ordering theorem and cardinal order,
-- both of which rely on Classical.choice.
theorem wo : WOP.{u} := by
  intro A
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT A
  exact ⟨(· < ·), lt_irrefl, fun _ _ _ => lt_trans, lt_trichotomy, wf.wf⟩

theorem graph {A B : Type u} (f : A → B) : IsFunRel (fun a b => f a = b) :=
  fun a => ⟨f a, rfl, fun _ h => h.symm⟩

theorem both {A B : Type u} (f : A ↪ B) : CardLe A B ∧ DualCardLe A B := by
  refine ⟨⟨_, graph f, fun _ _ _ h k => f.injective (h.trans k.symm)⟩, ?_⟩
  cases isEmpty_or_nonempty A with
  | inl h => exact Or.inl h.false
  | inr h => exact Or.inr ⟨_, graph (Function.invFun f), Function.invFun_surjective f.injective⟩

theorem comp (A B : Type u) : CardComp A B ∧ DualCardComp A B := by
  rcases le_total (Cardinal.mk A) (Cardinal.mk B) with h | h
  · obtain ⟨f⟩ := (Cardinal.le_def A B).mp h
    exact ⟨Or.inl (both f).1, Or.inl (both f).2⟩
  · obtain ⟨f⟩ := (Cardinal.le_def B A).mp h
    exact ⟨Or.inr (both f).1, Or.inr (both f).2⟩

theorem gen {K : Type u} (i j : K) (h : i ≠ j) :
    GenTrichotomy K ∧ DualGenTrichotomy K :=
  ⟨fun F => ⟨i, j, h, (comp (F i) (F j)).1⟩,
   fun F => ⟨i, j, h, (comp (F i) (F j)).2⟩⟩

theorem mono {K L : Type u} (h : CardLe K L) {P : K → K → Prop}
    (p : ∃ i j, i ≠ j ∧ P i j) : GenTrichotomy L ∧ DualGenTrichotomy L := by
  obtain ⟨i, j, ne, _⟩ := p
  obtain ⟨R, funR, inj⟩ := h
  obtain ⟨a, ha, _⟩ := funR i
  obtain ⟨b, hb, _⟩ := funR j
  exact gen a b (fun e => ne (inj i j b (e ▸ ha) hb))

end OMA.Aux_mo_442311

open OMA.S_mo_442311 OMA.Aux_mo_442311 in
theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  intro _
  refine ⟨⟨fun _ A B => (comp A B).1, fun _ => wo⟩,
    ⟨fun _ A B => (comp A B).2, fun _ => wo⟩, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨fun _ => wo, fun _ F => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, (comp _ _).1⟩⟩
  · intro n hn
    refine ⟨fun _ => wo, fun _ F => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, (comp _ _).2⟩⟩
  · intro K L h
    exact ⟨fun g => (mono h (g (fun _ => K))).1, fun g => (mono h (g (fun _ => K))).2⟩
  · intro I B h
    obtain ⟨c, _⟩ := h.2 I
    constructor
    · intro K hk
      have pair : ∃ i j : K, i ≠ j := by
        by_contra no
        apply hk
        exact ⟨_, graph (fun _ : K => c), fun i j _ _ _ => by
          by_contra ne
          exact no ⟨i, j, ne⟩⟩
      obtain ⟨i, j, ne⟩ := pair
      exact gen i j ne
    · exact gen (fun _ : I => True) (fun _ => False) (fun e => by
        have eq := congrFun e c
        exact Eq.mp eq trivial)
