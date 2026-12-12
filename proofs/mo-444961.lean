import OMAStatements.S_mo_444961
import Mathlib

-- Problem: mo-444961
-- Upstream: https://mathoverflow.net/questions/444961
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_444961
open OMA.S_mo_444961

lemma symmEdge (u v : ℕ) : radoEdge u v ↔ radoEdge v u := or_comm

lemma realize (A : List ℕ) (n : ℕ) :
    ∃ x : ℕ, n < x ∧ ∀ i < n, radoEdge x i ↔ i ∈ A := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, ∀ i, y.testBit i = true ↔ i ∈ A := by
    induction A with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨2 ^ a ||| z, by
        intro i
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          hz, List.mem_cons, eq_comm]⟩
  have h : n < (2 ^ n ||| y) := lt_of_lt_of_le Nat.lt_two_pow_self Nat.left_le_or
  refine ⟨_, h, ?_⟩
  intro i hi
  have lt := hi.trans h
  simp [radoEdge, lt, lt.asymm, Nat.testBit_or, hi.ne', hy]

lemma extend (A B : List ℕ) (hd : ∀ a ∈ A, a ∉ B) :
    ∃ x : ℕ, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  obtain ⟨x, _, hx⟩ := realize A (A.sum + B.sum + 1)
  refine ⟨x, ?_, ?_⟩
  · intro a ha
    have := List.le_sum_of_mem ha
    exact (hx a (by omega)).2 ha
  · intro b hb e
    have := List.le_sum_of_mem hb
    exact hd b ((hx b (by omega)).1 e) hb

lemma swapEval (M : List ℕ) (a b : ℕ)
    (ha : ∀ m ∈ M, a ≠ m ∧ ¬ radoEdge a m)
    (hb : ∀ m ∈ M, b ≠ m ∧ ¬ radoEdge b m)
    (t : GraphFormula2) (ht : paramsIn M t) :
    evalFormula2 t (a,b) ↔ evalFormula2 t (b,a) := by
  induction t with
  | varEq => exact eq_comm
  | varEdge => exact symmEdge a b
  | eqParam1 m => exact iff_of_false (ha m ht).1 (hb m ht).1
  | eqParam2 m => exact iff_of_false (hb m ht).1 (ha m ht).1
  | edgeParam1 m => exact iff_of_false (ha m ht).2 (hb m ht).2
  | edgeParam2 m => exact iff_of_false (hb m ht).2 (ha m ht).2
  | not _ ih => exact not_congr (ih ht)
  | and _ _ ih jh => exact and_congr (ih ht.1) (jh ht.2)
  | or _ _ ih jh => exact or_congr (ih ht.1) (jh ht.2)

end OMA.Aux_mo_444961

open OMA.S_mo_444961 OMA.Aux_mo_444961

theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  refine ⟨symmEdge, by simp [radoEdge], extend, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Fin.val, fun S => ?_⟩
    obtain ⟨b, _, hb⟩ := realize (((List.finRange n).filter S).map Fin.val) n
    refine ⟨b, fun i => ?_⟩
    rw [symmEdge, hb i.val i.isLt]
    simp [Fin.val_inj]
  · intro s hs h0 I
    have ne (i : ℕ) : (s i).1 ≠ (s i).2 := fun h => h0 ((hs.2 i 0).mp h)
    have sep (i j : ℕ) : (s i).1 ≠ (s j).2 := by
      intro e
      apply ne 1
      rcases lt_trichotomy i j with l | rfl | l
      · have f (p q : ℕ) (h : p < q) := (hs.1 i j p q l h).2.2.1.mp e
        exact (f 1 2 (by decide)).trans ((f 0 2 (by decide)).symm.trans (f 0 1 (by decide)))
      · exact (ne i e).elim
      · have f (p q : ℕ) (h : p < q) := (hs.1 j i p q l h).2.2.2.mp e.symm
        exact (f 0 1 (by decide)).symm.trans ((f 0 2 (by decide)).trans (f 1 2 (by decide)).symm)
    obtain ⟨x, hx, hy⟩ := extend (I.map fun i => (s i).1) (I.map fun i => (s i).2) (by
      intro a ha hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, e⟩ := List.mem_map.mp hb
      exact sep i j e.symm)
    exact ⟨x, fun i hi => ⟨List.forall_mem_map.mp hx i hi, List.forall_mem_map.mp hy i hi⟩⟩
  · intro M
    have fresh (k : ℕ) : ∃ a : ℕ, k < a ∧ ∀ m ∈ M, a ≠ m ∧ ¬ radoEdge a m := by
      obtain ⟨a, h, ha⟩ := realize [] (M.sum + k + 1)
      refine ⟨a, by omega, ?_⟩
      intro m hm
      have := List.le_sum_of_mem hm
      exact ⟨by omega, fun e => List.not_mem_nil ((ha m (by omega)).mp e)⟩
    obtain ⟨a, _, ha⟩ := fresh 0
    obtain ⟨b, hab, hb⟩ := fresh a
    refine ⟨(a,b), hab.ne, ?_⟩
    intro t ht he
    exact ⟨(a,b), (b,a), he, (swapEval M a b ha hb t ht).mp he, fun _ h => h.1.2 h.2.1⟩
