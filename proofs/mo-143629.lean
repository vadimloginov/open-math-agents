import OMAStatements.S_mo_143629
import Mathlib

-- Problem: mo-143629
-- Upstream: https://mathoverflow.net/questions/143629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_143629

open OMA.S_mo_143629

def Good (w : List Bool) : Prop :=
  Even w.length ∧ ∀ (k : ℕ) (h : 2 * k + 1 < w.length), w[2 * k + 1] = false

lemma pair (a b : Bool) (w : List Bool) :
    Good (a :: b :: w) ↔ b = false ∧ Good w := by
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩
    simp only [List.length_cons] at hn
    refine ⟨h 0 (by simp), ⟨n - 1, by omega⟩, ?_⟩
    intro k hk
    have e := h (k + 1) (by simp only [List.length_cons]; omega)
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, List.getElem_cons_succ] using e
  · rintro ⟨rfl, ⟨n, hn⟩, h⟩
    refine ⟨⟨n + 1, by simp only [List.length_cons]; omega⟩, ?_⟩
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, List.getElem_cons_succ]
      exact h k (by simp only [List.length_cons] at hk; omega)

lemma build : ∀ w : List Bool, Good w → w ∈ R0
  | [], _ => Language.nil_mem_kstar _
  | [_], h => by
    obtain ⟨n, hn⟩ := h.1
    simp only [List.length_cons, List.length_nil] at hn
    omega
  | a :: b :: w, h => by
    obtain ⟨rfl, hw⟩ := (pair a b w).mp h
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp (build w hw)
    refine Language.mem_kstar.mpr ⟨[a, false] :: L, rfl, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · cases a
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact hL y hy

lemma readBlocks (L : List (List Bool)) (h : ∀ y ∈ L, y ∈ baseLang) :
    Good L.flatten := by
  induction L with
  | nil => simp [Good]
  | cons x L ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : x = [true, false] ∨ x = [false, false] := h x (by simp)
    rcases hx with rfl | rfl <;> exact (pair _ _ _).mpr ⟨rfl, ht⟩

end OMA.Aux_mo_143629

theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  intro w
  refine ⟨?_, OMA.Aux_mo_143629.build w⟩
  intro hw
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
  exact OMA.Aux_mo_143629.readBlocks L hL
