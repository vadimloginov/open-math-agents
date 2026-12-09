import OMAStatements.S_mo_112626
import Mathlib

-- Problem: mo-112626
-- Upstream: https://mathoverflow.net/questions/112626
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux112626
open OMA.S_mo_112626

theorem card_mono {V : Type*} [Fintype V] [DecidableEq V] (e : Finset V) (b : Bool) :
    (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = b)).card =
      2 ^ (Fintype.card V - e.card) := by
  rw [← Fintype.card_subtype]
  have eqv : {c : V → Bool // ∀ x ∈ e, c x = b} ≃ ({x // x ∉ e} → Bool) :=
    { toFun := fun c x => c.1 x.1
      invFun := fun g => ⟨fun x => if h : x ∈ e then b else g ⟨x, h⟩, by
        intro x hx; simp [hx]⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext x
        by_cases h : x ∈ e
        · simp [h, c.2 x h]
        · simp [h]
      right_inv := fun g => by
        funext x
        simp [x.2] }
  rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  congr 1
  rw [← Finset.card_compl]
  congr 1
  ext x; simp

theorem part1 (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e.card = 3) (hc : E.card < 4) : IsTwoColorable E := by
  classical
  rcases E.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · exact ⟨fun _ => true, by simp [h0]⟩
  have hn : 3 ≤ Fintype.card V := by
    rw [← hE e0 he0]; exact Finset.card_le_univ e0
  set n := Fintype.card V
  set Bad := E.biUnion (fun e =>
    Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true) ∪
    Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false))
  have hBad : Bad.card < (Finset.univ : Finset (V → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    calc Bad.card ≤ ∑ e ∈ E, (Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = true) ∪
          Finset.univ.filter (fun c : V → Bool => ∀ x ∈ e, c x = false)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ e ∈ E, 2 * 2 ^ (n - 3) := by
          apply Finset.sum_le_sum
          intro e he
          refine (Finset.card_union_le _ _).trans ?_
          rw [card_mono, card_mono, hE e he]; exact le_of_eq (two_mul _).symm
      _ = E.card * (2 * 2 ^ (n - 3)) := by rw [Finset.sum_const, smul_eq_mul]
      _ < 2 ^ n := by
          have : 2 ^ n = 8 * 2 ^ (n - 3) := by
            rw [show n = (n - 3) + 3 by omega, pow_add]; norm_num; ring
          rw [this]
          have hp : 0 < 2 ^ (n - 3) := by positivity
          nlinarith
  obtain ⟨c, -, hcB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad
  refine ⟨c, fun e he => ?_⟩
  simp only [Bad, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_exists, not_and, not_or] at hcB
  exact hcB e he

end OMA.Aux112626

open OMA.Aux112626 OMA.S_mo_112626 in
theorem OMA.solution : type_of% @OMA.S_mo_112626.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · refine ⟨![true, true, false, false], ?_⟩
    decide +kernel
  · unfold IsTwoColorable
    decide +kernel
  · unfold IsTwoColorable fanoEdges
    decide +kernel
