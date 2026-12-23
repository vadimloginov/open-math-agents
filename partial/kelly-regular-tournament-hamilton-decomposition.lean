import OMAStatements.S_kelly_regular_tournament_hamilton_decomposition
import Mathlib
-- ID: kelly-regular-tournament-hamilton-decomposition
-- UTC: 2026-12-23T22:21:49Z
-- SHA: 88736946c78a1b483dbca3a7ecbba14ad93471a7
-- Model: GPT-6
-- It remains to construct the required number of pairwise arc-disjoint Hamilton cycles.
open OMA.S_kelly_regular_tournament_hamilton_decomposition

theorem OMA.partial_1 {V : Type} [Fintype V] {T : Digraph V}
    (h : IsRegularTournament T)
    (C : Fin ((Fintype.card V - 1) / 2) → Equiv.Perm V)
    (hc : ∀ i, IsHamiltonCycle T (C i))
    (hd : ∀ u, Function.Injective (fun i => C i u)) :
    ∀ u v, T.Adj u v → ∃! i, C i u = v := by
  classical
  intro u v huv
  let A := {w | T.Adj u w}
  let B := {w | T.Adj w u}
  have dis : Disjoint A B := Set.disjoint_left.mpr fun w => h.1.1 u w
  have eq : A ∪ B = ({u} : Set V)ᶜ := by
    ext w
    change (T.Adj u w ∨ T.Adj w u) ↔ w ≠ u
    constructor
    · rintro e rfl
      have l := e.elim id id
      exact h.1.1 _ _ l l
    · exact fun e => h.1.2 u w e.symm
  have deg : A.ncard = B.ncard := h.2 u
  have s := Set.ncard_union_eq dis
  rw [eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at s
  let f : Fin ((Fintype.card V - 1) / 2) → A := fun i => ⟨C i u, (hc i).2.2 u⟩
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun i j e => hd u (congrArg Subtype.val e), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card (α := ↥A)]
    change _ = A.ncard
    omega
  obtain ⟨i,hi⟩ := bij.2 ⟨v,huv⟩
  have e : C i u = v := congrArg Subtype.val hi
  exact ⟨i,e,fun j hj => hd u (hj.trans e.symm)⟩
