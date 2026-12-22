import OMAStatements.S_mo_85090
import Mathlib

-- ID: mo-85090
-- UTC: 2026-12-22T18:27:19Z
-- SHA: 91743fc3e83edb77ed95eb93abdf5b053f8d1df8
-- Model: GPT-6
-- It remains to establish unbounded component diameters for all colorings
-- and the fixed-point theorem on cubes, or to relate these directly.
open OMA.S_mo_85090

theorem OMA.partial_1 (k : ℕ) (c : Lattice k → Fin k) (G : SimpleGraph (Lattice k))
    (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l1Distance x y ≤ 3 ∧ c x = c y) :
    (∀ m : ℕ, ∃ p : Fin (m + 1) → Lattice k, Function.Injective p ∧
      (∀ i : Fin m, l1Distance (p i.castSucc) (p i.succ) ≤ 3) ∧
      (∀ i, c (p i) = c (p 0))) ↔
    ∀ B : ℕ, ∃ x y, G.Reachable x y ∧ ∃ j, B < (x j - y j).natAbs := by
  constructor
  · intro h B
    by_contra! hb
    let T := Fin k → Fin (2 * B + 1)
    obtain ⟨p, hp, hs, hc⟩ := h (Fintype.card T)
    have hr : ∀ i, G.Reachable (p 0) (p i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ i ih =>
        exact ih.trans ((hG _ _).mpr ⟨hp.ne (fun e => by have := congrArg Fin.val e; simp at this), hs i,
          (hc _).trans (hc _).symm⟩).reachable
    let f : Fin (Fintype.card T + 1) → T := fun i j =>
      ⟨(p 0 j - p i j + B).toNat, by have := hb _ _ (hr i) j; omega⟩
    have hf : Function.Injective f := by
      intro a b e
      apply hp
      funext j
      have he := congrArg Fin.val (congrFun e j)
      dsimp [f] at he
      have := hb _ _ (hr a) j
      have := hb _ _ (hr b) j
      omega
    simpa using Fintype.card_le_of_injective f hf
  · intro h m
    obtain ⟨x, y, hr, j, hj⟩ := h (3 * m)
    apply hr.elim_path
    intro w
    have bound : ∀ a b, ∀ v : G.Walk a b, (a j - b j).natAbs ≤ 3 * v.length := by
      intro a b v
      induction v with
      | nil => simp
      | @cons a b d e v ih =>
        have he : (a j - b j).natAbs ≤ 3 :=
          (Finset.single_le_sum (f := fun i => (a i - b i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((hG _ _).mp e).2.1
        rw [SimpleGraph.Walk.length_cons]
        omega
    have hl := bound x y w.val
    refine ⟨fun i => w.val.getVert i.val, ?_, ?_, ?_⟩
    · intro a b e
      exact Fin.ext (w.property.getVert_injOn (x₁ := a.val) (x₂ := b.val)
        (show a.val ≤ w.val.length by omega) (show b.val ≤ w.val.length by omega) e)
    · intro i
      exact ((hG _ _).mp (w.val.adj_getVert_succ (i := i.val) (by omega))).2.1
    · intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        exact ((hG _ _).mp (w.val.adj_getVert_succ (i := i.val) (by omega))).2.2.symm.trans ih
