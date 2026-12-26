import OMAStatements.S_arxiv_1906_07058
import Mathlib
-- ID: arxiv-1906.07058
-- UTC: 2026-12-26T13:56:45Z
-- SHA: 9af837fe45428584006e51719a24d6ce5fa8f8e9
-- Model: unknown
-- Still needed: a uniform rooted estimate for the parabolic graph
-- and a proof of infinite diameter in the connected case.

open OMA.S_arxiv_1906_07058 SimpleGraph

theorem OMA.partial_1 {V : Type} (G : SimpleGraph V) (k : ℕ)
    (rooted : ∀ a : V, ∃ o : V, G.Reachable a o ∧
      ∀ x y z : V, G.Reachable a x → G.Reachable a y → G.Reachable a z →
        G.dist x y + G.dist o z ≤
          max (G.dist x z + G.dist o y) (G.dist z y + G.dist o x) + k) :
    FourPointHyperbolic G := by
  refine ⟨k, ?_⟩
  intro a b c d ab ac ad
  obtain ⟨o, _, h⟩ := rooted a
  have aa : G.Reachable a a := Reachable.rfl
  have p := h a b c aa ab ac
  have q := h a b d aa ab ad
  have r := h c d a ac ad aa
  have s := h c d b ac ad ab
  rw [dist_comm (u := c) (v := b)] at p
  rw [dist_comm (u := d) (v := b)] at q
  rw [dist_comm (u := c) (v := a)] at r
  rw [dist_comm (u := c) (v := b)] at s
  rw [← ab.coe_dist_eq_edist, ← (ac.symm.trans ad).coe_dist_eq_edist,
      ← ac.coe_dist_eq_edist, ← (ab.symm.trans ad).coe_dist_eq_edist,
      ← ad.coe_dist_eq_edist, ← (ab.symm.trans ac).coe_dist_eq_edist]
  have bound : G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + 2 * k := by
    omega
  have cast := (Nat.cast_le (α := ℕ∞)).mpr bound
  rw [Nat.cast_add, Nat.cast_add, (show Monotone (fun n : ℕ => (n : ℕ∞)) from fun _ _ hle => Nat.cast_le.mpr hle).map_max, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat] at cast
  exact cast
