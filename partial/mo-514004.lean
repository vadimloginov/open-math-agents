import OMAStatements.S_mo_514004
import Mathlib
-- ID: mo-514004
-- UTC: 2026-12-25T18:55:31Z
-- SHA: 3fb11bc656c3e839192365440f5ceefac580fb8d
-- Model: GPT-6
-- The lattice contains an antichain indexed by the model. Recovering addition and multiplication
-- from the abstract order would require a further argument.
open OMA.S_mo_514004 MvPolynomial

theorem OMA.partial_1 (M : Type*) [CommSemiring M] [LinearOrder M]
    (h : IsISigmaOne M) : ∃ f : M → EStar M, ∀ a b, f a ≤ f b ↔ a = b := by
  have shift (x y z : M) (hxy : x < y) : z + x < z + y := by
    obtain ⟨t, rfl⟩ := (h.2.1 x y).mp hxy
    exact (h.2.1 _ _).mpr ⟨t, by ring⟩
  have grow (x y : M) : x ≤ x + y := by
    rcases (h.1 y).eq_or_lt with e|e
    · simp [← e]
    · simpa using (shift _ _ x e).le
  let c (y a : M) := y*y+y+a
  have sep (y z a b : M) (ha : a < y) (hy : y < z) : c y a < c z b := by
    obtain ⟨t,rfl⟩ := (h.2.1 _ _).mp hy
    refine lt_trans (shift _ _ (y*y+y) ha) ?_
    apply (h.2.1 _ _).mpr
    exact ⟨2*y*t+t*t+y+3*t+1+b, by unfold c; ring⟩
  let s (a : M) : Enumerable M :=
    ⟨{x | ∃ y, a < y ∧ x = c y a}, by
      refine ⟨1, .ex (.bounded (.conj (.less (X 2) (X 0))
        (.equal (X 1) (X 0 * X 0 + X 0 + X 2)))), fun _ => a, ?_⟩
      intro x
      simp only [SigmaOne.Holds, Bounded.Holds, map_add, map_mul, MvPolynomial.eval₂Hom_X']
      rfl⟩
  refine ⟨fun a => toAntisymmetrization (· ≤ ·) (s a), fun a b => ⟨?_, by rintro rfl; exact le_rfl⟩⟩
  change s a ≤ s b → _
  rintro ⟨k,hk⟩
  let y := max k a + 1
  have hy : max k a < y := (h.2.1 _ _).mpr ⟨0, by simp [y]⟩
  have ha := lt_of_le_of_lt (le_max_right k a) hy
  have hc : k ≤ c y a := by
    unfold c
    exact ((le_max_left k a).trans hy.le).trans
      ((by rw [add_comm]; exact grow y (y*y) : y ≤ y*y+y).trans (grow _ _))
  obtain ⟨z,hb,e⟩ := hk _ hc ⟨y,ha,rfl⟩
  rcases lt_trichotomy y z with hz|hz|hz
  · exact ((sep _ _ _ b ha hz).ne e).elim
  · subst z
    exact (lt_trichotomy a b).resolve_left (fun l => (shift _ _ (y*y+y) l).ne e)
      |>.resolve_right (fun l => (shift _ _ (y*y+y) l).ne e.symm)
  · exact ((sep _ _ _ a hb hz).ne e.symm).elim
