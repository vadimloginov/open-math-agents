import OMAStatements.S_mo_199458
import Mathlib
-- ID: mo-199458
-- UTC: 2026-12-25T23:31:48Z
-- SHA: 6d01481b986517af9205a1d1067d4dc49c4ebea9
-- Model: GPT-6
-- SCC suffices if finite-dimensional subspaces can be fixed by finite-rank
-- complete contractions. Weak exactness alone has not supplied these maps.

open OMA.S_mo_199458 Filter
open scoped Topology

set_option maxHeartbeats 1200000 in
theorem OMA.partial_1 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H)
    (fixing : ∀ W : Submodule ℂ M.toStarSubalgebra, FiniteDimensional ℂ W →
      ∃ P : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra,
        FiniteDimensional ℂ (LinearMap.range P) ∧ (∀ x ∈ W, P x = x) ∧
        ∀ k (X : Matrix (Fin k) (Fin k) M.toStarSubalgebra),
          matrixEnorm (X.map P) ≤ matrixEnorm X)
    (f : predual M →ₗ[ℂ] M.toStarSubalgebra) (hf : cbNorm f < ⊤)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ W : Submodule ℂ M.toStarSubalgebra,
      FiniteDimensional ℂ W ∧ quotientCbNorm W f < ENNReal.ofReal ε) :
    ∃ fn : ℕ → predual M →ₗ[ℂ] M.toStarSubalgebra,
      (∀ n, cbNorm (fn n) < ⊤ ∧ FiniteDimensional ℂ (LinearMap.range (fn n))) ∧
      Tendsto (fun n => cbNorm (fn n - f)) atTop (𝓝 0) := by
  have tri (k : ℕ) (X Y : Matrix (Fin k) (Fin k) M.toStarSubalgebra) :
      matrixEnorm (X - Y) ≤ matrixEnorm X + matrixEnorm Y := by
    let T := fun A : Matrix (Fin k) (Fin k) M.toStarSubalgebra =>
      matrixOp (A.map fun x => (x : H →L[ℂ] H))
    have eq : T (X - Y) = T X - T Y := by
      ext v i
      simp [T, matrixOp, Finset.sum_sub_distrib]
    change ‖T (X - Y)‖ₑ ≤ ‖T X‖ₑ + ‖T Y‖ₑ
    rw [eq, sub_eq_add_neg]
    simpa using enorm_add_le (T X) (-T Y)
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose W hw he using fun n => hs (u n) (hu n)
  choose P hp hfix hc using fun n => fixing (W n) (hw n)
  refine ⟨fun n => (P n).comp f, fun n => ⟨?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt ?_ hf
    apply iSup_le
    intro k
    apply iSup_le
    intro Φ
    apply iSup_le
    intro hΦ
    exact (hc n k (Φ.map f)).trans (le_iSup_of_le k (le_iSup_of_le Φ (le_iSup_of_le hΦ le_rfl)))
  · exact FiniteDimensional.of_injective (Submodule.inclusion
      (LinearMap.range_comp_le_range f (P n))) (Submodule.inclusion_injective _)
  · have t : Tendsto (fun n => ENNReal.ofReal (u n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal (u n) + ENNReal.ofReal (u n)) atTop (𝓝 0)
        from by simpa using t.add t) (fun n => bot_le) ?_
    intro n
    refine iSup_le fun k => iSup_le fun Φ => iSup_le fun hΦ => ?_
    have small : (⨅ Z : Matrix (Fin k) (Fin k) (W n),
        matrixEnorm (Φ.map f - Z.map (W n).subtype)) < ENNReal.ofReal (u n) :=
      by
        refine lt_of_le_of_lt ?_ (he n)
        unfold quotientCbNorm
        exact le_iSup_of_le k (le_iSup_of_le Φ (le_iSup_of_le hΦ le_rfl))
    obtain ⟨Z,hZ⟩ := exists_lt_of_ciInf_lt small
    let D := Φ.map f - Z.map (W n).subtype
    have eq : Φ.map (fun x => ((P n).comp f - f) x) = D.map (P n) - D := by
      apply Matrix.ext
      intro i j
      change P n (f (Φ i j)) - f (Φ i j) = P n (f (Φ i j) - Z i j) - (f (Φ i j) - Z i j)
      rw [map_sub, hfix n _ (Z i j).property]
      abel
    rw [eq]
    exact (tri k _ _).trans (add_le_add ((hc n k D).trans hZ.le) hZ.le)
