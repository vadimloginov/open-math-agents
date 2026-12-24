import OMAStatements.S_mo_314582
import Mathlib
-- mo-314582
-- 2026-12-24T11:18:56Z
-- ff897eb1b1417b8955668105c5b4b14dc5db8dae
-- Model: GPT-6
-- A closed slice with a unit normal coordinate and stationary tangential
-- metric is minimal. Existence of suitable slices for arbitrary metrics
-- or a metric excluding all minimal hypersurfaces remains unresolved.
open OMA.S_mo_314582

theorem OMA.partial_1 {X : Type} [TopologicalSpace X]
    {A : Atlas 8 X} {g : X → Coefficients 8} (ha : SmoothAtlas A)
    (hg : SmoothMetric A g) {S : Set X} (hne : S.Nonempty) (hc : IsClosed S)
    (hs : ∀ p ∈ S, ∃ a : X, p ∈ (A a).source ∧
      (∀ x ∈ (A a).source, x ∈ S ↔ A a x (Fin.last 7) = 0) ∧
      (∀ k, g a (A a p) (Fin.last 7) k = (1 : Matrix (Fin 8) (Fin 8) ℝ) (Fin.last 7) k) ∧
      (∀ i j : Fin 7, partialAt (fun u => g a u j.castSucc (Fin.last 7)) (A a p) i.castSucc = 0) ∧
      (∀ i j : Fin 7, partialAt (fun u => g a u i.castSucc j.castSucc) (A a p) (Fin.last 7) = 0)) :
    MinimalHypersurface A g S := by
  refine ⟨hne, hc, ?_⟩
  intro p hp
  obtain ⟨a, hpa, slice, row, mixed, normal⟩ := hs p hp
  refine ⟨A a, g a, hpa, slice, ?_, ?_⟩
  · intro b x hx hy
    exact ⟨ha.2 a b x hx hy, ha.2 b a x hy hx, hg.2.2 a b x hx hy⟩
  have pos := hg.2.1 a _ ((A a).map_source hpa)
  have invrow (k : Fin 8) : (g a (A a p))⁻¹ (Fin.last 7) k =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) (Fin.last 7) k := by
    have e := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M (Fin.last 7) k)
      (Matrix.mul_nonsing_inv (g a (A a p)) (isUnit_iff_ne_zero.mpr pos.det_pos.ne'))
    rw [Matrix.mul_apply] at e
    simp only [row, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
    exact e
  unfold TraceFreeSlice
  dsimp only
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  unfold christoffel
  rw [Finset.sum_eq_single (Fin.last 7)]
  · rw [mixed, mixed, normal]
    ring
  · intro k _ hk
    rw [invrow, Matrix.one_apply_ne hk.symm, zero_mul]
  · simp
