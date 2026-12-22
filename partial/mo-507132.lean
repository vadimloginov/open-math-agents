import Mathlib

-- ID: mo-507132
-- UTC: 2026-12-22T22:15:11Z
-- SHA: dba3c832abf4b78c63b0cb394d40a76de205d78c
-- Model: GPT-6
-- A transverse double point obstructs uniform approximation by embeddings.
-- Still needed: Brouwer for the four-ball and a compact manifold and map
-- satisfying the homotopy conditions with these two sheets in a chart.

theorem OMA.partial_1 {X M E : Type*} [TopologicalSpace X] [MetricSpace M]
    [NormedAddCommGroup E]
    (fixed : ∀ g : E → E, Continuous g →
      Set.MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
      ∃ z ∈ Metric.closedBall (0 : E) 1, g z = z)
    (a b : C(E, X)) (f : C(X, M)) (c : C(M, E)) (U : Set M)
    (inj : Set.InjOn c U) (lip : LipschitzWith 1 c)
    (sheets : ∀ z ∈ Metric.closedBall (0 : E) 1,
      a z ≠ b z ∧ c (f (a z)) - c (f (b z)) = z ∧
      Metric.ball (f (a z)) (1/2) ⊆ U ∧ Metric.ball (f (b z)) (1/2) ⊆ U) :
    ¬ ∃ e : X → M, Topology.IsEmbedding e ∧ ∀ x, dist (e x) (f x) < 1/2 := by
  rintro ⟨e, he, close⟩
  let g := fun z => z - (c (e (a z)) - c (e (b z)))
  have ce := he.continuous
  have cg : Continuous g := by unfold g; fun_prop
  have bound (x : X) : ‖c (f x) - c (e x)‖ < 1/2 := by
    rw [← dist_eq_norm, dist_comm]
    exact lt_of_le_of_lt (by simpa using lip.dist_le_mul (e x) (f x)) (close x)
  have maps : Set.MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have eq : g z = (c (f (a z)) - c (e (a z))) - (c (f (b z)) - c (e (b z))) := by
      unfold g
      nth_rw 1 [← (sheets z hz).2.1]
      abel
    rw [eq]
    exact (norm_sub_le _ _).trans (by linarith [bound (a z), bound (b z)])
  obtain ⟨z, hz, eq⟩ := fixed g cg maps
  obtain ⟨ne, _, ha, hb⟩ := sheets z hz
  apply ne
  apply he.injective
  apply inj (ha (close (a z))) (hb (close (b z)))
  exact sub_eq_zero.mp (sub_eq_self.mp eq)

#print axioms OMA.partial_1
