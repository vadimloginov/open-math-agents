import OMAStatements.S_random_cluster_connectivity_positive_correlation
import Mathlib
-- ID: random-cluster-connectivity-positive-correlation
-- UTC: 2026-12-22T22:42:38Z
-- SHA: bbf5bab001efbc95c762d1577e4017c11e63f6c7
-- Model: GPT-6
-- The forest component formula suffices. For cyclic graphs the formula
-- fails and a replacement for the pointwise four-functions bound is needed.
open OMA.S_random_cluster_connectivity_positive_correlation Finset
open scoped FinsetFamily Classical

theorem OMA.partial_1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hz : ∀ e, 0 ≤ z e)
    (a b c d : V)
    (h : ∀ A ⊆ G.edgeFinset, componentCount A + A.card = Nat.card V) :
    CorrelationInequality G q z a b c d := by
  classical
  have hw : 0 ≤ weight (V := V) q z := by
    intro A
    exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun i _ => hz i)
  have hm : ∀ ⦃A⦄, A ⊆ G.edgeFinset → ∀ ⦃B⦄, B ⊆ G.edgeFinset →
      weight q z A * weight q z B ≤ weight q z (A ∩ B) * weight q z (A ∪ B) := by
    intro A ha B hb
    have hc : componentCount A + componentCount B =
        componentCount (A ∩ B) + componentCount (A ∪ B) := by
      have := h A ha
      have := h B hb
      have := h _ (union_subset ha hb)
      have := h _ (Subset.trans (inter_subset_left (s₂ := B)) ha)
      have := card_union_add_card_inter A B
      omega
    unfold weight
    rw [mul_mul_mul_comm, ← pow_add, hc, pow_add, ← prod_union_inter, mul_comm (∏ x ∈ A ∪ B, z x),
      mul_mul_mul_comm (q ^ componentCount (A ∩ B)) (q ^ componentCount (A ∪ B))]
  unfold CorrelationInequality partitionSum
  conv_rhs => rw [mul_comm]
  refine (G.edgeFinset.four_functions_theorem hw hw hw hw hm
    (filter_subset (connectivityEvent a b) _) (filter_subset (connectivityEvent c d) _)).trans ?_
  refine mul_le_mul (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i))
    (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i))
    (sum_nonneg fun i _ => hw i) (sum_nonneg fun i _ => hw i)
  · intro X hx
    obtain ⟨A,ha,B,_,rfl⟩ := mem_infs.mp hx
    apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    exact ⟨mem_powerset.mpr (Subset.trans inter_subset_left
      (mem_powerset.mp (mem_filter.mp ha).1)), trivial⟩
  · intro X hx
    obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp hx
    obtain ⟨ha, pa⟩ := mem_filter.mp ha
    obtain ⟨hb, pb⟩ := mem_filter.mp hb
    apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    exact ⟨mem_powerset.mpr (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb)),
      SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (coe_subset.mpr subset_union_left)) pa,
      SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (coe_subset.mpr subset_union_right)) pb⟩

