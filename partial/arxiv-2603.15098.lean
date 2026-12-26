import OMAStatements.S_arxiv_2603_15098
import Mathlib

-- ID: arxiv-2603.15098
-- UTC: 2026-12-26T14:25:39Z
-- SHA: dca0e776dfd839979741ba502e7488cb6904049c
-- Model: GPT-6
-- It remains to construct a conformal image V with such an exhaustion,
-- round limiting components and totally disconnected remainder.
open Set OMA.S_arxiv_2603_15098

theorem OMA.partial_1 (V M : Set Sphere) (K : ℕ → Set Sphere)
    (ho : IsOpen V) (hc : IsConnected V) (hu : (⋃ n, K n) = V)
    (hm : M ⊆ Vᶜ)
    (hd : ∀ p ∈ M, IsRoundClosedDisk (⋂ n, connectedComponentIn (K n)ᶜ p) ∧
      IsPreconnected (⋂ n, connectedComponentIn (K n)ᶜ p))
    (ht : IsTotallyDisconnected (Vᶜ \ ⋃ p ∈ M, ⋂ n, connectedComponentIn (K n)ᶜ p)) :
    IsCircleDomain V := by
  have eq (p : Sphere) (hp : p ∈ M) :
      connectedComponentIn Vᶜ p = ⋂ n, connectedComponentIn (K n)ᶜ p := by
    have sub (n : ℕ) : Vᶜ ⊆ (K n)ᶜ :=
      fun _ hx h => hx (hu ▸ mem_iUnion.mpr ⟨n, h⟩)
    refine Subset.antisymm (subset_iInter fun n => connectedComponentIn_mono p (sub n))
      ((hd p hp).2.subset_connectedComponentIn
        (mem_iInter.mpr fun n => mem_connectedComponentIn (sub n (hm hp))) ?_)
    intro x hx hv
    rw [← hu] at hv
    obtain ⟨n, hn⟩ := mem_iUnion.mp hv
    exact connectedComponentIn_subset _ _ (mem_iInter.mp hx n) hn
  refine ⟨ho, hc, ?_⟩
  intro x hx
  by_cases h : ∃ p ∈ M, connectedComponentIn Vᶜ x = connectedComponentIn Vᶜ p
  · obtain ⟨p, hp, e⟩ := h
    right
    rw [e, eq p hp]
    exact (hd p hp).1
  left
  have hs : (connectedComponentIn Vᶜ x).Subsingleton := by
    refine ht _ ?_ isPreconnected_connectedComponentIn
    intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
    intro hy'
    obtain ⟨p, hp, hy'⟩ := mem_iUnion₂.mp hy'
    rw [← eq p hp] at hy'
    exact h ⟨p, hp, (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm⟩
  exact ⟨x, hs.eq_singleton_of_mem (mem_connectedComponentIn hx)⟩
