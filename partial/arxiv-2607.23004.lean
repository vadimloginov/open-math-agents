import OMAStatements.S_arxiv_2607_23004
import Mathlib
-- ID: arxiv-2607.23004
-- UTC: 2026-12-26T12:41:46Z
-- SHA: 54ff370a6ae9a27753b771bde97238d17b3bd572
-- Model: GPT-6
-- Common point for each fixed-step subfamily (Proposition 7.4).
-- The centres may differ across steps, and arbitrary non-AP members
-- still need to be counted to obtain the sharp upper bound.
open OMA.S_arxiv_2607_23004

theorem OMA.partial_1 {N d : ℕ} {A B : Finset (Finset ℕ)}
    (h : IsArithInterFamily N A) (sub : B ⊆ A) (ne : B.Nonempty)
    (hd : 0 < d)
    (hap : ∀ S ∈ B, ∃ a k : ℕ, 0 < k ∧
      S = (Finset.range k).image (fun i => a + i * d)) :
    ∃ x : ℕ, ∀ S ∈ B, x ∈ S := by
  classical
  choose! a k hk he using hap
  obtain ⟨T, ht, hm⟩ := Finset.exists_max_image B a ne
  refine ⟨a T, fun S hs => ?_⟩
  by_cases eq : S = T
  · subst S
    have H : a T ∈ (Finset.range (k T)).image (fun i => a T + i * d) := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hk T ht), ?_⟩
      simp
    rw [← he T ht] at H
    exact H
  obtain ⟨b, e, l, hl, _, hi⟩ := h.2 S (sub hs) T (sub ht) eq
  have hb : b ∈ S ∩ T := by
    rw [hi]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hl, by simp⟩
  obtain ⟨bs, bt⟩ := Finset.mem_inter.mp hb
  rw [he S hs] at bs ⊢
  rw [he T ht] at bt
  obtain ⟨i, hi', ei⟩ := Finset.mem_image.mp bs
  obtain ⟨j, _, ej⟩ := Finset.mem_image.mp bt
  have hle := hm S hs
  have ji : j ≤ i := by
    by_contra! hlt
    have := Nat.mul_lt_mul_of_pos_right hlt hd
    omega
  refine Finset.mem_image.mpr ⟨i - j, Finset.mem_range.mpr
    (lt_of_le_of_lt (Nat.sub_le i j) (Finset.mem_range.mp hi')), ?_⟩
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right d ji
  omega

