import OMAStatements.S_mo_43964
import Mathlib
-- ID: mo-43964
-- UTC: 2026-12-26T13:06:26Z
-- SHA: 1d2bce977fad7a4c3d256bd105b557485cc8b0a4
-- Model: GPT-6
-- Uniform expansion over a fixed number of steps rules out Følner balls.
-- This includes pinched exponential growth as in the MathOverflow answer.
-- The original one-sided exponential lower bound gives no such comparison here.
open OMA.S_mo_43964 Filter Topology Pointwise

theorem OMA.partial_1 {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (m : ℕ) (c : ℝ) (hc : 1 < c)
    (h : ∀ k, c * (ball S k).card ≤ ((ball S (m + k)).card : ℝ))
    (φ : ℕ → ℕ) : ¬ IsFolner (fun n => ball S (φ n)) := by
  intro hf
  let F := fun n => ball S (φ n)
  let D := fun n (g : G) => symmDiff (g • F n) (F n)
  have ht : Tendsto (fun n => ∑ g ∈ ball S m, ((D n g).card : ℝ) / (F n).card)
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (ball S m) (fun g _ => hf.2 g))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < c - 1 by linarith))).exists
  have hp : (0 : ℝ) < (F n).card := by exact_mod_cast (hf.1 n).card_pos
  rw [← Finset.sum_div, div_lt_iff₀ hp] at hn
  have hs : ball S (m + φ n) \ F n ⊆ (ball S m).biUnion (D n) := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    rw [ball, pow_add] at hx
    obtain ⟨g, hg, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_symmDiff.mpr
      (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩, hx'⟩)⟩
  have hb : (ball S (m + φ n)).card ≤ (∑ g ∈ ball S m, (D n g).card) + (F n).card :=
    Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right ((Finset.card_le_card hs).trans Finset.card_biUnion_le) _)
  have hb' : ((ball S (m + φ n)).card : ℝ) ≤
      (∑ g ∈ ball S m, ((D n g).card : ℝ)) + (F n).card := by exact_mod_cast hb
  have hh : c * (F n).card ≤ ((ball S (m + φ n)).card : ℝ) := h _
  linarith

theorem OMA.partial_2 {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (a b q : ℝ) (ha : 0 < a) (hq : 1 < q)
    (lo : ∀ k : ℕ, a * q ^ k ≤ ((ball S k).card : ℝ))
    (hi : ∀ k : ℕ, ((ball S k).card : ℝ) ≤ b * q ^ k)
    (φ : ℕ → ℕ) : ¬ IsFolner (fun n => ball S (φ n)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * b / a) hq
  apply OMA.partial_1 S m 2 (by norm_num) _ φ
  intro k
  calc
    _ ≤ 2 * (b * q ^ k) := by gcongr; exact hi k
    _ = 2 * b * q ^ k := by ring
    _ ≤ q ^ m * a * q ^ k := by
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hm).le (by positivity)
    _ = a * q ^ (m + k) := by rw [pow_add]; ring
    _ ≤ _ := lo _


