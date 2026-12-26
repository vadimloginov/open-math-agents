import OMAStatements.S_arxiv_2410_10147
import Mathlib

-- ID: arxiv-2410.10147
-- UTC: 2026-12-26T10:39:15Z
-- SHA: 0b0048b81653eaed7ab6d4b6b14954a88fae61ad
-- Model: GPT-6
-- It remains to prove the asymmetric bound for all balanced functions.
open OMA.S_arxiv_2410_10147

theorem OMA.partial_1 (n : ℕ) (ρ : ℝ)
    (h : ∀ f : Cube n → Bool, Balanced f → ∀ k : Fin n, ∀ s : Bool,
      stab ρ f ≤ stab ρ (fun x => x k == s))
    (f : Cube n → Bool) (hf : Balanced f) (k : Fin n) (s : Bool) :
    stabSym ρ f ≤ stabSym ρ (fun x => x k == s) := by
  have split (g : Cube n → Bool) :
      stabSym ρ g = stab ρ g + stab ρ (fun x => !(g x)) := by
    have comp (x : Cube n) : noise ρ (fun y => !(g y)) x = 1 - noise ρ g x := by
      rw [eq_sub_iff_add_eq]
      unfold noise
      rw [← Finset.sum_add_distrib]
      let p (i : Fin n) (b : Bool) := if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2
      calc
        _ = ∑ y : Cube n, ∏ i, p i (y i) := by
          apply Finset.sum_congr rfl
          intro y _
          cases e : g y <;> simp [e, p]
        _ = ∏ i, ∑ b : Bool, p i b := (Fintype.prod_sum (κ := fun _ : Fin n => Bool) p).symm
        _ = 1 := by
          apply Finset.prod_eq_one
          intro i _
          cases e : x i <;> simp [p, e] <;> ring
    simp only [stabSym, stab, comp, Finset.sum_add_distrib, mul_add]
  have hc : Balanced (fun x => !(f x)) := by
    have t := Finset.univ.card_filter_add_card_filter_not (fun x : Cube n => f x = true)
    simp [Cube] at t
    unfold OMA.S_arxiv_2410_10147.Balanced at *
    simp
    change (Finset.univ.filter fun x => f x = true).card + (Finset.univ.filter fun x => f x = false).card = 2 ^ n at t
    omega
  have e : (fun x : Cube n => !(x k == s)) = (fun x => x k == !s) := by
    funext x
    cases s <;> cases x k <;> rfl
  rw [split, split, e]
  exact add_le_add (h f hf k s) (h _ hc k (!s))

#print axioms OMA.partial_1
