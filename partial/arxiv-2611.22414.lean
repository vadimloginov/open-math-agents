import OMAStatements.S_arxiv_2611_22414
-- ID: arxiv-2611.22414
-- UTC: 2026-12-26T10:35:06Z
-- SHA: ed275a2c5aa61c31a89086c30f5500de31ef9ec8
-- Model: GPT-6
-- Exchange bound and strict positivity of the conjectured coefficient.
-- Identifying it with the small-ball limit remains open.
open OMA.S_arxiv_2611_22414 Finset

theorem OMA.partial_1 {N n : ℕ} (ν e : Fin N → ℕ)
    (he : ∑ j, e j = n)
    (hm : ∀ f, (∑ j, f j = n) → occupationCost n ν e ≤ occupationCost n ν f)
    (i j : Fin N) (l : ℕ) (hl : l < e j) : ν j + l ≤ ν i + e i := by
  by_cases hij : i = j
  · subst i; omega
  let add (f : Fin N → ℕ) (a : Fin N) := fun k => f k + if k = a then 1 else 0
  have mass (f : Fin N → ℕ) (a : Fin N) : ∑ k, add f a k = (∑ k, f k) + 1 := by
    simp [add, sum_add_distrib]
  have cost (f : Fin N → ℕ) (a : Fin N) :
      occupationCost n ν (add f a) = occupationCost n ν f + (ν a + f a) := by
    have step (k : Fin N) : (∑ r ∈ range (add f a k), (ν k + r)) =
        (∑ r ∈ range (f k), (ν k + r)) + if k = a then ν a + f a else 0 := by
      by_cases h : k = a <;> simp [add, h, sum_range_succ]
    simp only [occupationCost, step, sum_add_distrib]
    simp [add_assoc]
  let f := fun k => e k - if k = j then 1 else 0
  have eq : add f j = e := by
    funext k
    by_cases h : k = j
    · subst k; simp [add, f]; omega
    · simp [add, f, h]
  have h := hm (add f i) (by rw [mass, ← mass f j, eq, he])
  rw [← eq, cost, cost] at h
  have hi : f i = e i := by simp [f, hij]
  have hj : f j = e j - 1 := by simp [f]
  omega

theorem OMA.partial_2 {N n : ℕ} (ν e : Fin N → ℕ)
    (he : ∑ j, e j = n)
    (hm : ∀ f, (∑ j, f j = n) → occupationCost n ν e ≤ occupationCost n ν f)
    (μ h : ℕ) : 0 < shellVolume μ h * realParticleConstant n (occupationCost n ν e) ν e := by
  have gs (m : ℕ) : 0 < gammaSuperfactorial m := by
    apply prod_pos
    intro t ht
    have ht' : 0 < t := (mem_Icc.mp ht).1
    exact Real.Gamma_pos_of_pos (by positivity)
  unfold shellVolume realParticleConstant
  refine mul_pos (prod_pos fun s _ => div_pos ?_ ?_) (mul_pos (mul_pos (div_pos ?_ ?_)
    (div_pos (prod_pos fun j _ => gs _) (gs _))) (div_pos ?_ ?_))
  · exact_mod_cast Nat.factorial_pos _
  · exact_mod_cast Nat.factorial_pos _
  · positivity
  · exact Real.Gamma_pos_of_pos (by positivity)
  · refine prod_pos fun i _ => prod_pos fun j _ => prod_pos fun l hl => ?_
    obtain ⟨hl, hn⟩ := mem_filter.mp hl
    have lt := lt_of_le_of_ne (OMA.partial_1 ν e he hm i j l (mem_range.mp hl)) (Ne.symm hn)
    apply Real.Gamma_pos_of_pos
    apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    exact_mod_cast lt
  · refine prod_pos fun j _ => prod_pos fun u hu => ?_
    have hu' := (mem_Icc.mp hu).1
    have : 0 < u := by omega
    exact Real.Gamma_pos_of_pos (by positivity)
