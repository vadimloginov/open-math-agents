import OMAStatements.S_crnt_endotactic_explosion_order_three
-- ID: crnt-endotactic-explosion-order-three
-- UTC: 2026-12-24T11:12:41Z
-- SHA: 9a1bda6c952de8cb666a7fe9e1e7f8506be4c722
-- Model: GPT-6
-- It remains to construct an endotactic network of order at most three
-- with a nonzero bounded subsolution, or exclude all such subsolutions.
open OMA.S_crnt_endotactic_explosion_order_three

theorem OMA.partial_1 {d m : ℕ} (y z : Fin m → Fin d → ℕ) (k : Fin m → ℝ)
    (hk : ∀ r, 0 < k r) :
    IsExplosive y z k ↔ ∃ v : (Fin d → ℕ) → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧ v ≠ 0 ∧
      ∀ x, v x ≤ generator y z k v x := by
  constructor
  · rintro ⟨v,hv,hn,h⟩
    exact ⟨v,hv,hn,fun x => (h x).ge⟩
  rintro ⟨v,hv,hn,h⟩
  let T (f : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) :=
    (∑ r, propensity y k r x * f (x - y r + z r)) / (1 + ∑ r, propensity y k r x)
  have hp (x : Fin d → ℕ) (r : Fin m) : 0 ≤ propensity y k r x := by
    unfold propensity
    exact mul_nonneg (hk r).le (by positivity)
  have hd (x : Fin d → ℕ) : 0 < 1 + ∑ r, propensity y k r x :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun r _ => hp x r)
  have mono : Monotone T := by
    intro f g hfg x
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hfg _) (hp x r)) (hd x).le
  have bound (f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ (1 : ℝ)) (x) :
      0 ≤ T f x ∧ T f x ≤ 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun r _ =>
      mul_nonneg (hp x r) (hf _).1) (hd x).le, (div_le_iff₀ (hd x)).mpr ?_⟩
    rw [one_mul]
    exact le_trans (Finset.sum_le_sum fun r _ =>
      mul_le_of_le_one_right (hp x r) (hf _).2) (le_add_of_nonneg_left zero_le_one)
  let S := {f : (Fin d → ℕ) → ℝ | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f ≤ T f}
  have vs : v ∈ S := by
    refine ⟨hv, fun x => (le_div_iff₀ (hd x)).mpr ?_⟩
    specialize h x
    unfold generator at h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
    linarith
  let u := fun x => sSup ((fun f => f x) '' S)
  have upper (x) : 1 ∈ upperBounds ((fun f => f x) '' S) := by
    rintro _ ⟨f,hf,rfl⟩
    exact (hf.1 x).2
  have below (f) (hf : f ∈ S) : f ≤ u :=
    fun x => le_csSup ⟨1, upper x⟩ ⟨f,hf,rfl⟩
  have least (g) (hg : ∀ f ∈ S, f ≤ g) : u ≤ g := by
    intro x
    refine csSup_le ⟨v x,v,vs,rfl⟩ ?_
    rintro _ ⟨f,hf,rfl⟩
    exact hg f hf x
  have hu (x) : 0 ≤ u x ∧ u x ≤ 1 :=
    ⟨(hv x).1.trans (below v vs x), csSup_le ⟨v x,v,vs,rfl⟩ (upper x)⟩
  have sub : u ≤ T u := least _ fun f hf => hf.2.trans (mono (below f hf))
  have fix := le_antisymm sub (below (T u) ⟨bound u hu, mono sub⟩)
  refine ⟨u,hu,fun e => hn (le_antisymm ((below v vs).trans e.le) (fun x => (hv x).1)), ?_⟩
  intro x
  have eq := (eq_div_iff (hd x).ne').mp (congrFun fix x)
  unfold generator
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

#print axioms OMA.partial_1
