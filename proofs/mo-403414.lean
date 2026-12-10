import OMAStatements.S_mo_403414
import Mathlib

-- Problem: mo-403414
-- Upstream: https://mathoverflow.net/questions/403414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_403414
open Polynomial

theorem deriv0 {ι : Type} [DecidableEq ι] (a : ι → ℂ) (s : Finset ι) :
    (∏ i ∈ s, (1 - C (a i) * X : ℂ[X])).derivative.eval 0 = -∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, derivative_mul, eval_add, eval_mul, eval_mul, ih,
      Finset.sum_insert hi]
    simp [eval_prod]
    ring

theorem hp (a w : ℂ) (h : ‖1 - a‖ ≤ 1) (hi : 1 - a * w = 0) : 1 / 2 ≤ w.re := by
  have haw : a * w = 1 := by linear_combination -hi
  have ha : a ≠ 0 := by rintro rfl; simp at haw
  have hw : w = a⁻¹ := eq_inv_of_mul_eq_one_right haw
  have hn : Complex.normSq a ≤ 2 * a.re := by
    have h1 : Complex.normSq (1 - a) ≤ 1 := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg (1 - a)]
    rw [Complex.normSq_apply] at h1 ⊢
    simp at h1
    nlinarith
  have hpos : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  rw [hw, Complex.inv_re, le_div_iff₀ hpos]
  linarith

theorem pr (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ρ : ℂ) (h : 1 / 2 ≤ ρ.re) :
    ‖(t : ℂ) - ρ‖ ≤ ‖0 - ρ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ 2 * ρ.re - t)]

theorem prodbound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, 1 / 2 ≤ ρ.re) :
    ‖(s.map (fun ρ => (t : ℂ) - ρ)).prod‖ ≤ ‖(s.map (fun ρ => (0 : ℂ) - ρ)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons ρ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (pr t ht0 ht1 ρ (hs ρ (Multiset.mem_cons_self _ _)))
      (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))) (norm_nonneg _) (norm_nonneg _)

theorem key (n : ℕ) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖(∏ i : Fin n, z i) - 1‖ ≤ ‖(∑ i : Fin n, z i) - (n : ℂ)‖ := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℂ, ∀ i, a i = 1 - z i := ⟨_, fun _ => rfl⟩
  have hz' : ∀ i, ‖1 - a i‖ ≤ 1 := by intro i; rw [ha]; simpa using hz i
  have e1 : ∏ i, (1 - a i * 1) = ∏ i, z i := by simp [ha]
  have e2 : ∏ i, (1 - a i * 0) = 1 := by simp
  have e3 : -∑ i, a i = ∑ i, z i - (n : ℂ) := by simp [ha, Finset.sum_sub_distrib]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ[X], φ = ∏ i, (1 - C (a i) * X : ℂ[X]) := ⟨_, rfl⟩
  have ev : ∀ w, φ.eval w = ∏ i, (1 - a i * w) := by intro w; simp [hφ, eval_prod]
  have dφ0 : φ.derivative.eval 0 = -∑ i, a i := by rw [hφ]; exact deriv0 a Finset.univ
  by_cases hdeg : 0 < φ.degree
  · have hroot : ∀ ρ, φ.derivative ≠ 0 → φ.derivative.eval ρ = 0 → 1 / 2 ≤ ρ.re := by
      intro ρ hne h0
      have hmem : ρ ∈ φ.derivative.rootSet ℂ := by
        rw [mem_rootSet, coe_aeval_eq_eval]; exact ⟨hne, h0⟩
      have hsub := rootSet_derivative_subset_convexHull_rootSet hdeg hmem
      have hhull : convexHull ℝ (φ.rootSet ℂ) ⊆ {w : ℂ | 1 / 2 ≤ w.re} := by
        refine convexHull_min (fun w hw => ?_) (convex_halfSpace_re_ge _)
        rw [mem_rootSet, coe_aeval_eq_eval] at hw
        obtain ⟨-, hw0⟩ := hw
        rw [ev, Finset.prod_eq_zero_iff] at hw0
        obtain ⟨i, -, hi⟩ := hw0
        exact hp (a i) w (hz' i) hi
      exact hhull hsub
    have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖φ.derivative.eval (t : ℂ)‖ ≤ ‖φ.derivative.eval 0‖ := by
      intro t ht
      by_cases hd0 : φ.derivative = 0
      · simp [hd0]
      have hsplit := (IsAlgClosed.splits φ.derivative).eq_prod_roots
      have evd : ∀ w, φ.derivative.eval w = φ.derivative.leadingCoeff *
          (φ.derivative.roots.map (fun ρ => w - ρ)).prod := by
        intro w
        conv_lhs => rw [hsplit]
        rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        congr 2
        exact Multiset.map_congr rfl (fun ρ _ => by simp)
      rw [evd, evd, norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact prodbound t ht.1 ht.2.le _ (fun ρ hρ => hroot ρ hd0 ((mem_roots hd0).mp hρ))
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ => φ.eval (t : ℂ)) (f' := fun t : ℝ => φ.derivative.eval (t : ℂ))
      (C := ‖φ.derivative.eval 0‖)
      (fun t _ => ((φ.hasDerivAt (t : ℂ)).comp_ofReal).hasDerivWithinAt) hb
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at hmv
    rw [ev 1, ev 0, dφ0, e1, e2, e3] at hmv
    exact hmv
  · have hC := eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have h10 : φ.eval 1 = φ.eval 0 := by rw [hC]; simp
    rw [ev 1, ev 0, e1, e2] at h10
    rw [h10, sub_self, norm_zero]
    exact norm_nonneg _

end OMA.Aux_mo_403414

theorem OMA.solution : type_of% @OMA.S_mo_403414.main := OMA.Aux_mo_403414.key
