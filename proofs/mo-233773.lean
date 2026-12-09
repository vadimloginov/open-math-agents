import OMAStatements.S_mo_233773
import Mathlib

-- Problem: mo-233773
-- Upstream: https://mathoverflow.net/questions/233773
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux233773
open OMA.S_mo_233773 Filter Topology

variable {S A : Type} [Fintype S] [Fintype A] {P : S → A → S → ℝ} {r : S → A → ℝ} {γ : ℝ}

lemma step_mono (hP : ∀ s a s', 0 ≤ P s a s') (hγ : 0 ≤ γ) {σ : S → A → ℝ} (hσ : IsPol σ)
    {w w' : S → ℝ} (h : ∀ s, w s ≤ w' s) (s : S) : step P r γ σ w s ≤ step P r γ σ w' s := by
  unfold step
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ ((hσ s).1 a)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hγ
  apply Finset.sum_le_sum
  intro s' _
  exact mul_le_mul_of_nonneg_left (h s') (hP s a s')

lemma step_add_const (hP1 : ∀ s a, ∑ s', P s a s' = 1) {σ : S → A → ℝ} (hσ : IsPol σ)
    (w : S → ℝ) (c : ℝ) (s : S) :
    step P r γ σ (fun s => w s + c) s = step P r γ σ w s + γ * c := by
  unfold step
  have : ∀ a, σ s a * (r s a + γ * ∑ s', P s a s' * (w s' + c)) =
      σ s a * (r s a + γ * ∑ s', P s a s' * w s') + σ s a * (γ * c) := by
    intro a
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP1]
    ring
  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib, ← Finset.sum_mul,
    (hσ s).2, one_mul]

lemma step_dist (hP : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    {σ : S → A → ℝ} (hσ : IsPol σ) (w w' : S → ℝ) :
    dist (step P r γ σ w) (step P r γ σ w') ≤ γ * dist w w' := by
  have key : ∀ (u v : S → ℝ), (∀ s, u s ≤ v s + dist w w') →
      ∀ s, step P r γ σ u s ≤ step P r γ σ v s + γ * dist w w' := by
    intro u v h s
    rw [← step_add_const hP1 hσ v (dist w w') s]
    exact step_mono hP hγ hσ h s
  rw [dist_pi_le_iff (mul_nonneg hγ dist_nonneg)]
  intro s
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 : ∀ s, w s ≤ w' s + dist w w' := fun s => by
    have := dist_le_pi_dist w w' s
    rw [Real.dist_eq] at this
    linarith [le_abs_self (w s - w' s)]
  have h2 : ∀ s, w' s ≤ w s + dist w w' := fun s => by
    have := dist_le_pi_dist w w' s
    rw [Real.dist_eq] at this
    linarith [neg_abs_le (w s - w' s)]
  constructor
  · linarith [key w w' h1 s]
  · linarith [key w' w h2 s]

lemma contr (hP : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) {σ : S → A → ℝ} (hσ : IsPol σ) :
    ContractingWith (⟨γ, hγ⟩ : NNReal) (step P r γ σ) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
  · exact NNReal.coe_lt_coe.1 hγ1
  · exact step_dist hP hP1 hγ hσ w w'

lemma val_eq_fp (hP : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) {σ : S → A → ℝ} (hσ : IsPol σ) :
    Val P r γ σ = ContractingWith.fixedPoint (step P r γ σ) (contr hP hP1 hγ hγ1 hσ) := by
  funext s
  unfold Val
  apply Tendsto.limUnder_eq
  exact (tendsto_pi_nhds.1 (ContractingWith.tendsto_iterate_fixedPoint _ _)) s

lemma val_fix (hP : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) {σ : S → A → ℝ} (hσ : IsPol σ) :
    step P r γ σ (Val P r γ σ) = Val P r γ σ := by
  rw [val_eq_fp hP hP1 hγ hγ1 hσ]
  exact ContractingWith.fixedPoint_isFixedPt _

lemma val_uniq (hP : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) {σ : S → A → ℝ} (hσ : IsPol σ) {w : S → ℝ} (h : step P r γ σ w = w) :
    w = Val P r γ σ := by
  rw [val_eq_fp hP hP1 hγ hγ1 hσ]
  exact ContractingWith.fixedPoint_unique _ h

lemma le_val (hP : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) {σ : S → A → ℝ} (hσ : IsPol σ) {w : S → ℝ}
    (h : ∀ s, w s ≤ step P r γ σ w s) (s : S) : w s ≤ Val P r γ σ s := by
  have hit : ∀ n : ℕ, ∀ s, w s ≤ (step P r γ σ)^[n] w s := by
    intro n
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact (h s).trans (step_mono hP hγ hσ ih s)
  have ht : Tendsto (fun n => (step P r γ σ)^[n] w) atTop (𝓝 (Val P r γ σ)) := by
    rw [val_eq_fp hP hP1 hγ hγ1 hσ]
    exact ContractingWith.tendsto_iterate_fixedPoint _ w
  exact ge_of_tendsto' (tendsto_pi_nhds.1 ht s) (fun n => hit n s)

theorem main' : ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ),
    (∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) → 0 ≤ γ → γ < 1 →
    ∀ pi : S → A → ℝ, IsOpt P r γ pi →
      (∃ d : S → A, ∀ s, 0 < pi s (d s)) ∧
      ∀ d : S → A, (∀ s, 0 < pi s (d s)) → IsOpt P r γ (det d) := by
  intro S A _ _ _ P r γ hP hP1 hγ hγ1 pi hopt
  classical
  obtain ⟨hpi, hle⟩ := hopt
  refine ⟨?_, ?_⟩
  · have : ∀ s, ∃ a, 0 < pi s a := by
      intro s
      by_contra hcon
      push Not at hcon
      have h0 : ∑ a, pi s a ≤ 0 := Finset.sum_nonpos (fun a _ => hcon a)
      linarith [(hpi s).2]
    choose d hd using this
    exact ⟨d, hd⟩
  · intro d hd
    set V := Val P r γ pi with hV
    have hfix : ∀ s, step P r γ pi V s = V s := fun s =>
      congrFun (val_fix hP hP1 hγ hγ1 hpi) s
    have hQ : ∀ s a, r s a + γ * ∑ s', P s a s' * V s' ≤ V s := by
      intro s0 a0
      by_contra hcon
      push Not at hcon
      let σ : S → A → ℝ := fun s a => if s = s0 then (if a = a0 then 1 else 0) else pi s a
      have hσ : IsPol σ := by
        intro s
        by_cases hs : s = s0
        · simp only [σ, hs, if_true]
          refine ⟨fun a => by split_ifs <;> norm_num, by simp⟩
        · simp only [σ, hs, if_false]
          exact hpi s
      have hstep : ∀ w s, step P r γ σ w s =
          if s = s0 then r s0 a0 + γ * ∑ s', P s0 a0 s' * w s' else step P r γ pi w s := by
        intro w s
        by_cases hs : s = s0
        · subst hs; simp [step, σ]
        · simp [step, σ, hs]
      have h1 : ∀ s, V s ≤ step P r γ σ V s := by
        intro s
        rw [hstep]
        split_ifs with hs
        · subst hs; exact hcon.le
        · exact (hfix s).ge
      have h2 := le_val hP hP1 hγ hγ1 hσ h1
      have h3 : step P r γ σ V s0 ≤ step P r γ σ (Val P r γ σ) s0 := step_mono hP hγ hσ h2 s0
      rw [val_fix hP hP1 hγ hγ1 hσ, hstep, if_pos rfl] at h3
      have := hle σ hσ s0
      linarith
    have hQeq : ∀ s a, 0 < pi s a → r s a + γ * ∑ s', P s a s' * V s' = V s := by
      intro s a ha
      have hsum : ∑ a, pi s a * (V s - (r s a + γ * ∑ s', P s a s' * V s')) = 0 := by
        have e := hfix s
        unfold step at e
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hpi s).2, one_mul, e,
          sub_self]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg ((hpi s).1 a)
        (sub_nonneg.2 (hQ s a)))).1 hsum a (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have hdetpol : IsPol (det d) := by
      intro s
      refine ⟨fun a => by unfold det; split_ifs <;> norm_num, by simp [det]⟩
    have hdstep : ∀ s, step P r γ (det d) V s = V s := by
      intro s
      have : step P r γ (det d) V s = r s (d s) + γ * ∑ s', P s (d s) s' * V s' := by
        simp [step, det]
      rw [this]; exact hQeq s (d s) (hd s)
    have hVd : V = Val P r γ (det d) := val_uniq hP hP1 hγ hγ1 hdetpol (funext hdstep)
    refine ⟨hdetpol, fun σ hσ s => ?_⟩
    rw [← hVd]; exact hle σ hσ s

end OMA.Aux233773

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := OMA.Aux233773.main'
