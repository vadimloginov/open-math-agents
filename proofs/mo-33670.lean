import OMAStatements.S_mo_33670
import Mathlib

-- Problem: mo-33670
-- Upstream: https://mathoverflow.net/questions/33670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_33670.main := by
  have hsinA : ∀ z : ℂ, AnalyticAt ℂ Complex.sin z := fun z =>
    Complex.analyticAt_sin
  have hsinM : MeromorphicOn Complex.sin Set.univ := fun z _ => (hsinA z).meromorphicAt
  have hinvM : MeromorphicOn (Complex.sin)⁻¹ Set.univ := hsinM.inv
  have hW : ∀ c : ℂ, OMA.S_mo_33670.Window c = {c} := by
    intro c
    ext d
    simp only [OMA.S_mo_33670.Window, Set.mem_setOf_eq, Set.mem_singleton_iff]
    classical
    constructor
    · rintro ⟨h, -⟩
      by_contra hd
      have : d - c ≠ 0 := sub_ne_zero.2 hd
      rw [meromorphicOrderAt_const] at h
      simp [this] at h
    · rintro rfl
      refine ⟨?_, fun z _ => ?_⟩ <;> rw [meromorphicOrderAt_const] <;> simp
  refine ⟨?_, ⟨hinvM, ?_⟩, ?_⟩
  · intro f S hf K hK hKc
    have hfK : MeromorphicOn f K := hf.mono_set hK
    refine ⟨hfK, ?_⟩
    apply ((MeromorphicOn.divisor f K).finiteSupport hKc).subset
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    exact ne_of_lt hz
  · rintro ⟨-, hfin⟩
    obtain ⟨x, hx, hcx⟩ : ∃ x ∈ Set.Icc (1 : ℝ) 2, Real.cos x = 0 :=
      intermediate_value_Icc' (by norm_num) (by fun_prop : Continuous Real.cos).continuousOn
        ⟨le_of_lt Real.cos_two_neg, le_of_lt Real.cos_one_pos⟩
    set w : ℂ := (x : ℂ)
    have hcw : Complex.cos w = 0 := by rw [← Complex.ofReal_cos, hcx]; simp
    have hsw : Complex.sin w ≠ 0 := by
      intro h
      have := Complex.sin_sq_add_cos_sq w
      rw [h, hcw] at this
      norm_num at this
    have hs2 : Complex.sin (2 * w) = 0 := by rw [Complex.sin_two_mul, hcw]; ring
    have hzero : ∀ n : ℕ, Complex.sin ((n : ℂ) * (2 * w)) = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [add_mul, one_mul, Complex.sin_add, ih, hs2]; ring
    have h0 : meromorphicOrderAt Complex.sin w ≠ ⊤ := by
      have := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hsinM _ (Set.mem_univ _))).1
        ⟨Complex.sin w, hsw,
          ((hsinA _).continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩
      rw [this]; simp
    have hw0 : (2 * w) ≠ 0 := by
      have : (x : ℂ) ≠ 0 := by
        have : x ≠ 0 := by linarith [hx.1]
        exact_mod_cast this
      simpa [w] using this
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) * (2 * w))) _ _ hfin
    · intro a b h
      have : (a : ℂ) = b := mul_right_cancel₀ hw0 h
      exact_mod_cast this
    · intro n
      simp only [Set.mem_setOf_eq]
      rw [MeromorphicOn.divisor_apply hinvM (Set.mem_univ _), meromorphicOrderAt_inv]
      have hne := hsinM.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ _) (Set.mem_univ ((n : ℂ) * (2 * w))) h0
      have hpos : 0 < meromorphicOrderAt Complex.sin ((n : ℂ) * (2 * w)) := by
        rw [← tendsto_zero_iff_meromorphicOrderAt_pos (hsinM _ (Set.mem_univ _))]
        have := ((hsinA ((n : ℂ) * (2 * w))).continuousAt.tendsto).mono_left
          (nhdsWithin_le_nhds (s := {((n : ℂ) * (2 * w))}ᶜ))
        rwa [hzero n] at this
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
      rw [← hm] at hpos ⊢
      have : (0 : ℤ) < m := by exact_mod_cast hpos
      rw [show -((m : ℤ) : WithTop ℤ) = ((-m : ℤ) : WithTop ℤ) from rfl]
      simp only [WithTop.untop₀_coe]
      omega
  · intro c
    refine ⟨⟨fun z _ => MeromorphicAt.const c z, ?_⟩, hW c, ?_⟩
    · rw [MeromorphicOn.divisor_const]; simp
    · rw [hW c]
      exact not_isOpen_singleton c
