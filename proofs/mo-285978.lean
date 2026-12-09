import OMAStatements.S_mo_285978
import Mathlib

-- Problem: mo-285978
-- Upstream: https://mathoverflow.net/questions/285978
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux285978
open OMA.S_mo_285978

theorem val_eq (z : Z) : z.val = graphPoint z.val.1 := by
  obtain ⟨n, hn⟩ := z.2
  rw [← hn]; rfl

noncomputable def zpt (n : ℕ) : Z := ⟨graphPoint n, n, rfl⟩

noncomputable def g (z : Z) : ℝ := (z.val.1 : ℝ) ^ 2

theorem g_inj : Function.Injective g := by
  intro a b h
  unfold g at h
  have h1 : a.val.1 ^ 2 = b.val.1 ^ 2 := by exact_mod_cast h
  have h2 : a.val.1 = b.val.1 := Nat.pow_left_injective (by norm_num) h1
  apply Subtype.ext
  rw [val_eq a, val_eq b, h2]

theorem level_mem (n : ℕ) : level n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold level
  refine ⟨by positivity, ?_⟩
  apply inv_le_one_of_one_le₀
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem level_inj : Function.Injective level := by
  intro a b h
  unfold level at h
  have := inv_injective h
  exact_mod_cast (add_right_cancel this)

theorem discrete_Z : DiscreteTopology Z := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro z
  have ho : IsOpen ((fun w : Z => w.val.1) ⁻¹' {z.val.1}) :=
    (isOpen_discrete _).preimage (continuous_fst.comp continuous_subtype_val)
  convert ho using 1
  ext w
  simp only [Set.mem_singleton_iff, Set.mem_preimage]
  constructor
  · rintro rfl; rfl
  · intro h
    apply Subtype.ext
    rw [val_eq w, val_eq z, h]

end OMA.Aux285978

open OMA.Aux285978 OMA.S_mo_285978 in
theorem OMA.solution : type_of% @OMA.S_mo_285978.main := by
  refine ⟨?_, MetricSpace.induced g g_inj inferInstance, ?_, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨{y | y.1 = x.1 ∧ y.2 ≠ level x.1}, ?_, ?_, ?_⟩
    · rintro y ⟨h1, h2⟩ ⟨n, hn⟩
      have e1 : y.1 = n := by rw [← hn]; rfl
      have e2 : y.2 = level n := by rw [← hn]; rfl
      exact h2 (by rw [e2, ← e1, h1])
    · have h1 : IsOpen {y : ℕ × ℝ | y.1 = x.1} :=
        (isOpen_discrete {x.1}).preimage continuous_fst
      have h2 : IsOpen {y : ℕ × ℝ | y.2 ≠ level x.1} :=
        isOpen_ne_fun continuous_snd continuous_const
      exact h1.inter h2
    · refine ⟨rfl, fun h => hx ⟨x.1, ?_⟩⟩
      ext
      · rfl
      · exact h.symm
  · have := discrete_Z
    rw [DiscreteTopology.eq_bot (α := Z)]
    apply eq_bot_of_singletons_open
    intro z
    rw [UniformSpace.toTopologicalSpace_comap, isOpen_induced_iff]
    refine ⟨Metric.ball (g z) (1 / 2), Metric.isOpen_ball, ?_⟩
    ext w
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff, Real.dist_eq]
    constructor
    · intro h
      by_contra hne
      have hne' : w.val.1 ≠ z.val.1 := fun e => hne (Subtype.ext (by rw [val_eq w, val_eq z, e]))
      unfold g at h
      have : (1 : ℝ) ≤ |(w.val.1 : ℝ) ^ 2 - (z.val.1 : ℝ) ^ 2| := by
        rcases Nat.lt_or_gt_of_ne hne' with hl | hl
        · have : w.val.1 ^ 2 + 1 ≤ z.val.1 ^ 2 := by
            have := Nat.pow_lt_pow_left hl (by norm_num : (2:ℕ) ≠ 0); omega
          have : (w.val.1 : ℝ) ^ 2 + 1 ≤ (z.val.1 : ℝ) ^ 2 := by exact_mod_cast this
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : z.val.1 ^ 2 + 1 ≤ w.val.1 ^ 2 := by
            have := Nat.pow_lt_pow_left hl (by norm_num : (2:ℕ) ≠ 0); omega
          have : (z.val.1 : ℝ) ^ 2 + 1 ≤ (w.val.1 : ℝ) ^ 2 := by exact_mod_cast this
          rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · rintro rfl; simp
  · intro z z' h
    have e : z = z' := by
      have h2 : level z.val.1 = level z'.val.1 := by
        have a := congrArg Prod.snd (val_eq z)
        have b := congrArg Prod.snd (val_eq z')
        simp only [graphPoint] at a b
        rw [← a, ← b]; exact h
      have := level_inj h2
      exact Subtype.ext (by rw [val_eq z, val_eq z', this])
    subst e
    rw [@dist_self Z (MetricSpace.induced g g_inj inferInstance).toPseudoMetricSpace, dist_self]
  · rintro ⟨D, hc, hh, hle⟩
    let F : ℝ × ℝ → ℝ := fun st => @dist (ℕ × ℝ) D.toDist ((0 : ℕ), st.1) ((0 : ℕ), st.2)
    have hF : Continuous F :=
      hc.comp (by fun_prop : Continuous fun st : ℝ × ℝ => (((0 : ℕ), st.1), ((0 : ℕ), st.2)))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)).exists_bound_of_continuousOn hF.continuousOn
    have key : ∀ n : ℕ, ((n : ℝ)) ^ 2 ≤ n + C := by
      intro n
      have h1 := hle (zpt n) (zpt 0)
      have h2 := @dist_triangle (ℕ × ℝ) D.toPseudoMetricSpace (n, level n) (0, level n) (0, level 0)
      have h3 := hh n 0 (level n)
      have h4 := hC (level n, level 0) ⟨level_mem n, level_mem 0⟩
      have h5 : (@dist Z (MetricSpace.induced g g_inj inferInstance).toDist (zpt n) (zpt 0)) = (n : ℝ) ^ 2 := by
        show dist (g (zpt n)) (g (zpt 0)) = _
        simp [g, zpt, graphPoint]
      rw [Nat.dist_eq] at h3
      simp only [Nat.cast_zero, sub_zero] at h3
      rw [abs_of_nonneg (Nat.cast_nonneg n)] at h3
      have h6 : F (level n, level 0) ≤ C := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h4)
      rw [h5] at h1
      change (n : ℝ) ^ 2 ≤ @dist (ℕ × ℝ) D.toDist (n, level n) (0, level 0) at h1
      linarith
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C + 2 ≤ n := ⟨⌈C⌉₊ + 2, by
      have := Nat.le_ceil C; push_cast; linarith⟩
    have := key n
    nlinarith
