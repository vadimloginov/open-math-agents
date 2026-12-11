import OMAStatements.S_mo_331652
import Mathlib

-- Problem: mo-331652
-- Upstream: https://mathoverflow.net/questions/331652
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_331652

open OMA.S_mo_331652 Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma proj_mem (P : ProjectionSpace H) (v : H) : project H P v ∈ P :=
  P.toSubmodule.starProjection_apply_mem v

lemma proj_norm (P : ProjectionSpace H) (v : H) : ‖project H P v‖ ≤ ‖v‖ :=
  P.toSubmodule.norm_starProjection_apply_le v

lemma proj_self (P : ProjectionSpace H) {v : H} (hv : v ∈ P) : project H P v = v :=
  P.toSubmodule.starProjection_eq_self_iff.mpr hv

lemma proj_zero (P : ProjectionSpace H) {v : H} (hv : v ∈ complement H P) :
    project H P v = 0 :=
  P.toSubmodule.starProjection_apply_eq_zero_iff.mpr hv

lemma proj_compl (P : ProjectionSpace H) (v : H) :
    project H (complement H P) v = v - project H P v :=
  P.toSubmodule.starProjection_orthogonal_val v

lemma proj_comp {P Q : ProjectionSpace H} (h : P ≤ Q) (v : H) :
    project H P (project H Q v) = project H P v := by
  have he := Submodule.starProjection_comp_starProjection_of_le
    (U := P.toSubmodule) (V := Q.toSubmodule) h
  exact DFunLike.congr_fun he v

lemma proj_mono {P Q : ProjectionSpace H} (h : P ≤ Q) (v : H) :
    ‖project H P v‖ ≤ ‖project H Q v‖ := by
  rw [← proj_comp h v]
  exact proj_norm P _

lemma proj_diff {P Q : ProjectionSpace H} (h : Q ≤ P) (v : H) :
    project H P v - project H Q v = project H (P ⊓ complement H Q) v := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨P.sub_mem (proj_mem P v) (h (proj_mem Q v)), ?_⟩
    rw [← proj_comp h v]
    exact Q.toSubmodule.sub_starProjection_mem_orthogonal _
  · intro w hw
    change w ∈ P ⊓ complement H Q at hw
    have hp := P.toSubmodule.starProjection_inner_eq_zero v w hw.1
    have hq := Submodule.inner_right_of_mem_orthogonal (proj_mem Q v) hw.2
    rw [show v - (project H P v - project H Q v) =
      v - project H P v + project H Q v by abel, inner_add_left]
    change ⟪v - project H P v, w⟫ = 0 at hp
    rw [hp, hq, add_zero]

lemma small_trace (T : ProjectionTrace H) (v : H) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ P : ProjectionSpace H, T.belongs P →
      T.trace P ≤ δ → ‖project H P v‖ < η := by
  classical
  by_contra! hn
  have hpos (n : ℕ) : 0 < (2⁻¹ : ℝ≥0∞) ^ n :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
  choose Q hQ htr hnorm using fun n : ℕ => hn _ (hpos n)
  let R (k : ℕ) : ProjectionSpace H := ⨆ j : ℕ, Q (k + j)
  have hR (k : ℕ) : T.belongs (R k) := T.iSup_mem _ (fun j => hQ _)
  have hRanti : Antitone R := by
    intro k l hkl
    refine iSup_le fun j => ?_
    exact le_iSup_of_le (l - k + j) (by rw [show k + (l - k + j) = l + j by omega])
  have hRtr (k : ℕ) : T.trace (R k) ≤ (2⁻¹ : ℝ≥0∞) ^ k * 2 := by
    calc
      _ ≤ ∑' j : ℕ, T.trace (Q (k + j)) := T.trace_iSup_le _ (fun j => hQ _)
      _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + j) := ENNReal.tsum_le_tsum (fun j => htr _)
      _ = _ := by simp [pow_add, ENNReal.tsum_mul_left]
  have hI : (⨅ k, R k) = ⊥ := by
    apply T.faithful _ (T.iInf_mem R hR)
    apply le_antisymm _ bot_le
    have hlim : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k * 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) (b := 2) (Or.inr (by norm_num))
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun k =>
      (T.monotone _ _ (T.iInf_mem R hR) (hR k) (iInf_le R k)).trans (hRtr k)
  have hs : (⨆ k, (R k)ᗮ) = ⊤ := by
    have hh : (⨆ k, (R k)ᗮ)ᗮ = ⊥ := by
      rw [← ClosedSubmodule.iInf_orthogonal]
      simpa using hI
    simpa using congrArg (fun P : ProjectionSpace H => Pᗮ) hh
  have hm : Monotone (fun k => ((R k)ᗮ).toSubmodule) :=
    fun i j hij => ClosedSubmodule.orthogonal_le (hRanti hij)
  have hsup : ⊤ ≤ (⨆ k, ((R k)ᗮ).toSubmodule).topologicalClosure := by
    have hh := congrArg ClosedSubmodule.toSubmodule hs
    rw [ClosedSubmodule.toSubmodule_iSup, ClosedSubmodule.toSubmodule_top] at hh
    exact le_of_eq hh.symm
  have hlim := Submodule.starProjection_tendsto_self (fun k => ((R k)ᗮ).toSubmodule) hm v hsup
  have hr : Tendsto (fun k => project H (R k) v) atTop (𝓝 0) := by
    have hh : Tendsto (fun k => v - project H ((R k)ᗮ) v) atTop (𝓝 (v - v)) :=
      tendsto_const_nhds.sub hlim
    have he (k : ℕ) : v - project H ((R k)ᗮ) v = project H (R k) v := by
      simpa only [complement, ClosedSubmodule.orthogonal_orthogonal_eq] using
        (proj_compl ((R k)ᗮ) v).symm
    simpa only [he, sub_self] using hh
  obtain ⟨k, hk⟩ := (NormedAddGroup.tendsto_nhds_zero.mp hr η hη).exists
  have hle : Q k ≤ R k := by simpa [R] using (le_iSup (fun j => Q (k + j)) 0)
  exact (not_lt_of_ge ((hnorm k).trans (proj_mono hle v))) hk

lemma cut_approx (T : ProjectionTrace H) (v : H) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ P E : ProjectionSpace H, T.belongs P → T.belongs E →
      T.trace (complement H E) ≤ δ →
      ‖project H P v - project H (P ⊓ E) v‖ < η := by
  obtain ⟨δ, hδ, hd⟩ := small_trace T v η hη
  refine ⟨δ, hδ, fun P E hp he ht => ?_⟩
  rw [proj_diff inf_le_left]
  exact hd _ (T.inf_mem _ _ hp (T.complement_mem _ (T.inf_mem _ _ hp he)))
    ((T.trace_inf_loss P E hp he).trans ht)

omit [CompleteSpace H] in
lemma range_mem_support (A : PositiveOperator H) (x : A.domain) :
    A.action x ∈ support H A :=
  A.action.range.le_topologicalClosure ⟨x, rfl⟩

omit [CompleteSpace H] in
lemma kernel_action (A : PositiveOperator H) {v : H} (hv : v ∈ complement H (support H A)) :
    ∃ h : v ∈ A.domain, A.action ⟨v, h⟩ = 0 := by
  apply A.selfAdjoint v 0
  intro u
  have h := (ClosedSubmodule.mem_orthogonal (support H A) v).mp hv
    (A.action u) (range_mem_support A u)
  simpa using h

omit [CompleteSpace H] in
lemma kernel_mem (A : PositiveOperator H) (v : A.domain) (hv : A.action v = 0) :
    (v : H) ∈ complement H (support H A) := by
  change (v : H) ∈ A.action.range.closureᗮ
  rw [ClosedSubmodule.orthogonal_closure']
  change (v : H) ∈ A.action.rangeᗮ
  intro y hy
  obtain ⟨w, rfl⟩ := hy
  rw [A.symmetric w v, hv, inner_zero_right]

omit [CompleteSpace H] in
lemma pos_zero (A : PositiveOperator H) (u : A.domain) (hu : ⟪A.action u, (u : H)⟫ = 0) :
    A.action u = 0 := by
  apply A.dense_domain.eq_zero_of_inner_left ℝ
  intro z hz
  let v : A.domain := ⟨z, hz⟩
  have hsym : ⟪A.action v, (u : H)⟫ = ⟪A.action u, (v : H)⟫ :=
    (A.symmetric v u).trans (real_inner_comm _ _)
  have hd : discrim (0 : ℝ) (2 * ⟪A.action u, (v : H)⟫) ⟪A.action v, (v : H)⟫ ≤ 0 := by
    apply discrim_le_zero
    intro t
    have ht := A.positive (t • u + v)
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu, mul_zero, zero_add, hsym] at ht
    nlinarith
  change ⟪A.action u, (v : H)⟫ = 0
  unfold discrim at hd
  nlinarith

lemma proj_inner (P : ProjectionSpace H) (v : H) :
    ⟪v, project H P v⟫ = ‖project H P v‖ ^ 2 := by
  have hh := P.toSubmodule.starProjection_inner_eq_zero v (project H P v) (proj_mem P v)
  change ⟪v - project H P v, project H P v⟫ = 0 at hh
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hh
  linarith

lemma kernel_limit (T : ProjectionTrace H) (A : PositiveOperator H) (B : ℕ → PositiveOperator H)
    (hA : T.belongs (support H A)) (hord : ∀ n, OperatorLE H (B n) A)
    (hc : ConvergesInMeasure H T A B) {v : H}
    (hv : v ∈ complement H (support H A)) :
    Tendsto (fun n => project H (support H (B n)) v) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := cut_approx T v η hη
  filter_upwards [hc 1 one_pos δ hδ] with n hn
  obtain ⟨E, ha, hb, he, ht, _⟩ := hn
  let K := complement H (support H A)
  let u := project H (K ⊓ E) v
  have hum : u ∈ K ⊓ E := proj_mem _ _
  obtain ⟨ha', hAz⟩ := kernel_action A hum.1
  have hbu : u ∈ (B n).domain := hb hum.2
  have hle := hord n u ha' hbu
  rw [hAz, inner_zero_left] at hle
  have hBz := pos_zero (B n) ⟨u, hbu⟩
    (le_antisymm hle ((B n).positive _))
  have hz : project H (support H (B n)) u = 0 :=
    proj_zero _ (kernel_mem (B n) ⟨u, hbu⟩ hBz)
  have hd' := hd K E (T.complement_mem _ hA) he ht
  rw [proj_self K hv] at hd'
  change ‖v - u‖ < η at hd'
  calc
    ‖project H (support H (B n)) v‖ =
        ‖project H (support H (B n)) (v - u)‖ := by rw [map_sub, hz, sub_zero]
    _ ≤ ‖v - u‖ := proj_norm _ _
    _ < η := hd'

lemma range_limit (T : ProjectionTrace H) (A : PositiveOperator H) (B : ℕ → PositiveOperator H)
    (hB : ∀ n, T.belongs (support H (B n))) (hc : ConvergesInMeasure H T A B)
    (x : A.domain) :
    Tendsto (fun n => project H (complement H (support H (B n))) (A.action x)) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro η hη
  let ε := η / 2 / (‖(x : H)‖ + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε * ‖(x : H)‖ ≤ η / 2 := by
    have heq : ε * (‖(x : H)‖ + 1) = η / 2 := by
      dsimp [ε]
      apply div_mul_cancel₀
      positivity
    nlinarith
  obtain ⟨δ, hδ, hd⟩ := cut_approx T (A.action x) (η / 2) (by positivity)
  filter_upwards [hc ε hε δ hδ] with n hn
  obtain ⟨E, ha, hb, he, ht, hclose⟩ := hn
  let K := complement H (support H (B n))
  let u := project H (K ⊓ E) (A.action x)
  have hum : u ∈ K ⊓ E := proj_mem _ _
  have hau : u ∈ A.domain := ha hum.2
  obtain ⟨hb', hBz⟩ := kernel_action (B n) hum.1
  have hclose' := hclose u hum.2
  change ‖A.action ⟨u, hau⟩ - (B n).action ⟨u, hb'⟩‖ ≤ ε * ‖u‖ at hclose'
  rw [hBz, sub_zero] at hclose'
  have hsq : ‖u‖ ^ 2 = ⟪A.action x, u⟫ := (proj_inner (K ⊓ E) (A.action x)).symm
  have hinner : ⟪A.action x, u⟫ = ⟪(x : H), A.action ⟨u, hau⟩⟫ :=
    A.symmetric x ⟨u, hau⟩
  have hmul : ‖u‖ ^ 2 ≤ (ε * ‖(x : H)‖) * ‖u‖ := by
    calc
      _ = _ := hsq
      _ = _ := hinner
      _ ≤ _ := real_inner_le_norm _ _
      _ ≤ ‖(x : H)‖ * (ε * ‖u‖) := mul_le_mul_of_nonneg_left hclose' (norm_nonneg _)
      _ = _ := by ring
  have hun : ‖u‖ ≤ ε * ‖(x : H)‖ := by
    by_cases hu : ‖u‖ = 0
    · rw [hu]; positivity
    · apply le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
      simpa [pow_two] using hmul
  have hd' := hd K E (T.complement_mem _ (hB n)) he ht
  change ‖project H K (A.action x) - u‖ < η / 2 at hd'
  calc
    ‖project H K (A.action x)‖ ≤ ‖project H K (A.action x) - u‖ + ‖u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (project H K (A.action x) - u) u
    _ < η := by linarith [hun.trans hε']

lemma support_limit (T : ProjectionTrace H) (A : PositiveOperator H) (B : ℕ → PositiveOperator H)
    (hB : ∀ n, T.belongs (support H (B n))) (hc : ConvergesInMeasure H T A B)
    {v : H} (hv : v ∈ support H A) :
    Tendsto (fun n => project H (complement H (support H (B n))) v) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro η hη
  change v ∈ closure (A.action.range : Set H) at hv
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hv (η / 2) (by positivity)
  obtain ⟨x, rfl⟩ := hy
  rw [dist_eq_norm] at hdist
  have hlim := range_limit T A B hB hc x
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp hlim (η / 2) (by positivity)] with n hn
  let K := complement H (support H (B n))
  calc
    ‖project H K v‖ ≤ ‖project H K (v - A.action x)‖ + ‖project H K (A.action x)‖ := by
      simpa only [← map_add, sub_add_cancel] using
        norm_add_le (project H K (v - A.action x)) (project H K (A.action x))
    _ ≤ ‖v - A.action x‖ + ‖project H K (A.action x)‖ :=
      add_le_add (proj_norm K _) le_rfl
    _ < η := by
      change ‖project H K (A.action x)‖ < η / 2 at hn
      linarith

lemma strong_limit (T : ProjectionTrace H) (A : PositiveOperator H) (B : ℕ → PositiveOperator H)
    (hA : Measurable H T A) (hB : ∀ n, Measurable H T (B n))
    (hord : ∀ n, OperatorLE H (B n) A) (hc : ConvergesInMeasure H T A B) (v : H) :
    Tendsto (fun n => project H (support H (B n)) v) atTop (𝓝 (project H (support H A) v)) := by
  let w := project H (support H A) v
  let z := project H (complement H (support H A)) v
  have hw : w ∈ support H A := proj_mem _ _
  have hz : z ∈ complement H (support H A) := proj_mem _ _
  have hdecomp : w + z = v := (support H A).toSubmodule.starProjection_add_starProjection_orthogonal v
  have hkl := kernel_limit T A B hA.1 hord hc hz
  have hsl := support_limit T A B (fun n => (hB n).1) hc hw
  have hls := hkl.sub hsl
  rw [sub_zero] at hls
  have heq (n : ℕ) : project H (support H (B n)) v - w =
      project H (support H (B n)) z - project H (complement H (support H (B n))) w := by
    rw [proj_compl, ← hdecomp, map_add]
    abel
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp hls η hη] with n hn
  change dist (project H (support H (B n)) v) w < η
  rw [dist_eq_norm, heq]
  exact hn

end
end OMA.Aux_mo_331652

theorem OMA.solution : type_of% @OMA.S_mo_331652.main := by
  intro H _ _ _ T A B hA hB hord hc
  open OMA.S_mo_331652 OMA.Aux_mo_331652 Filter in
  have hs := strong_limit T A B hA hB hord hc
  refine ⟨hs, ?_, ?_⟩
  · intro v w
    exact (hs v).inner tendsto_const_nhds
  · intro v hv
    have hsum : Summable (fun j => 4 * ‖v j‖ ^ 2) := hv.mul_left 4
    have hpt (j : ℕ) : Tendsto (fun n => ‖OMA.S_mo_331652.project H
        (OMA.S_mo_331652.support H (B n)) (v j) -
        OMA.S_mo_331652.project H (OMA.S_mo_331652.support H A) (v j)‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
      have hconst : Tendsto (fun _ : ℕ => OMA.S_mo_331652.project H
          (OMA.S_mo_331652.support H A) (v j)) Filter.atTop
          (nhds (OMA.S_mo_331652.project H (OMA.S_mo_331652.support H A) (v j))) :=
        tendsto_const_nhds
      simpa using ((hs (v j)).sub hconst).norm.pow 2
    have hh := tendsto_tsum_of_dominated_convergence hsum hpt
    simpa only [tsum_zero] using hh (Filter.Eventually.of_forall fun n j => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖OMA.S_mo_331652.project H (OMA.S_mo_331652.support H (B n)) (v j) -
          OMA.S_mo_331652.project H (OMA.S_mo_331652.support H A) (v j)‖ ≤ 2 * ‖v j‖ := by
        refine (norm_sub_le _ _).trans ?_
        linarith [OMA.Aux_mo_331652.proj_norm (OMA.S_mo_331652.support H (B n)) (v j),
          OMA.Aux_mo_331652.proj_norm (OMA.S_mo_331652.support H A) (v j)]
      calc
        _ ≤ (2 * ‖v j‖) ^ 2 := by gcongr
        _ = _ := by ring)
