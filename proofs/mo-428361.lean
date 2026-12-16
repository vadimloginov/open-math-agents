import OMAStatements.S_mo_428361
import Mathlib

-- Problem: mo-428361
-- Upstream: https://mathoverflow.net/questions/428361
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set Topology


open OMA.S_mo_428361 Filter

namespace OMA.Aux_mo_428361

variable {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    {B : X → Type*} [∀ x, CStarAlgebra (B x)] (π : ∀ x, A →⋆ₐ[ℂ] B x)

lemma basic [T1Space X] (sur : ∀ x, Function.Surjective (π x))
    (F : Set (X → A)) (hc : ∀ a : A, (fun _ => a) ∈ F)
    (hs : ∀ s : ∀ x, B x, @Continuous X _ _ (tests π F) (graphOf s) →
      ∃! a : A, ∀ x, π x a = s x) : realizes π (tests π F) := by
  let := tests π F
  refine ⟨continuous_def.mpr ?_, ?_, ?_, fun s => ⟨hs s, ?_⟩⟩
  · intro U hU
    exact ⟨fun x => hU.preimage (continuous_const (y := x)), fun _ _ => hU⟩
  · rintro U hU
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨⟨x,b⟩, hb, rfl⟩
    obtain ⟨a, rfl⟩ := sur x b
    exact ⟨_, fun y hy => ⟨⟨y, π y a⟩, hy, rfl⟩, hU.2 _ (hc a), hb⟩
  · intro x
    rw [isInducing_iff]
    apply TopologicalSpace.ext
    funext U
    apply propext
    constructor
    · intro hU
      let V : Set (Σ y, B y) := (Sigma.mk x '' Uᶜ)ᶜ
      have he : Sigma.mk x ⁻¹' V = U := by
        ext b
        simp [V]
      refine ⟨V, ⟨?_, ?_⟩, he⟩
      · intro y
        by_cases h : x = y
        · subst y
          rwa [he]
        have e : Sigma.mk y ⁻¹' V = univ := by
          ext b
          simp [V, Sigma.mk.injEq, h]
        rw [e]
        exact isOpen_univ
      · intro f _
        let g := graphOf (fun y => π y (f y))
        by_cases h : g x ∈ V
        · have e : g ⁻¹' V = univ := by
            ext y
            by_cases hy : x = y
            · subst y
              exact iff_of_true h (mem_univ _)
            simp [g, graphOf, V, Sigma.mk.injEq, hy]
          change IsOpen (g ⁻¹' V)
          rw [e]
          exact isOpen_univ
        · have e : g ⁻¹' V = {x}ᶜ := by
            ext y
            by_cases hy : x = y
            · subst y
              simp [h]
            simp [g, graphOf, V, Sigma.mk.injEq, hy, Ne.symm hy]
          change IsOpen (g ⁻¹' V)
          rw [e]
          exact isClosed_singleton.isOpen_compl
    · rintro ⟨V,hV,rfl⟩
      exact hV.1 x
  · rintro ⟨a, ha, _⟩
    rw [← funext ha]
    exact continuous_def.mpr fun _ h => h.2 _ (hc a)

lemma haus [∀ x, Nontrivial (B x)]
    (sep : ∀ x y : X, x ≠ y → ∃ a : A, π x a = 0 ∧ π y a = 1)
    (ho : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r}) : T2Space X := by
  apply (t2Space_iff X).mpr
  intro x y h
  obtain ⟨a,hx,hy⟩ := sep x y h
  refine ⟨_, _, ho a (1/2), ho (1-a) (1/2), ?_, ?_, ?_⟩
  · simp [hx]
  · simp [hy]
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    change ‖π z a‖ < 1/2 at hz
    change ‖π z (1-a)‖ < 1/2 at hz'
    rw [map_sub, map_one] at hz'
    have hle := norm_add_le (1 - π z a) (π z a)
    rw [sub_add_cancel, norm_one] at hle
    linarith

lemma approx [CompactSpace X] [T2Space X]
    (sur : ∀ x, Function.Surjective (π x))
    (wt : ∀ (c : C(X, ℝ)) (a : A), ∃ b : A, ∀ x, π x b = c x • π x a)
    (s : ∀ x, B x) (ho : ∀ (a : A) (r : ℝ), IsOpen {x | ‖s x - π x a‖ < r})
    (r : ℝ) (hr : 0 < r) : ∃ b : A, ∀ x, ‖s x - π x b‖ ≤ r := by
  classical
  let U := fun a : A => {x | ‖s x - π x a‖ < r}
  have cov : univ ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨a,ha⟩ := sur x (s x)
    exact mem_iUnion.mpr ⟨a, by simp [U, ha, hr]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun a => ho a r) cov
  have hc : univ ⊆ ⋃ i : t, U i.val := by
    intro x hx
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx'⟩
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => U i.val) (fun i => ho i.val r) hc
  choose b hb using fun i : t => wt (f i) i.val
  refine ⟨∑ i, b i, fun x => ?_⟩
  have hsum : ∑ i, f i x = 1 :=
    f.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  rw [map_sum]
  simp only [hb]
  calc
    _ = ‖∑ i, f i x • (s x - π x i.val)‖ := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    _ ≤ ∑ i, ‖f i x • (s x - π x i.val)‖ := norm_sum_le _ _
    _ ≤ ∑ i, f i x * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (f.nonneg i x)]
      by_cases h : f i x = 0
      · simp [h]
      have hlt : ‖s x - π x i.val‖ < r := hf i (subset_tsupport (f i) h)
      exact mul_le_mul_of_nonneg_left hlt.le (f.nonneg i x)
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

omit [TopologicalSpace X] in
lemma limit
    (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (s : ∀ x, B x)
    (ha : ∀ r : ℝ, 0 < r → ∃ b : A, ∀ x, ‖s x - π x b‖ ≤ r) :
    ∃! a : A, ∀ x, π x a = s x := by
  obtain ⟨u,hu,hp,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose b hb using fun n => ha (u n) (hp n)
  have hc : CauchySeq b := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
    refine ⟨N, fun n hn' => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (show u n + u N < ε by linarith [hu.antitone hn'])
    apply (hn _ _ (add_nonneg (hp n).le (hp N).le)).mpr
    intro x
    rw [map_sub]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (s x) _)
    rw [norm_sub_rev (π x (b n))]
    exact add_le_add (hb n x) (hb N x)
  obtain ⟨a,ha'⟩ := cauchySeq_tendsto_of_complete hc
  have heq : ∀ x, π x a = s x := by
    intro x
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n,h₁,h₂⟩ := ((ht.eventually (gt_mem_nhds (half_pos he))).and
      (ha'.eventually (Metric.ball_mem_nhds a (half_pos he)))).exists
    rw [dist_eq_norm, norm_sub_rev] at h₂
    have h₃ := (hn (a - b n) _ (half_pos he).le).mp h₂.le x
    rw [map_sub] at h₃
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (π x (b n)) _)
    rw [norm_sub_rev (π x (b n))]
    linarith [hb n x]
  refine ⟨a, heq, fun c hc' => sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
  apply (hn _ 0 le_rfl).mpr
  intro x
  simp [hc', heq]

lemma vary
    (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (ho : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r})
    (f : X → A) (hf : Continuous f) (r : ℝ) :
    IsOpen {x | ‖π x (f x)‖ < r} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ‖π x (f x)‖ < r at hx
  obtain ⟨t,ht,ht'⟩ := exists_between hx
  refine ⟨_, ?_, (ho (f x) t).inter (Metric.isOpen_ball.preimage hf),
    ht, Metric.mem_ball_self (sub_pos.mpr ht')⟩
  rintro y ⟨hy,hy'⟩
  change ‖π y (f x)‖ < t at hy
  change dist (f y) (f x) < r - t at hy'
  rw [dist_eq_norm] at hy'
  have h := (hn _ _ (sub_pos.mpr ht').le).mp hy'.le y
  rw [map_sub] at h
  change ‖π y (f y)‖ < r
  linarith [norm_le_norm_sub_add (π y (f y)) (π y (f x))]

omit [TopologicalSpace X] in
lemma cont
    (hn : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (x : X) : Continuous (π x) := by
  apply Metric.continuous_iff.mpr
  intro a ε he
  refine ⟨ε, he, fun b hb => ?_⟩
  rw [dist_eq_norm] at hb
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt ((hn _ _ (norm_nonneg _)).mp le_rfl x) hb

end OMA.Aux_mo_428361

open OMA.Aux_mo_428361

theorem OMA.solution : type_of% @OMA.S_mo_428361.main := by
  intro X A _ _ _ _ B _ π sur hn
  constructor
  · refine ⟨?_, fun h => ⟨_,h⟩⟩
    rintro ⟨τ,hτ⟩
    apply basic π sur (Set.range fun a : A => fun _ : X => a) (fun a => ⟨a,rfl⟩)
    intro s hs
    apply (hτ.2.2.2 s).mp
    apply continuous_def.mpr
    intro U hU
    apply continuous_def.mp hs
    refine ⟨fun x => continuous_def.mp (hτ.2.2.1 x).continuous U hU, ?_⟩
    rintro _ ⟨a,rfl⟩
    apply continuous_def.mp _ U hU
    apply (hτ.2.2.2 _).mpr
    refine ⟨a, fun _ => rfl, fun b hb => sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
    apply (hn _ 0 le_rfl).mpr
    intro x
    rw [map_sub, hb x, sub_self, norm_zero]
  · intro nontriv sep
    constructor
    · rintro ⟨τ,hτ,hf,ho⟩
      constructor
      · intro a r
        exact continuous_def.mp (hf (ContinuousMap.const X a)) _ (ho r)
      · intro c a
        let f : C(X,A) := ⟨fun x => c x • a, c.continuous.smul continuous_const⟩
        obtain ⟨b,hb,_⟩ := (hτ.2.2.2 _).mp (hf f)
        exact ⟨b, fun x => (hb x).trans (map_real_smul (π x) (cont π hn x) (c x) a)⟩
    · rintro ⟨ho,wt⟩
      have := haus π sep ho
      let F : Set (X → A) := {f | Continuous f}
      refine ⟨tests π F, basic π sur F (fun _ => continuous_const) ?_, ?_, ?_⟩
      · intro s hs
        apply limit π hn s
        apply approx π sur wt s
        intro a r
        apply continuous_def.mp hs {z : Σ x, B x | ‖z.2 - π z.1 a‖ < r}
        refine ⟨fun x => isOpen_lt (continuous_id.sub (continuous_const (y := π x a))).norm (continuous_const (y := r)), ?_⟩
        intro f hf
        have h := vary π hn ho (fun x => f x - a)
          ((show Continuous f from hf).sub continuous_const) r
        simp only [map_sub] at h
        exact h
      · intro f
        exact continuous_def.mpr fun _ h => h.2 f f.continuous
      · intro r
        exact ⟨fun x => isOpen_lt continuous_norm continuous_const,
          fun f hf => vary π hn ho f hf r⟩
