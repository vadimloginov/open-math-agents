import OMAStatements.S_mo_255793
import Mathlib

-- Problem: mo-255793
-- Upstream: https://mathoverflow.net/questions/255793
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set Metric OMA.S_mo_255793

namespace OMA.Aux_mo_255793

variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {s : Set E}

lemma dne (hs : Bornology.IsBounded s) :
    {r | 0 ≤ r ∧ DiameterCover s r}.Nonempty := by
  obtain ⟨r,h⟩ := Metric.isBounded_iff.mp hs
  refine ⟨max 0 r, le_max_left .., {s}, finite_singleton _, fun x hx =>
    ⟨s,rfl,hx⟩, ?_⟩
  rintro A (rfl : A = s) x hx y hy
  exact (h hx hy).trans (le_max_right ..)

lemma bne (hs : Bornology.IsBounded s) :
    {r | 0 ≤ r ∧ BallCover s r}.Nonempty := by
  obtain ⟨r,h⟩ := hs.subset_closedBall 0
  exact ⟨max 0 r, le_max_left .., {0}, finite_singleton _, fun x hx =>
    ⟨0,rfl,(mem_closedBall.mp (h hx)).trans (le_max_right ..)⟩⟩

lemma sb (hs : Bornology.IsBounded s) :
    BddAbove ({0} ∪ {r | 0 ≤ r ∧ Separated s r}) := by
  obtain ⟨r,h⟩ := Metric.isBounded_iff.mp hs
  refine ⟨max 0 r, ?_⟩
  rintro a (ha | ⟨_,f,hf,hd⟩)
  · exact (mem_singleton_iff.mp ha).le.trans (le_max_left ..)
  · exact (hd 0 1 zero_ne_one).le.trans ((h (hf _) (hf _)).trans (le_max_right ..))

lemma nn (φ : MeasureKind) (hs : Bornology.IsBounded s) : 0 ≤ measure φ s := by
  cases φ with
  | istratescu => exact le_csSup (sb hs) (Or.inl rfl)
  | kuratowski => exact Real.sInf_nonneg fun _ h => h.1
  | hausdorff => exact Real.sInf_nonneg fun _ h => h.1

lemma tb (φ : MeasureKind) (hs : Bornology.IsBounded s) (h : measure φ s ≤ 0) :
    TotallyBounded s := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  suffices BallCover s (ε/2) by
    obtain ⟨C,hC,hc⟩ := this
    refine ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨c,hc,hd⟩ := hc x hx
    exact mem_iUnion₂.mpr ⟨c,hc,mem_ball.mpr (by linarith)⟩
  have hh := h.trans_lt (half_pos he)
  cases φ with
  | hausdorff =>
    obtain ⟨r,⟨_,C,hC,hc⟩,hr⟩ := exists_lt_of_csInf_lt (bne hs) hh
    refine ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨c,hc,hd⟩ := hc x hx
    exact ⟨c,hc,hd.trans hr.le⟩
  | kuratowski =>
    obtain ⟨r,⟨_,C,hC,hc,hd⟩,hr⟩ := exists_lt_of_csInf_lt (dne hs) hh
    let f := fun A : Set E => if ha : A.Nonempty then ha.choose else 0
    refine ⟨f '' C,hC.image _,fun x hx => ?_⟩
    obtain ⟨A,ha,hx⟩ := hc x hx
    have hn : A.Nonempty := ⟨x,hx⟩
    have hf : f A ∈ A := by simpa [f,hn] using hn.choose_spec
    exact ⟨_,mem_image_of_mem f ha,(hd A ha x hx _ hf).trans hr.le⟩
  | istratescu =>
    by_contra hb
    obtain ⟨f,hf,hd⟩ := exists_seq_of_forall_finset_exists (· ∈ s)
      (fun x y => ε/2 < dist x y) (by
        intro C _
        by_contra! hn
        apply hb
        refine ⟨↑C,C.finite_toSet,fun x hx => ?_⟩
        obtain ⟨y,hy,hd⟩ := hn x hx
        exact ⟨y,hy,by rwa [dist_comm]⟩)
    apply hh.not_ge
    refine le_csSup (sb hs) (Or.inr ⟨(half_pos he).le,f,hf,?_⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hd i j h'
    · rw [dist_comm]
      exact hd j i h'

lemma scale {a k : ℝ} {C : Set ℝ} (hc : C.Nonempty) (hk : 0 ≤ k)
    (h : ∀ r ∈ C, a ≤ k * r) : a ≤ k * sInf C := by
  rcases hk.eq_or_lt with e | e
  · obtain ⟨r,hr⟩ := hc
    simpa [← e] using h r hr
  rw [mul_comm, ← div_le_iff₀ e]
  exact le_csInf hc fun r hr => (div_le_iff₀ e).mpr (by rw [mul_comm]; exact h r hr)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] (T K : E →L[ℝ] F)

lemma estimate (φ : MeasureKind) (hc : IsCompactOperator K) {k : ℝ}
    (hk : ‖T - K‖ < k) : Admissible φ T k := by
  have kp := lt_of_le_of_lt (norm_nonneg _) hk
  refine ⟨kp, fun s hs => ?_⟩
  have cp : IsCompact (closure (K '' s)) :=
    IsCompactOperator.isCompact_closure_image_of_bounded (f := K.toLinearMap) hc hs
  have bd (x y : E) (z : F) :
      dist (T x) ((T-K) y + z) ≤ k * dist x y + dist (K x) z := by
    have hl : dist ((T-K) x) ((T-K) y) ≤ ‖T-K‖ * dist x y :=
      (T-K).lipschitz.dist_le_mul x y
    have eq : T x - ((T-K) y + z) = ((T-K) x - (T-K) y) + (K x - z) := by
      simp only [sub_apply]
      abel
    rw [dist_eq_norm,eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (dist_eq_norm _ _).ge)
    rw [← dist_eq_norm]
    exact hl.trans (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  have bd' (x y : E) : dist (T x) (T y) ≤ k * dist x y + dist (K x) (K y) := by
    simpa using bd x y (K y)
  cases φ with
  | kuratowski =>
    apply scale (dne hs) kp.le
    rintro r ⟨hr,C,hC,hcvr,hd⟩
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨B,hB,hb⟩ := Metric.totallyBounded_iff.mp cp.totallyBounded _ (half_pos he)
    let g := fun (A : Set E) (b : F) => T '' {x | x ∈ A ∧ K x ∈ ball b (ε/2)}
    refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity, image2 g C B,
      hC.image2 g hB, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨A,ha,hax⟩ := hcvr x hx
      obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp (hb (subset_closure (mem_image_of_mem K hx)))
      exact ⟨_,⟨A,ha,b,hb,rfl⟩,x,⟨hax,hbx⟩,rfl⟩
    · rintro _ ⟨A,ha,b,_,rfl⟩ _ ⟨x,⟨hx,hxb⟩,rfl⟩ _ ⟨y,⟨hy,hyb⟩,rfl⟩
      refine (bd' x y).trans (add_le_add (mul_le_mul_of_nonneg_left (hd A ha x hx y hy) kp.le) ?_)
      linarith [dist_triangle_right (K x) (K y) b, mem_ball.mp hxb, mem_ball.mp hyb]
  | hausdorff =>
    apply scale (bne hs) kp.le
    rintro r ⟨hr,C,hC,hcvr⟩
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨B,hB,hb⟩ := Metric.totallyBounded_iff.mp cp.totallyBounded _ he
    let g := fun (y : E) (b : F) => (T-K) y + b
    refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity, image2 g C B,
      hC.image2 g hB, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hcvr x hx
    obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp (hb (subset_closure (mem_image_of_mem K hx)))
    exact ⟨_,⟨y,hy,b,hb,rfl⟩,(bd x y b).trans
      (add_le_add (mul_le_mul_of_nonneg_left hxy kp.le) (mem_ball.mp hbx).le)⟩
  | istratescu =>
    rw [OMA.S_mo_255793.measure]
    refine csSup_le (s := {0} ∪ {r | 0 ≤ r ∧ Separated (T '' s) r}) ⟨0,Or.inl rfl⟩ ?_
    rintro r (hr | ⟨_,f,hf,hd⟩)
    · exact (mem_singleton_iff.mp hr).le.trans (mul_nonneg kp.le (nn _ hs))
    choose u hu heq using hf
    obtain ⟨_,_,p,hp,ht⟩ := cp.tendsto_subseq
      (x := fun i => K (u i)) (fun i => subset_closure (mem_image_of_mem K (hu i)))
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq _ he
    have mm := nn .istratescu hs
    by_cases hr : r ≤ ε
    · exact hr.trans (le_add_of_nonneg_left (mul_nonneg kp.le mm))
    rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ kp]
    refine le_csSup (sb hs) (Or.inr ⟨div_nonneg (by linarith) kp.le,
      fun i => u (p (N+i)),fun i => hu _,?_⟩)
    intro i j hij
    rw [div_lt_iff₀ kp, mul_comm]
    have h1 := hd (p (N+i)) (p (N+j)) (hp.injective.ne (by omega))
    rw [← heq, ← heq] at h1
    have h2 : dist (K (u (p (N+i)))) (K (u (p (N+j)))) < ε :=
      hN (N+i) (by omega) (N+j) (by omega)
    linarith [bd' (u (p (N+i))) (u (p (N+j)))]

lemma bound (φ : MeasureKind) (hc : IsCompactOperator K) :
    coefficient φ T ≤ ‖T-K‖ := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro k hk
  exact csInf_le ⟨0,fun _ h => h.1.le⟩ (estimate T K φ hc hk)

lemma ane (φ : MeasureKind) : {k | Admissible φ T k}.Nonempty :=
  ⟨_, estimate T 0 φ isCompactOperator_zero (lt_add_one _)⟩

lemma ene : {r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T-K‖}.Nonempty :=
  ⟨_,0,isCompactOperator_zero,rfl⟩

end OMA.Aux_mo_255793

open OMA.Aux_mo_255793

theorem OMA.solution : type_of% @OMA.S_mo_255793.main := by
  intro E F _ _ _ _ _ T φ
  refine ⟨Real.sInf_nonneg (fun _ h => h.1.le), le_csInf (ene T) ?_, ?_, ⟨?_,?_⟩, ?_⟩
  · rintro _ ⟨K,hK,rfl⟩
    exact bound T K φ hK
  · refine csInf_le ⟨0,?_⟩ ⟨0,isCompactOperator_zero,by simp⟩
    rintro _ ⟨K,_,rfl⟩
    exact norm_nonneg _
  · intro h hc
    exact h.not_ge (by simpa using bound T T φ hc)
  · intro h
    by_contra! hz
    apply h
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
      (show (0 : ℝ) < 1 by norm_num)).mpr
    let s := closedBall (0 : E) 1
    have hs : Bornology.IsBounded s := isBounded_closedBall
    have hm : measure φ (T '' s) ≤ measure φ s * coefficient φ T := by
      apply scale (ane T φ) (nn φ hs)
      intro k hk
      rw [mul_comm]
      exact hk.2 s hs
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(tb φ (T.lipschitz.isBounded_image hs)
        (hm.trans (mul_nonpos_of_nonneg_of_nonpos (nn φ hs) hz))).closure,
        isClosed_closure.isComplete⟩
  · intro D _ _ S
    rw [mul_comm]
    apply scale (ene T) (norm_nonneg S)
    rintro _ ⟨K,hK,rfl⟩
    rw [mul_comm]
    exact (bound (T.comp S) (K.comp S) φ (hK.comp_clm S)).trans
      ((T-K).opNorm_comp_le S)
