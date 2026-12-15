import OMAStatements.S_mo_471978
import Mathlib

-- Problem: mo-471978
-- Upstream: https://mathoverflow.net/questions/471978
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Matrix OMA.S_mo_471978
namespace OMA.Aux_mo_471978
noncomputable section

lemma minor (J K : Idx 3 3) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A.submatrix J K).det = ((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix J K).det * A.det := by
  by_cases hj : Function.Injective J
  · by_cases hk : Function.Injective K
    · let e := Equiv.ofBijective J hj.bijective_of_finite
      let d := Equiv.ofBijective K hk.bijective_of_finite
      have aux (B : Matrix (Fin 3) (Fin 3) ℝ) :
          (B.submatrix J K).det = _ :=
        (det_permute e (B.submatrix id d)).trans (congrArg _ (det_permute' d B))
      rw [aux A, aux 1, det_one]
      ring
    · unfold Function.Injective at hk
      push Not at hk
      obtain ⟨i,j,h,ne⟩ := hk
      have aux (B : Matrix (Fin 3) (Fin 3) ℝ) : (B.submatrix J K).det = 0 :=
        det_zero_of_column_eq ne (by simp [submatrix_apply, h])
      rw [aux A, aux 1, zero_mul]
  · unfold Function.Injective at hj
    push Not at hj
    obtain ⟨i,j,h,ne⟩ := hj
    have aux (B : Matrix (Fin 3) (Fin 3) ℝ) : (B.submatrix J K).det = 0 :=
      det_zero_of_row_eq ne (by ext; simp [submatrix_apply, h])
    rw [aux A, aux 1, zero_mul]

lemma vanishes (g : MetricField 3) (I : Idx 3 3) (φ : E 3 → ℝ) (J : Idx 3 4) :
    flux g I φ J = 0 := by
  have hn := Fintype.not_injective_of_card_lt J (by simp)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,h,ne⟩ := hn
  funext x
  have aux (l : Fin 3) : ((g x)⁻¹.submatrix J (vecCons l I)).det = 0 :=
    det_zero_of_row_eq ne (by ext; simp [submatrix_apply, h])
  simp [flux, aux]

lemma derivInt {U : Set (E 3)} {φ : E 3 → ℝ} (h : Test U φ) (j : Fin 3) :
    Integrable (partialAt j φ) volume ∧ (∫ x in U, partialAt j φ x) = 0 := by
  let v : E 3 := Pi.single j 1
  have hc : Continuous (partialAt j φ) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialAt j φ) :=
    (h.2.1.fderiv ℝ).comp_left (g := fun L : E 3 →L[ℝ] ℝ => L v) rfl
  have hi := hc.integrable_of_hasCompactSupport hs (μ := volume)
  refine ⟨hi, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : E 3 => (1 : ℝ)) (g := φ) (v := v)
      (by simp) (by simp only [one_mul]; exact hi)
      (by simpa using h.1.continuous.integrable_of_hasCompactSupport h.2.1 (μ := volume))
      (fun _ _ => differentiableAt_const _) (fun x _ => h.1.differentiable (by simp) x)
    simpa [partialAt, v] using hh
  · intro x hx
    have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@h.2.2 x) hx)
    simp [partialAt, hz.fderiv_eq]

def topForm (f : E 3 → ℝ) : Form 3 3 := fun x => f x • Matrix.detRowAlternating

lemma equations {U : Set (E 3)} (hu : MeasurableSet U) (g : MetricField 3) (f : E 3 → ℝ)
    (hf : ∀ x ∈ U, 0 < f x) (hg : ∀ x ∈ U, (g x).det = f x ^ 2) :
    Equations (k := 2) U g (topForm f) := by
  intro φ h
  constructor
  · intro I
    apply Finset.sum_eq_zero
    intro J _
    let c := Matrix.det (fun r : Fin 3 => (Pi.single (J r) 1 : E 3))
    let d := fun j : Fin 3 => c * ((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix J (vecCons j I)).det
    calc
      _ = ∫ x in U, ∑ j : Fin 3, d j * partialAt j φ x := by
        apply setIntegral_congr_fun (by assumption)
        intro x hx
        change f x * c * flux g I φ J x = _
        rw [flux, hg x hx, Real.sqrt_sq (hf x hx).le, ← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [minor, det_nonsing_inv, hg x hx, Ring.inverse_eq_inv]
        dsimp [d]
        have := hf x hx
        field_simp
      _ = 0 := by
        rw [integral_finsetSum]
        · simp_rw [integral_const_mul, fun j => (derivInt h j).2, mul_zero, Finset.sum_const_zero]
        · exact fun j _ => ((derivInt h j).1.restrict).const_mul _
  · intro I
    refine ⟨fun _ _ _ => 0, ?_, by simp⟩
    intro i J
    refine ⟨MemLp.zero, ?_⟩
    intro ψ _
    simp [vanishes]

open scoped ContDiff
abbrev X := E 3
def H : Set X := {x | 0 < x 0}
lemma mH : MeasurableSet H := (isOpen_lt continuous_const (continuous_apply _)).measurableSet
def ins (i : Fin 3) (y : E 2) (t : ℝ) : X := Fin.insertNth (α := fun _ => ℝ) i t y
lemma ins_eq (i : Fin 3) (y : E 2) (t : ℝ) :
    ins i y t = ins i y 0 + t • (Pi.single i 1 : X) := by
  ext j
  by_cases h : j = i
  · subst j; simp [ins]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp [ins]

lemma boundary {U : Set X} {φ : X → ℝ} (h : Test U φ) (i : Fin 3) :
    (∫ x in H, partialAt i φ x) =
      if i = 0 then ∫ y : E 2, -φ (ins 0 y 0) else 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove _ i).symm
  rw [← integral_indicator mH, ← he.integral_comp', show (volume : Measure (ℝ × E 2)) = volume.prod volume from rfl, integral_prod_symm (μ := volume) (ν := volume)]
  · rw [← show (∫ _ : E 2, (0 : ℝ)) = 0 by simp]
    split_ifs with hi
    all_goals
      apply integral_congr_ae
      filter_upwards with y
      have cd : ContDiff ℝ 1 (ins i y) := by
        rw [show ins i y = fun t => ins i y 0 + t • (Pi.single i 1 : X) from funext (ins_eq i y)]
        fun_prop
      have li : Function.LeftInverse (fun x : X => x i) (ins i y) := by intro t; simp [ins]
      have cs := h.2.1.comp_isClosedEmbedding (li.isClosedEmbedding (continuous_apply i) cd.continuous)
      have cf : ContDiff ℝ 1 (φ ∘ ins i y) := (h.1.of_le (by simp)).comp cd
      have de (t : ℝ) : deriv (φ ∘ ins i y) t = partialAt i φ (ins i y t) := by
        have di : HasDerivAt (ins i y) (Pi.single i 1 : X) t := by
          rw [show ins i y = fun t => ins i y 0 + t • (Pi.single i 1 : X) from funext (ins_eq i y)]
          simpa using (((hasDerivAt_id' t).smul_const (Pi.single i 1 : X)).const_add (ins i y 0))
        exact (((h.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t di).deriv
      change (∫ t : ℝ, H.indicator (partialAt i φ) (ins i y t)) = _
    · subst i
      simp only [integral_zero]
      rw [← show (∫ t in Set.Ioi (0 : ℝ), deriv (φ ∘ ins 0 y) t) = -φ (ins 0 y 0) from
        HasCompactSupport.integral_Ioi_deriv_eq cf cs 0, ← integral_indicator measurableSet_Ioi]
      simp [Set.indicator, H, de, ins]
    · have eq : (∫ t, deriv (φ ∘ ins i y) t) = 0 := by
        rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
          (cf.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport cs.deriv),
          Set.compl_Ioi, HasCompactSupport.integral_Ioi_deriv_eq cf cs,
          HasCompactSupport.integral_Iic_deriv_eq cf cs, neg_add_cancel]
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
      have mem (t : ℝ) : ins i y t ∈ H ↔ 0 < y j := by
        change 0 < ins i y t 0 ↔ _
        rw [← hj]; simp [ins]
      simp_rw [Set.indicator, mem, ← de]
      split_ifs <;> simp [eq]
  ·
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr ((derivInt h i).1.indicator mH)

variable {U : Set X} {φ : X → ℝ}
lemma dt (h : Test U φ) (i : Fin 3) : Test U (partialAt i φ) := by
  let v : X := Pi.single i 1
  refine ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    (h.2.1.fderiv ℝ).comp_left (g := fun L : X →L[ℝ] ℝ => L v) rfl, ?_⟩
  apply Set.Subset.trans _ ((tsupport_fderiv_subset ℝ).trans h.2.2)
  apply closure_mono
  intro x hx hz
  exact hx (by simp [partialAt, show fderiv ℝ φ x = 0 from hz])

lemma lc {p : ℝ} {f : X → ℝ} (hf : Continuous f) : Lloc U p f := by
  intro K _ hk
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' hk.measurableSet).mpr
    (Filter.Eventually.of_forall hC))

lemma extendInt (h : Test U φ) (f : X → ℝ) :
    (∫ x in U, f x * φ x) = ∫ x, f x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (mt (@h.2.2 x) hx), mul_zero]

lemma wh {p : X → ℝ} (hp : ContDiff ℝ ∞ p) (hz : ∀ x : X, x 0 = 0 → p x = 0)
    (i : Fin 3) : Weak U i (H.indicator p) (H.indicator (partialAt i p)) := by
  intro ψ h
  rw [extendInt h, extendInt (dt h i)]
  simp_rw [← Set.indicator_mul_left, integral_indicator mH]
  have ht : Test U (fun x => p x * ψ x) :=
    ⟨hp.mul h.1, HasCompactSupport.mul_left (f := p) h.2.1, tsupport_mul_subset_right.trans h.2.2⟩
  have b := boundary ht i
  have dp : Continuous (partialAt i p) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have eq : partialAt i (fun x => p x * ψ x) =
      fun x => partialAt i p x * ψ x + p x * partialAt i ψ x := by
    funext x
    simp [partialAt, fderiv_fun_mul (hp.differentiable (by simp) x) (h.1.differentiable (by simp) x)]
    ring
  rw [eq, integral_add] at b
  · apply eq_neg_of_add_eq_zero_left
    rw [b]
    simp [fun y => hz (ins 0 y 0) (by simp [ins])]
  · exact ((dp.mul h.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := partialAt i p) h.2.1)).restrict
  · exact ((hp.continuous.mul (dt h i).1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := p) (dt h i).2.1)).restrict

def P (x : X) := x 0 ^ 2
def F (x : X) := 1 + H.indicator P x
lemma cp : ContDiff ℝ ∞ P := by unfold P; fun_prop
lemma pd (i : Fin 3) : partialAt i P = fun x => 2 * x 0 * (Pi.single i (1 : ℝ) : X) 0 := by
  ext x
  unfold partialAt P
  rw [fderiv_fun_pow 2 (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt, (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
  simp
lemma wf (i : Fin 3) : Weak U i F (H.indicator (partialAt i P)) := by
  intro ψ h
  rw [wh cp (by intro x hx; simp [P,hx]) i ψ h]
  simp only [F, add_mul, one_mul]
  rw [integral_add (derivInt h i).1.restrict, (derivInt h i).2, zero_add]
  simp_rw [← Set.indicator_mul_left]
  exact (((cp.continuous.mul (dt h i).1.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := P) (dt h i).2.1)).indicator mH).restrict
lemma cp' (i : Fin 3) : ContDiff ℝ ∞ (partialAt i P) := by rw [pd]; fun_prop
lemma pd' : partialAt 0 (partialAt 0 P) = fun _ => 2 := by
  rw [pd]
  ext x
  simp only [partialAt, Pi.single_eq_same, mul_one]
  rw [((hasFDerivAt_apply (𝕜 := ℝ) 0 x).const_mul (2 : ℝ)).fderiv]
  simp
lemma w2 (r : ℝ) : Wloc U r 2 F := by
  constructor
  · intro K hK hk
    exact (lc (p := r) (continuous_const (y := (1 : ℝ))) K hK hk).add
      ((lc (p := r) cp.continuous K hK hk).indicator mH)
  intro i
  refine ⟨_, wf i, ?_, ?_⟩
  · intro K hK hk
    exact (lc (p := r) (cp' i).continuous K hK hk).indicator mH
  intro j
  refine ⟨_, wh (cp' i) (by intro x hx; simp [pd,hx]) j, ?_⟩
  intro K hK hk
  have hc : Continuous (partialAt j (partialAt i P)) :=
    ((cp' i).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (lc (p := r) hc K hK hk).indicator mH

lemma traceEq (h3 : Wloc U 1 3 F) :
    ∃ b : X → ℝ, Lloc U 1 b ∧ ∀ ψ, Test U ψ →
    (∫ x, b x * ψ x) = 2 * ∫ y : E 2, ψ (ins 0 y 0) := by
  obtain ⟨a,ha,ha'⟩ := h3.2 0
  obtain ⟨c,hc,hc'⟩ := ha'.2 0
  obtain ⟨b,hb,hb'⟩ := hc'.2 0
  refine ⟨b,hb',?_⟩
  intro ψ h
  have hw := wh (U := U) (cp' 0) (by intro x hx; simp [pd,hx]) 0 _ (dt h 0)
  rw [pd'] at hw
  rw [← extendInt h, hb ψ h, hc _ (dt h 0), ha _ (dt (dt h 0) 0),
    ← wf 0 _ (dt (dt h 0) 0), ← hw, extendInt (dt h 0)]
  simp_rw [← Set.indicator_mul_left, integral_indicator mH, integral_const_mul, boundary h, integral_neg]
  simp

def B := Metric.ball (0 : X) 1

lemma impossible (h3 : Wloc B 1 3 F) : False := by
  obtain ⟨b,hb,he⟩ := traceEq h3
  let V := B ∩ {x : X | x 0 ≠ 0}
  have vo : IsOpen V := Metric.isOpen_ball.inter (isOpen_ne_fun (continuous_apply _) continuous_const)
  have hl : LocallyIntegrableOn b V volume := by
    rw [locallyIntegrableOn_iff vo.isLocallyClosed]
    intro K hK hk
    have hm := hb K (hK.trans Set.inter_subset_left) hk
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hm
    exact hm
  have ha := vo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl (by
    intro g hg hgc hgs
    have hh := he g ⟨hg,hgc,hgs.trans Set.inter_subset_left⟩
    have hz (y : E 2) : g (ins 0 y 0) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact (hgs hx).2 (by simp [ins])
    simp [hz] at hh
    simpa [mul_comm] using hh)
  have hn : ∀ᵐ x : X ∂volume, x 0 ≠ 0 := by
    exact ae_iff.mpr (by simp only [ne_eq, not_not]; exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0)
  let f : ContDiffBump (0 : X) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have ht : Test B f := by
    refine ⟨f.contDiff, f.hasCompactSupport, ?_⟩
    rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [f])
  have hz : (∫ x, b x * f x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha,hn] with x hx hne
    by_cases h : x ∈ B
    · simp [hx ⟨h,hne⟩]
    simp [image_eq_zero_of_notMem_tsupport (mt (@ht.2.2 x) h)]
  have ci : Continuous (fun y : E 2 => ins 0 y 0) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [ins] <;> fun_prop
  have li : Function.LeftInverse (fun x : X => fun j : Fin 2 => x ((0 : Fin 3).succAbove j))
      (fun y : E 2 => ins 0 y 0) := by intro y; ext j; simp [ins]
  have cs := ht.2.1.comp_isClosedEmbedding (li.isClosedEmbedding (by fun_prop) ci)
  have pos : 0 < ∫ y : E 2, f (ins 0 y 0) := by
    apply (ht.1.continuous.comp ci).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0) cs (fun _ => f.nonneg)
    have z : ins 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
    simp [z, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
  linarith [he f ht]

def G : MetricField 3 := fun x => diagonal ![F x,F x,1]
lemma bound (x : X) (hx : x ∈ B) : 1 ≤ F x ∧ F x ≤ 2 := by
  have hn : ‖x‖ < 1 := by simpa [B] using hx
  have he := (norm_le_pi_norm x (0 : Fin 3)).trans hn.le
  rw [Real.norm_eq_abs, abs_le] at he
  unfold F
  rw [Set.indicator]
  split
  · unfold P; constructor <;> nlinarith [sq_nonneg (x 0)]
  · norm_num
lemma wc (c : ℝ) (r : ℝ) (n : ℕ) : Wloc U r n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact lc continuous_const
  | succ n ih =>
    refine ⟨lc continuous_const, fun i => ⟨_, ?_, ih 0⟩⟩
    intro ψ h
    simp [integral_const_mul, (derivInt h i).2]

lemma wg (i j : Fin 3) (r : ℝ) : Wloc U r 2 (fun x => G x i j) := by
  fin_cases i <;> fin_cases j <;> simp [G] <;> first | exact w2 r | exact wc _ _ _

lemma ell (x : X) (hx : x ∈ B) : (G x).IsSymm ∧ ∀ v : X,
    (2 : ℝ)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((G x) *ᵥ v) ∧ v ⬝ᵥ ((G x) *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
  refine ⟨by simp [G, IsSymm], ?_⟩
  intro v
  obtain ⟨l,u⟩ := bound x hx
  simp [G, dotProduct, Fin.sum_univ_three, mulVec_diagonal]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (v 0)),
    mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (v 1)),
    mul_nonneg (sub_nonneg.mpr u) (sq_nonneg (v 0)),
    mul_nonneg (sub_nonneg.mpr u) (sq_nonneg (v 1)),sq_nonneg (v 2)]

lemma cf (J : Idx 3 3) : coeff (topForm F) J =
    fun x => F x * Matrix.det (fun r : Fin 3 => (Pi.single (J r) 1 : X)) := rfl
lemma fid : coeff (topForm F) id = F := by
  rw [cf]
  have e : (fun r : Fin 3 => (Pi.single (id r) 1 : X)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [e, det_one]; simp

end
end OMA.Aux_mo_471978

open OMA.Aux_mo_471978

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471978.main) := by
  intro h
  have ho : IsOpen B := Metric.isOpen_ball
  have eq : Equations (k := 2) B G (topForm F) := by
    apply equations ho.measurableSet
    · exact fun x hx => lt_of_lt_of_le zero_lt_one (bound x hx).1
    · intro x _
      simp [G, det_diagonal, Fin.prod_univ_three, sq]
  have hl : ∀ J, Lloc B 2 (coeff (topForm F) J) := by
    intro J K hk hc
    rw [cf]
    exact ((w2 (U := B) 2).1 K hk hc).mul_const _
  have hh := (h 3 2 (by decide) (by decide) B ho G (topForm F)
    (fun i j => wg i j _) ⟨2, by norm_num, (ae_restrict_mem ho.measurableSet).mono ell⟩
    hl eq id).2 1 le_rfl (by norm_num)
  rw [fid] at hh
  exact impossible hh
