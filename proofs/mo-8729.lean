import OMAStatements.S_mo_8729
import Mathlib

-- Problem: mo-8729
-- Upstream: https://mathoverflow.net/questions/8729
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA
open MeasureTheory

abbrev V3 := Fin 3 → ℝ
def det3 (a b c : V3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)
def ip (a b : V3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
noncomputable def rh (a : V3) : ℝ := (√(ip a a))⁻¹
noncomputable def D {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)
noncomputable def pd {n : ℕ} (G : (Fin n → ℝ) → V3) (i : Fin n) (x : Fin n → ℝ) : V3 :=
  fderiv ℝ G x (Pi.single i 1)
noncomputable def w {n : ℕ} (G : (Fin n → ℝ) → V3) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  det3 (G x) (pd G i x) (pd G j x) * rh (G x) ^ 3

lemma ip_nonneg (a : V3) : 0 ≤ ip a a := by unfold ip; nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
lemma ip_pos {a : V3} (h : ip a a ≠ 0) : 0 < ip a a := lt_of_le_of_ne (ip_nonneg a) h.symm

lemma curve {g a b : ℝ → V3} {g' a' b' : V3} {t : ℝ} (hg : HasDerivAt g g' t)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (h0 : ip (g t) (g t) ≠ 0) :
    HasDerivAt (fun s => det3 (g s) (a s) (b s) * rh (g s) ^ 3)
      ((det3 g' (a t) (b t) + det3 (g t) a' (b t) + det3 (g t) (a t) b') * rh (g t) ^ 3
        - 3 * det3 (g t) (a t) (b t) * rh (g t) ^ 5 * ip (g t) g') t := by
  have G := hasDerivAt_pi.1 hg
  have A := hasDerivAt_pi.1 ha
  have B := hasDerivAt_pi.1 hb
  have hs : √(ip (g t) (g t)) ≠ 0 := (Real.sqrt_pos.2 (ip_pos h0)).ne'
  have hi : HasDerivAt (fun s => ip (g s) (g s)) (2 * ip (g t) g') t := by
    have := (((G 0).mul (G 0)).add ((G 1).mul (G 1))).add ((G 2).mul (G 2))
    refine this.congr_deriv ?_
    simp only [ip]; ring
  have hr : HasDerivAt (fun s => rh (g s)) (- (rh (g t))^3 * ip (g t) g') t := by
    refine ((hi.sqrt h0).inv hs).congr_deriv ?_
    simp only [rh]; field_simp
  have hd : HasDerivAt (fun s => det3 (g s) (a s) (b s))
      (det3 g' (a t) (b t) + det3 (g t) a' (b t) + det3 (g t) (a t) b') t := by
    have := (((G 0).mul (((A 1).mul (B 2)).sub ((A 2).mul (B 1)))).sub
      ((G 1).mul (((A 0).mul (B 2)).sub ((A 2).mul (B 0))))).add
      ((G 2).mul (((A 0).mul (B 1)).sub ((A 1).mul (B 0))))
    refine this.congr_deriv ?_
    simp only [det3, Pi.sub_apply, Pi.mul_apply]; ring
  refine (hd.mul (hr.pow 3)).congr_deriv ?_
  simp only [Pi.pow_apply]; push_cast; ring

lemma line {n : ℕ} (x v : Fin n → ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x

lemma pd_contDiff {n : ℕ} {G : (Fin n → ℝ) → V3} (hG : ContDiff ℝ 2 G) (i : Fin n) :
    ContDiff ℝ 1 (pd G i) :=
  (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma w_contDiff {n : ℕ} {G : (Fin n → ℝ) → V3} (hG : ContDiff ℝ 2 G)
    (h0 : ∀ x, ip (G x) (G x) ≠ 0) (i j : Fin n) : ContDiff ℝ 1 (w G i j) := by
  have g := contDiff_pi.1 (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have a := contDiff_pi.1 (pd_contDiff hG i)
  have b := contDiff_pi.1 (pd_contDiff hG j)
  have hi : ContDiff ℝ 1 (fun x => ip (G x) (G x)) :=
    (((g 0).mul (g 0)).add ((g 1).mul (g 1))).add ((g 2).mul (g 2))
  have hr : ContDiff ℝ 1 (fun x => rh (G x)) :=
    (hi.sqrt h0).inv (fun x => (Real.sqrt_pos.2 (ip_pos (h0 x))).ne')
  exact ((((g 0).mul (((a 1).mul (b 2)).sub ((a 2).mul (b 1)))).sub
      ((g 1).mul (((a 0).mul (b 2)).sub ((a 2).mul (b 0))))).add
      ((g 2).mul (((a 0).mul (b 1)).sub ((a 1).mul (b 0))))).mul (hr.pow 3)

lemma pd_symm {n : ℕ} {G : (Fin n → ℝ) → V3} (hG : ContDiff ℝ 2 G) (i j : Fin n) (x) :
    pd (pd G i) j x = pd (pd G j) i x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have key : ∀ i j : Fin n, pd (pd G i) j x
      = fderiv ℝ (fderiv ℝ G) x (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1:ℝ) : Fin n → ℝ) x)
    unfold pd
    rw [this.fderiv]; simp
  rw [key, key]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma D_w {n : ℕ} {G : (Fin n → ℝ) → V3} (hG : ContDiff ℝ 2 G)
    (h0 : ∀ x, ip (G x) (G x) ≠ 0) (i j m : Fin n) (x) :
    D (w G i j) m x = (det3 (pd G m x) (pd G i x) (pd G j x) + det3 (G x) (pd (pd G i) m x) (pd G j x)
      + det3 (G x) (pd G i x) (pd (pd G j) m x)) * rh (G x) ^ 3
        - 3 * det3 (G x) (pd G i x) (pd G j x) * rh (G x) ^ 5 * ip (G x) (pd G m x) := by
  have L := line x (Pi.single m (1:ℝ))
  have e : x + (0:ℝ) • Pi.single m (1:ℝ) = x := by simp
  have c1 : ∀ {f : (Fin n → ℝ) → V3}, ContDiff ℝ 1 f →
      HasDerivAt (fun t : ℝ => f (x + t • Pi.single m (1:ℝ))) (pd f m x) 0 := by
    intro f hf
    have : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • Pi.single m (1:ℝ)) := by
      rw [e]; exact (hf.differentiable (by norm_num) x).hasFDerivAt
    exact this.comp_hasDerivAt 0 L
  have h1 := curve (c1 (hG.of_le (by norm_num))) (c1 (pd_contDiff hG i)) (c1 (pd_contDiff hG j))
    (h0 _)
  have : HasFDerivAt (w G i j) (fderiv ℝ (w G i j) x) (x + (0:ℝ) • Pi.single m (1:ℝ)) := by
    rw [e]; exact ((w_contDiff hG h0 i j).differentiable (by norm_num) x).hasFDerivAt
  have h2 := this.comp_hasDerivAt 0 L
  have := h2.unique h1
  rw [e] at this
  exact this

lemma closed {n : ℕ} {G : (Fin n → ℝ) → V3} (hG : ContDiff ℝ 2 G)
    (h0 : ∀ x, ip (G x) (G x) ≠ 0) (i j m : Fin n) (x) :
    D (w G i j) m x + D (w G j m) i x + D (w G m i) j x = 0 := by
  rw [D_w hG h0, D_w hG h0, D_w hG h0, pd_symm hG i m, pd_symm hG j m, pd_symm hG j i]
  have hu : ip (G x) (G x) * rh (G x) ^ 2 = 1 := by
    unfold rh; rw [inv_pow, Real.sq_sqrt (ip_nonneg _)]; exact mul_inv_cancel₀ (h0 x)
  generalize pd (pd G m) i x = p at *
  generalize pd (pd G m) j x = q at *
  generalize pd (pd G i) j x = r at *
  generalize pd G i x = a at *
  generalize pd G j x = b at *
  generalize pd G m x = c at *
  generalize rh (G x) = u at *
  generalize G x = g at *
  simp only [det3, ip] at *
  linear_combination (-3 * (c 0 * (a 1 * b 2 - a 2 * b 1) - c 1 * (a 0 * b 2 - a 2 * b 0)
    + c 2 * (a 0 * b 1 - a 1 * b 0)) * u ^ 3) * hu

lemma plucker {n : ℕ} (G : (Fin n → ℝ) → V3) (i j k l : Fin n) (x) :
    w G i j x * w G k l x - w G i k x * w G j l x + w G i l x * w G j k x = 0 := by
  simp only [w, det3]; ring
lemma w_anti {n : ℕ} (G : (Fin n → ℝ) → V3) (i j : Fin n) (x) : w G j i x = - w G i j x := by
  simp only [w, det3]; ring

/-- stokes -/
abbrev Q (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1
lemma stokes {n : ℕ} (f : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hdiv : ∀ x, ∑ i, D (f i) i x = 0)
    (hper : ∀ i : Fin n, ∀ x : Fin n → ℝ, f i.castSucc (i.castSucc.insertNth 1 x)
      = f i.castSucc (i.castSucc.insertNth 0 x)) :
    ∫ x in Q n, f (Fin.last n) (Fin.snoc x 1) = ∫ x in Q n, f (Fin.last n) (Fin.snoc x 0) := by
  have hle : (0 : Fin (n+1) → ℝ) ≤ 1 := fun _ => zero_le_one
  have := integral_divergence_of_hasFDerivAt_off_countable' (E := ℝ) (0 : Fin (n+1) → ℝ) 1 hle f
    (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by norm_num) x).hasFDerivAt)
    (by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply Continuous.continuousOn
      exact continuous_finsetSum _ fun i _ =>
        ((hf i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have h0 : (∫ x in Set.Icc (0 : Fin (n+1) → ℝ) 1, ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) = 0 := by
    simp only [D] at hdiv; simp [hdiv]
  rw [h0, Fin.sum_univ_castSucc] at this
  simp only [Pi.one_apply, Pi.zero_apply, hper, sub_self, Finset.sum_const_zero, zero_add,
    Fin.insertNth_last'] at this
  exact (sub_eq_zero.1 this.symm)
end OMA
namespace OMA
open MeasureTheory

abbrev E4 := Fin 4 → ℝ
abbrev E5 := Fin 5 → ℝ
def Per {n : ℕ} {α : Type*} (f : (Fin n → ℝ) → α) (i : Fin n) : Prop :=
  ∀ x, f (x + Pi.single i 1) = f x

lemma pd_per {n : ℕ} {G : (Fin n → ℝ) → V3} {i : Fin n} (h : Per G i) (j : Fin n) :
    Per (pd G j) i := by
  intro x
  have e : (fun y => G (y + Pi.single i 1)) = G := funext h
  unfold pd
  rw [← fderiv_comp_add_right, e]

lemma w_per {n : ℕ} {G : (Fin n → ℝ) → V3} {i : Fin n} (h : Per G i) (j k : Fin n) :
    Per (w G j k) i := by
  intro x
  simp only [w, h x, pd_per h j x, pd_per h k x]

lemma ins {n : ℕ} (i : Fin (n+1)) (x : Fin n → ℝ) :
    (i.insertNth 1 x : Fin (n+1) → ℝ) = (i.insertNth 0 x : Fin (n+1) → ℝ) + Pi.single i 1 := by
  funext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simp
  · simp [-Fin.reduceLast, Fin.succAbove_ne]

/-- affine projection -/
noncomputable def P (a : E4) : E5 →L[ℝ] E4 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i.castSucc
    + a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (Fin.last 4)
lemma P_apply (a : E4) (y : E5) (i : Fin 4) : P a y i = y i.castSucc + a i * y (Fin.last 4) := by
  simp [-Fin.reduceLast, P]
lemma P_cast (a : E4) (i : Fin 4) : P a (Pi.single i.castSucc 1) = Pi.single i 1 := by
  funext j
  simp [-Fin.reduceLast, P_apply, Pi.single_apply, (Fin.castSucc_lt_last i).ne']
lemma P_last (a : E4) : P a (Pi.single (Fin.last 4) 1) = a := by
  funext j
  simp [-Fin.reduceLast, P_apply, (Fin.castSucc_lt_last j).ne]
lemma P_snoc (a x : E4) (t : ℝ) : P a (Fin.snoc x t : E5) = x + t • a := by
  funext j; simp [-Fin.reduceLast, P_apply, mul_comm]

lemma D_comp (g : E4 → ℝ) (hg : ContDiff ℝ 1 g) (a : E4) (m : Fin 5) (y : E5) :
    D (fun y => g (P a y)) m y = fderiv ℝ g (P a y) (P a (Pi.single m 1)) := by
  have h : HasFDerivAt (fun y => g (P a y)) ((fderiv ℝ g (P a y)).comp (P a)) y :=
    ((hg.differentiable (by norm_num)) (P a y)).hasFDerivAt.comp y (P a).hasFDerivAt
  unfold D; rw [h.fderiv]; rfl
lemma pd_comp (g : E4 → V3) (hg : ContDiff ℝ 2 g) (a : E4) (m : Fin 5) (y : E5) :
    pd (fun y => g (P a y)) m y = fderiv ℝ g (P a y) (P a (Pi.single m 1)) := by
  have h : HasFDerivAt (fun y => g (P a y)) ((fderiv ℝ g (P a y)).comp (P a)) y :=
    ((hg.differentiable (by norm_num)) (P a y)).hasFDerivAt.comp y (P a).hasFDerivAt
  unfold pd; rw [h.fderiv]; rfl
lemma w_comp (g : E4 → V3) (hg : ContDiff ℝ 2 g) (a : E4) (i j : Fin 4) (y : E5) :
    w (fun y => g (P a y)) i.castSucc j.castSucc y = w g i j (P a y) := by
  simp only [w, pd_comp g hg, P_cast]; rfl

lemma P_per {α : Type*} {g : E4 → α} {i : Fin 4} (h : Per g i) (a : E4) :
    Per (fun y => g (P a y)) i.castSucc := by
  intro y; simp only [map_add, P_cast]; exact h _

lemma shiftavg {g : E4 → ℝ} (hg : ContDiff ℝ 1 g) (hp : ∀ i, Per g i) (a : E4) :
    ∫ x in Q 4, g (x + a) = ∫ x in Q 4, g x := by
  have hc : ContDiff ℝ 1 (fun y => g (P a y)) := hg.comp (P a).contDiff
  let b : Fin 5 → ℝ := Fin.snoc (fun i => - a i) 1
  have hD : ∀ (i : Fin 5) y, D (fun y => b i * g (P a y)) i y
      = b i * fderiv ℝ g (P a y) (P a (Pi.single i 1)) := by
    intro i y
    rw [← D_comp g hg]
    unfold D
    rw [((hc.differentiable (by norm_num) y).hasFDerivAt.const_mul (b i)).fderiv]
    simp
  have := stokes (n := 4) (fun i y => b i * g (P a y)) (fun i => contDiff_const.mul hc) (by
    intro y
    simp only [hD]
    rw [Fin.sum_univ_castSucc]
    simp only [P_cast, P_last, b, Fin.snoc_castSucc, Fin.snoc_last]
    have : a = ∑ i, a i • (Pi.single i 1 : E4) := by
      funext j; simp [-Fin.reduceLast, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← this]
    simp [-Fin.reduceLast, Finset.sum_neg_distrib]) (by
    intro i x
    rw [ins]
    exact congrArg (b i.castSucc * ·) (P_per (hp i) a _))
  simpa [-Fin.reduceLast, b, P_snoc] using this

/-- wedge -/
noncomputable def W {n : ℕ} (F G : (Fin n → ℝ) → V3) (a b c d : Fin n) (x : Fin n → ℝ) : ℝ :=
  w F a b x * w G c d x - w F a c x * w G b d x + w F a d x * w G b c x
  + w F b c x * w G a d x - w F b d x * w G a c x + w F c d x * w G a b x

lemma D_W {n : ℕ} {F G : (Fin n → ℝ) → V3} (hF : ContDiff ℝ 2 F) (hF0 : ∀ x, ip (F x) (F x) ≠ 0)
    (hG : ContDiff ℝ 2 G) (hG0 : ∀ x, ip (G x) (G x) ≠ 0) (a b c d m : Fin n) (x) :
    D (W F G a b c d) m x =
      (D (w F a b) m x * w G c d x + w F a b x * D (w G c d) m x)
    - (D (w F a c) m x * w G b d x + w F a c x * D (w G b d) m x)
    + (D (w F a d) m x * w G b c x + w F a d x * D (w G b c) m x)
    + (D (w F b c) m x * w G a d x + w F b c x * D (w G a d) m x)
    - (D (w F b d) m x * w G a c x + w F b d x * D (w G a c) m x)
    + (D (w F c d) m x * w G a b x + w F c d x * D (w G a b) m x) := by
  have f := fun i j => ((w_contDiff hF hF0 i j).differentiable (by norm_num) x).hasFDerivAt
  have g := fun i j => ((w_contDiff hG hG0 i j).differentiable (by norm_num) x).hasFDerivAt
  have := (((((f a b).mul (g c d)).sub ((f a c).mul (g b d))).add ((f a d).mul (g b c))).add
    ((f b c).mul (g a d))).sub ((f b d).mul (g a c)) |>.add ((f c d).mul (g a b))
  have e : fderiv ℝ (W F G a b c d) x = _ := this.fderiv
  unfold D
  rw [e]
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul]
  ring

lemma W_contDiff {n : ℕ} {F G : (Fin n → ℝ) → V3} (hF : ContDiff ℝ 2 F)
    (hF0 : ∀ x, ip (F x) (F x) ≠ 0)
    (hG : ContDiff ℝ 2 G) (hG0 : ∀ x, ip (G x) (G x) ≠ 0) (a b c d : Fin n) :
    ContDiff ℝ 1 (W F G a b c d) := by
  have f := fun i j => w_contDiff hF hF0 i j
  have g := fun i j => w_contDiff hG hG0 i j
  exact (((((f a b).mul (g c d)).sub ((f a c).mul (g b d))).add ((f a d).mul (g b c))).add
    ((f b c).mul (g a d))).sub ((f b d).mul (g a c)) |>.add ((f c d).mul (g a b))

lemma closed' {n : ℕ} {G : (Fin n → ℝ) → V3} (hG : ContDiff ℝ 2 G)
    (h0 : ∀ x, ip (G x) (G x) ≠ 0) (i j m : Fin n) (x) :
    D (w G i j) m x + D (w G j m) i x - D (w G i m) j x = 0 := by
  have h := closed hG h0 i j m x
  have : w G m i = fun x => - w G i m x := funext (w_anti G i m)
  rw [this] at h
  have e : D (fun x => - w G i m x) j x = - D (w G i m) j x := by
    unfold D; rw [fderiv_fun_neg]; rfl
  rw [e] at h; linarith

lemma W_stokes {F G : E5 → V3} (hF : ContDiff ℝ 2 F) (hF0 : ∀ x, ip (F x) (F x) ≠ 0)
    (hG : ContDiff ℝ 2 G) (hG0 : ∀ x, ip (G x) (G x) ≠ 0)
    (pF : ∀ i : Fin 4, Per F i.castSucc) (pG : ∀ i : Fin 4, Per G i.castSucc) :
    ∫ x in Q 4, W F G 0 1 2 3 (Fin.snoc x 1) = ∫ x in Q 4, W F G 0 1 2 3 (Fin.snoc x 0) := by
  have hn : ∀ a b c d m x, D (fun x => - W F G a b c d x) m x = - D (W F G a b c d) m x := by
    intro a b c d m x
    unfold D; rw [fderiv_fun_neg]; rfl
  have hW := W_contDiff hF hF0 hG hG0
  have hWp : ∀ (i : Fin 4) a b c d, Per (W F G a b c d) i.castSucc := by
    intro i a b c d x
    simp only [W, w_per (pF i) _ _ x, w_per (pG i) _ _ x]
  have := stokes (n := 4) ![W F G 1 2 3 4, fun x => - W F G 0 2 3 4 x, W F G 0 1 3 4,
    fun x => - W F G 0 1 2 4 x, W F G 0 1 2 3] (by
      intro i
      fin_cases i
      · exact hW _ _ _ _
      · exact (hW _ _ _ _).neg
      · exact hW _ _ _ _
      · exact (hW _ _ _ _).neg
      · exact hW _ _ _ _) (by
      intro x
      rw [Fin.sum_univ_five]
      change D (W F G 1 2 3 4) 0 x + D (fun x => - W F G 0 2 3 4 x) 1 x + D (W F G 0 1 3 4) 2 x
        + D (fun x => - W F G 0 1 2 4 x) 3 x + D (W F G 0 1 2 3) 4 x = 0
      rw [hn, hn]
      simp only [D_W hF hF0 hG hG0]
      have f := fun i j m => closed' hF hF0 i j m x
      have g := fun i j m => closed' hG hG0 i j m x
      linear_combination
        w G 3 4 x * f 0 1 2 - w G 2 4 x * f 0 1 3 + w G 2 3 x * f 0 1 4 + w G 1 4 x * f 0 2 3
        - w G 1 3 x * f 0 2 4 + w G 1 2 x * f 0 3 4 - w G 0 4 x * f 1 2 3 + w G 0 3 x * f 1 2 4
        - w G 0 2 x * f 1 3 4 + w G 0 1 x * f 2 3 4
        + w F 3 4 x * g 0 1 2 - w F 2 4 x * g 0 1 3 + w F 2 3 x * g 0 1 4 + w F 1 4 x * g 0 2 3
        - w F 1 3 x * g 0 2 4 + w F 1 2 x * g 0 3 4 - w F 0 4 x * g 1 2 3 + w F 0 3 x * g 1 2 4
        - w F 0 2 x * g 1 3 4 + w F 0 1 x * g 2 3 4) (by
      intro i x
      rw [ins]
      fin_cases i
      · exact hWp 0 _ _ _ _ _
      · exact congrArg Neg.neg (hWp 1 _ _ _ _ _)
      · exact hWp 2 _ _ _ _ _
      · exact congrArg Neg.neg (hWp 3 _ _ _ _ _))
  exact this

lemma W_shift {H : E4 → V3} (hH : ContDiff ℝ 2 H) (h0 : ∀ x, ip (H x) (H x) ≠ 0)
    (hp : ∀ i, Per H i) (s : E4) :
    ∫ x in Q 4, (w H 0 1 x * w H 2 3 (x+s) - w H 0 2 x * w H 1 3 (x+s) + w H 0 3 x * w H 1 2 (x+s)
      + w H 1 2 x * w H 0 3 (x+s) - w H 1 3 x * w H 0 2 (x+s) + w H 2 3 x * w H 0 1 (x+s)) = 0 := by
  have := W_stokes (F := fun y => H (P 0 y)) (G := fun y => H (P s y))
    (hH.comp (P 0).contDiff) (fun _ => h0 _) (hH.comp (P s).contDiff) (fun _ => h0 _)
    (fun i => P_per (hp i) 0) (fun i => P_per (hp i) s)
  have e : ∀ (a : E4) (i j : Fin 4) (y : E5), w (fun y => H (P a y)) i.castSucc j.castSucc y
    = w H i j (P a y) := w_comp H hH
  have e' : ∀ y, W (fun y => H (P 0 y)) (fun y => H (P s y)) 0 1 2 3 y
      = w H 0 1 (P 0 y) * w H 2 3 (P s y) - w H 0 2 (P 0 y) * w H 1 3 (P s y)
      + w H 0 3 (P 0 y) * w H 1 2 (P s y)
      + w H 1 2 (P 0 y) * w H 0 3 (P s y) - w H 1 3 (P 0 y) * w H 0 2 (P s y)
      + w H 2 3 (P 0 y) * w H 0 1 (P s y) := by
    intro y
    simp only [← e]; rfl
  simp only [e', P_snoc, smul_zero, add_zero, one_smul, zero_smul] at this
  rw [this]
  have z : ∀ x, w H 0 1 x * w H 2 3 x - w H 0 2 x * w H 1 3 x + w H 0 3 x * w H 1 2 x
      + w H 1 2 x * w H 0 3 x - w H 1 3 x * w H 0 2 x + w H 2 3 x * w H 0 1 x = 0 := by
    intro x; linear_combination 2 * plucker H 0 1 2 3 x
  simp [-Fin.reduceLast, z]

noncomputable def av (f : E4 → ℝ) : ℝ := ∫ x in Q 4, f x

lemma av_rel {H : E4 → V3} (hH : ContDiff ℝ 2 H) (h0 : ∀ x, ip (H x) (H x) ≠ 0)
    (hp : ∀ i, Per H i) :
    av (w H 0 1) * av (w H 2 3) - av (w H 0 2) * av (w H 1 3) + av (w H 0 3) * av (w H 1 2) = 0 := by
  have c := fun i j => (w_contDiff hH h0 i j).continuous
  let T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 × E4 → ℝ :=
    fun i j k l z => w H i j z.2 * w H k l (z.2 + z.1)
  have cT : ∀ i j k l, Continuous (T i j k l) := fun i j k l =>
    ((c i j).comp continuous_snd).mul ((c k l).comp (continuous_snd.add continuous_fst))
  have hK : IsCompact (Q 4 ×ˢ Q 4) := isCompact_Icc.prod isCompact_Icc
  have I : ∀ {f : E4 × E4 → ℝ}, Continuous f →
      IntegrableOn f (Q 4 ×ˢ Q 4) ((volume : Measure E4).prod volume) := fun hf =>
    hf.continuousOn.integrableOn_compact hK
  have A : ∀ i j k l, ∫ z in Q 4 ×ˢ Q 4, T i j k l z ∂((volume : Measure E4).prod volume)
      = av (w H i j) * av (w H k l) := by
    intro i j k l
    rw [← Measure.prod_restrict, integral_prod_symm _ (by
      rw [Measure.prod_restrict]; exact I (cT i j k l))]
    have : ∀ x, ∫ s in Q 4, T i j k l (s, x) = w H i j x * av (w H k l) := by
      intro x
      simp only [T, integral_const_mul]
      have := shiftavg (w_contDiff hH h0 k l) (fun m => w_per (hp m) k l) x
      simp only [add_comm x]
      rw [this]; rfl
    simp only [this, integral_mul_const]; rfl
  have Z : ∫ z in Q 4 ×ˢ Q 4, (T 0 1 2 3 z - T 0 2 1 3 z + T 0 3 1 2 z + T 1 2 0 3 z
      - T 1 3 0 2 z + T 2 3 0 1 z) ∂((volume : Measure E4).prod volume) = 0 := by
    rw [setIntegral_prod _ (I (by fun_prop))]
    simp only [T, W_shift hH h0 hp, integral_zero]
  rw [integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_sub (I (by fun_prop)) (I (by fun_prop)),
    integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_sub (I (by fun_prop)) (I (by fun_prop))] at Z
  simp only [A] at Z
  linarith

lemma HI {k : E4 → ℝ → V3} (hk : ContDiff ℝ 2 (fun y : E5 => k (P 0 y) (y (Fin.last 4))))
    (h0 : ∀ x t, ip (k x t) (k x t) ≠ 0) {i j : Fin 4} (hij : i ≠ j)
    (pi : ∀ t, Per (fun x => k x t) i) (pj : ∀ t, Per (fun x => k x t) j) :
    av (w (fun x => k x 1) i j) = av (w (fun x => k x 0) i j) := by
  set K : E5 → V3 := fun y : E5 => k (P 0 y) (y (Fin.last 4)) with hKdef
  have hK0 : ∀ x, ip (K x) (K x) ≠ 0 := fun x => h0 _ _
  have hl : ∀ i : Fin 4, i.castSucc ≠ Fin.last 4 := fun i => (Fin.castSucc_lt_last i).ne
  have hc : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
  have pK : ∀ i, (∀ t, Per (fun x => k x t) i) → Per K i.castSucc := by
    intro i h y
    simp only [hKdef, map_add, P_cast]
    have : (y + Pi.single i.castSucc 1 : E5) (Fin.last 4) = y (Fin.last 4) := by
      simp [-Fin.reduceLast, (hl i).symm]
    rw [this]; exact h _ _
  have key : ∀ t x, w K i.castSucc j.castSucc (Fin.snoc x t) = w (fun x => k x t) i j x := by
    intro t x
    have hs : ∀ x : E4, k x t = K (Fin.snoc x t) := by
      intro x; simp [-Fin.reduceLast, hKdef, P_snoc]
    have hd : ∀ m : Fin 4, pd (fun x => k x t) m x = pd K m.castSucc (Fin.snoc x t) := by
      intro m
      have L : HasDerivAt (fun r : ℝ => (Fin.snoc (x + r • Pi.single m (1:ℝ)) t : E5))
          (Pi.single m.castSucc 1) 0 := by
        have := line (Fin.snoc x t : E5) (Pi.single m.castSucc 1)
        convert this using 2 with r
        funext l
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simp [-Fin.reduceLast, (hl m).symm]
        · simp [-Fin.reduceLast, Pi.single_apply]
      have e5 : (Fin.snoc (x + (0:ℝ) • Pi.single m (1:ℝ)) t : E5) = Fin.snoc x t := by simp
      have a1 : HasFDerivAt K (fderiv ℝ K (Fin.snoc x t))
          (Fin.snoc (x + (0:ℝ) • Pi.single m (1:ℝ)) t : E5) := by
        rw [e5]; exact (hk.differentiable (by norm_num) _).hasFDerivAt
      have a2 := a1.comp_hasDerivAt 0 L
      have cs : ContDiff ℝ 2 (fun x : E4 => (Fin.snoc x t : E5)) := by
        rw [contDiff_pi]
        intro l
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simpa [-Fin.reduceLast] using contDiff_const
        · simpa using contDiff_apply ℝ ℝ l
      have ck : ContDiff ℝ 2 (fun x => k x t) := by
        simp only [hs]; exact hk.comp cs
      have b1 : HasFDerivAt (fun x => k x t) (fderiv ℝ (fun x => k x t) x)
          (x + (0:ℝ) • Pi.single m (1:ℝ)) := by
        simpa using (ck.differentiable (by norm_num) x).hasFDerivAt
      have b2 := b1.comp_hasDerivAt 0 (line x (Pi.single m (1:ℝ)))
      have : (K ∘ fun r : ℝ => (Fin.snoc (x + r • Pi.single m (1:ℝ)) t : E5))
          = (fun x => k x t) ∘ fun r : ℝ => x + r • Pi.single m (1:ℝ) := by
        funext r; exact (hs _).symm
      rw [this] at a2
      exact b2.unique a2
    simp only [w, hd, ← hs]
  let f : Fin 5 → E5 → ℝ := fun m => if m = Fin.last 4 then w K i.castSucc j.castSucc else
    if m = i.castSucc then w K j.castSucc (Fin.last 4) else
    if m = j.castSucc then w K (Fin.last 4) i.castSucc else fun _ => 0
  have fl : f (Fin.last 4) = w K i.castSucc j.castSucc := by simp [-Fin.reduceLast, f]
  have fi : f i.castSucc = w K j.castSucc (Fin.last 4) := by simp [-Fin.reduceLast, f, hl]
  have fj : f j.castSucc = w K (Fin.last 4) i.castSucc := by simp [-Fin.reduceLast, f, hl, hc.symm]
  have fo : ∀ m, m ≠ Fin.last 4 → m ≠ i.castSucc → m ≠ j.castSucc → f m = fun _ => 0 := by
    intro m a b c; simp [-Fin.reduceLast, f, a, b, c]
  have := stokes (n := 4) f (by
    intro m
    by_cases a : m = Fin.last 4
    · rw [a, fl]; exact w_contDiff hk hK0 _ _
    by_cases b : m = i.castSucc
    · rw [b, fi]; exact w_contDiff hk hK0 _ _
    by_cases c : m = j.castSucc
    · rw [c, fj]; exact w_contDiff hk hK0 _ _
    rw [fo m a b c]; exact contDiff_const) (by
    intro x
    have : ∀ m, D (f m) m x = (if m = Fin.last 4 then D (w K i.castSucc j.castSucc) (Fin.last 4) x else 0)
      + (if m = i.castSucc then D (w K j.castSucc (Fin.last 4)) i.castSucc x else 0)
      + (if m = j.castSucc then D (w K (Fin.last 4) i.castSucc) j.castSucc x else 0) := by
      intro m
      by_cases a : m = Fin.last 4
      · subst a; rw [fl]; simp [-Fin.reduceLast, (hl _).symm]
      by_cases b : m = i.castSucc
      · subst b; rw [fi]; simp [-Fin.reduceLast, hl, hc]
      by_cases c : m = j.castSucc
      · subst c; rw [fj]; simp [-Fin.reduceLast, hl, hc.symm]
      rw [fo m a b c]; simp [-Fin.reduceLast, a, b, c, D]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact closed hk hK0 _ _ _ x) (by
    intro m x
    rw [ins]
    by_cases b : m = i
    · rw [b, fi]; exact w_per (pK i pi) _ _ _
    by_cases c : m = j
    · rw [c, fj]; exact w_per (pK j pj) _ _ _
    rw [fo _ (hl m) (fun h => b (Fin.castSucc_injective _ h)) (fun h => c (Fin.castSucc_injective _ h))])
  rw [fl] at this
  simp only [key] at this
  exact this
end OMA
namespace OMA
open MeasureTheory
open scoped Convolution

lemma mal {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace T] [CompactSpace S]
    [Group T] [IsTopologicalGroup T] (h : C(S, S) ≃ₜ C(T, T)) (e : S) :
    ∃ μ : S × S → S, Continuous μ ∧ (∀ a, μ (a, e) = a) ∧ ∀ b, μ (e, b) = b := by
  let i : S → C(T, T) := fun a => h (ContinuousMap.const S a)
  have hi : Continuous i := h.continuous.comp ContinuousMap.continuous_const'
  refine ⟨fun p => (h.symm (i p.1 * (i e)⁻¹ * i p.2)) e, ?_, ?_, ?_⟩
  · have : Continuous fun p : S × S => h.symm (i p.1 * (i e)⁻¹ * i p.2) :=
      h.symm.continuous.comp
        (((hi.comp continuous_fst).mul continuous_const).mul (hi.comp continuous_snd))
    exact (continuous_eval_const e).comp this
  · intro a; simp [i]
  · intro b; simp [i]

lemma quat : Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ
    (Metric.sphere (0 : Quaternion ℝ) 1)) := by
  let L := Quaternion.linearIsometryEquivTuple.symm
  refine ⟨(L.toHomeomorph.subtype ?_)⟩
  intro x
  simp

lemma per_int {α : Type*} {F : (Fin 4 → ℝ) → α} (hp : ∀ (i : Fin 4) x, F (x + Pi.single i 1) = F x)
    (n : Fin 4 → ℤ) (x : Fin 4 → ℝ) : F (x + fun i => (n i : ℝ)) = F x := by
  have h1 : ∀ (i : Fin 4) (n : ℤ) x, F (x + n • Pi.single i 1) = F x := fun i n x =>
    (Function.Periodic.zsmul (fun x => hp i x) n) x
  have : (fun i => (n i : ℝ)) = n 0 • (Pi.single 0 1 : Fin 4 → ℝ) + n 1 • (Pi.single 1 1 : Fin 4 → ℝ)
      + n 2 • (Pi.single 2 1 : Fin 4 → ℝ) + n 3 • (Pi.single 3 1 : Fin 4 → ℝ) := by
    funext i; fin_cases i <;> simp []
  rw [this, ← add_assoc, ← add_assoc, ← add_assoc, h1, h1, h1, h1]

lemma unif {F : (Fin 4 → ℝ) → V3} (hF : Continuous F)
    (hp : ∀ (i : Fin 4) x, F (x + Pi.single i 1) = F x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist x y < δ → dist (F x) (F y) < ε := by
  have hK : IsCompact (Set.Icc (fun _ => -1 : Fin 4 → ℝ) (fun _ => 2)) := isCompact_Icc
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε he
  refine ⟨min δ 1, lt_min hδ one_pos, fun x y hxy => ?_⟩
  let n : Fin 4 → ℤ := fun i => -⌊x i⌋
  rw [← per_int hp n x, ← per_int hp n y]
  have hc : ∀ i, |x i - y i| < 1 := fun i =>
    lt_of_le_of_lt (dist_le_pi_dist x y i) (lt_of_lt_of_le hxy (min_le_right _ _))
  apply H
  · constructor <;> intro i <;> simp only [Pi.add_apply, n] <;> push_cast <;>
      linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  · constructor <;> intro i <;> simp only [Pi.add_apply, n] <;> push_cast <;>
      linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i), abs_lt.1 (hc i)]
  · rw [dist_add_right]; exact lt_of_lt_of_le hxy (min_le_left _ _)

lemma moll {F : (Fin 4 → ℝ) → V3} (hF : Continuous F)
    (hp : ∀ (i : Fin 4) x, F (x + Pi.single i 1) = F x) (h1 : ∀ x, ip (F x) (F x) = 1) :
    ∃ H : (Fin 4 → ℝ) → V3, ContDiff ℝ 2 H ∧ (∀ (i : Fin 4) x, H (x + Pi.single i 1) = H x) ∧
      ∀ x, 0 < ip (H x) (F x) := by
  obtain ⟨δ, hδ, hu⟩ := unif hF hp (show (0:ℝ) < 1/4 by norm_num)
  let φ : ContDiffBump (0 : Fin 4 → ℝ) := ⟨δ/2, δ, by linarith, by linarith⟩
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hF.locallyIntegrable
  · intro i x
    simp only [convolution_def]
    congr 1; funext t
    rw [show x + Pi.single i 1 - t = (x - t) + Pi.single i 1 by abel, hp]
  · intro x
    have := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 1/4) (g := F)
      hF.aestronglyMeasurable (fun y hy => (hu y x hy).le)
    generalize (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x = h at this ⊢
    have hc := fun i => abs_le.1 ((dist_le_pi_dist h (F x) i).trans this)
    have h2 := h1 x
    generalize F x = f at *
    simp only [ip] at *
    have a : ∀ i, h i * f i ≥ f i * f i - 1/4 * |f i| := by
      intro i
      have : |(h i - f i) * f i| ≤ 1/4 * |f i| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 (hc i)) (abs_nonneg _)
      nlinarith [(abs_le.1 this).1]
    have b : ∀ i, |f i| ≤ (f i * f i + 1)/2 := by
      intro i; nlinarith [sq_nonneg (|f i| - 1), abs_mul_abs_self (f i)]
    linarith [a 0, a 1, a 2, b 0, b 1, b 2]
end OMA
namespace OMA
open MeasureTheory

lemma ip_pos_of {a b : V3} (h : 0 < ip a b) : 0 < ip b b := by
  refine ip_pos fun h0 => ?_
  have h1 : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 := by
    simp only [ip] at h0
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_self_eq_zero.1 <;>
      nlinarith [mul_self_nonneg (b 0), mul_self_nonneg (b 1), mul_self_nonneg (b 2)]
  simp [ip, h1] at h
lemma ip_comm (a b : V3) : ip a b = ip b a := by simp only [ip]; ring

lemma cmp {A B : E4 → V3} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (h : ∀ x, 0 < ip (A x) (B x))
    {i j : Fin 4} (hij : i ≠ j) (Ai : Per A i) (Aj : Per A j) (Bi : Per B i) (Bj : Per B j) :
    av (w A i j) = av (w B i j) := by
  have hl : ContDiff ℝ 2 (fun y : E5 => Real.sin (y (Fin.last 4) * (Real.pi / 2)) ^ 2) :=
    (Real.contDiff_sin.comp ((contDiff_apply ℝ ℝ (Fin.last 4)).mul contDiff_const)).pow 2
  have := HI (k := fun x t => (1 - Real.sin (t * (Real.pi / 2)) ^ 2) • B x
      + (Real.sin (t * (Real.pi / 2)) ^ 2) • A x)
    (((contDiff_const.sub hl).smul (hB.comp (P 0).contDiff)).add
      (hl.smul (hA.comp (P 0).contDiff))) (by
      intro x t
      have s0 : 0 ≤ Real.sin (t * (Real.pi / 2)) ^ 2 := sq_nonneg _
      have s1 : Real.sin (t * (Real.pi / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      generalize Real.sin (t * (Real.pi / 2)) ^ 2 = s at *
      have h1 := h x
      have h2 := ip_pos_of h1
      have h3 := ip_pos_of (a := B x) (b := A x) (by rw [ip_comm]; exact h1)
      have e : ip ((1 - s) • B x + s • A x) ((1 - s) • B x + s • A x)
          = (1-s)^2 * ip (B x) (B x) + 2 * (s * (1-s)) * ip (A x) (B x) + s^2 * ip (A x) (A x) := by
        simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      have t2 : 0 ≤ 2 * (s * (1-s)) * ip (A x) (B x) := by
        have := mul_nonneg s0 (sub_nonneg.2 s1); positivity
      rcases eq_or_lt_of_le s0 with hs | hs
      · subst hs; simp; exact h2.ne'
      · have : 0 < s^2 * ip (A x) (A x) := by positivity
        have : 0 ≤ (1-s)^2 * ip (B x) (B x) := by positivity
        linarith) hij
    (fun t x => by simp only [Ai x, Bi x]) (fun t x => by simp only [Aj x, Bj x])
  simpa using this

def pr (i j : Fin 4) (x : E4) : E4 := fun m => if m = i ∨ m = j then x m else 0
lemma pr_contDiff (i j : Fin 4) : ContDiff ℝ 2 (pr i j) := by
  rw [contDiff_pi]; intro m
  unfold pr
  split_ifs
  · exact contDiff_apply ℝ ℝ m
  · exact contDiff_const
lemma pr_per {α : Type*} {H : E4 → α} (hp : ∀ i, Per H i) (i j m : Fin 4) (hm : m = i ∨ m = j) :
    Per (fun x => H (pr i j x)) m := by
  intro x
  have : pr i j (x + Pi.single m 1) = pr i j x + Pi.single m 1 := by
    funext l
    by_cases h : l = m
    · subst h; simp [pr, hm]
    · simp [pr, h]
  simp only [this]; exact hp m _

lemma shrink {H : E4 → V3} (hH : ContDiff ℝ 2 H) (h0 : ∀ x, ip (H x) (H x) ≠ 0)
    (hp : ∀ i, Per H i) {i j : Fin 4} (hij : i ≠ j) :
    av (w H i j) = av (w (fun x => H (pr i j x)) i j) := by
  let c : E4 → ℝ → E4 := fun x t m => if m = i ∨ m = j then x m else t * x m
  have hc : ContDiff ℝ 2 (fun y : E5 => c (P 0 y) (y (Fin.last 4))) := by
    rw [contDiff_pi]; intro m
    have hm : ContDiff ℝ 2 (fun y : E5 => P 0 y m) := contDiff_pi.1 (P 0).contDiff m
    by_cases h : m = i ∨ m = j
    · simp only [c, if_pos h]; exact hm
    · simp only [c, if_neg h]; exact (contDiff_apply ℝ ℝ (Fin.last 4)).mul hm
  have hq : ∀ m, m = i ∨ m = j → ∀ t, Per (fun x => H (c x t)) m := by
    intro m hm t x
    have : c (x + Pi.single m 1) t = c x t + Pi.single m 1 := by
      funext l
      by_cases h : l = m
      · subst h; simp [c, hm]
      · simp [c, h]
    simp only [this]; exact hp m _
  have := HI (k := fun x t => H (c x t)) (hH.comp hc) (fun _ _ => h0 _) hij (hq i (Or.inl rfl))
    (hq j (Or.inr rfl))
  have e1 : ∀ x, c x 1 = x := by intro x; funext m; simp [c]
  have e0 : ∀ x, c x 0 = pr i j x := by intro x; funext m; simp [c, pr]
  simpa only [e1, e0] using this

noncomputable def cs (x : ℝ) : ℝ := Real.cos (2 * Real.pi * x)
noncomputable def sn (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)
lemma cs_per (x : ℝ) : cs (x + 1) = cs x := by unfold cs; rw [mul_add, mul_one, Real.cos_add_two_pi]
lemma sn_per (x : ℝ) : sn (x + 1) = sn x := by unfold sn; rw [mul_add, mul_one, Real.sin_add_two_pi]
lemma cs_half (x : ℝ) : cs (x + 1/2) = - cs x := by
  unfold cs; rw [← Real.cos_add_pi]; congr 1; ring
lemma cs0 : cs 0 = 1 := by simp [cs]
lemma sn0 : sn 0 = 0 := by simp [sn]
lemma cs_cd : ContDiff ℝ 2 cs := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
lemma sn_cd : ContDiff ℝ 2 sn := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
lemma sc (x : ℝ) : sn x ^ 2 + cs x ^ 2 = 1 := Real.sin_sq_add_cos_sq _
lemma cs_d (x : ℝ) : HasDerivAt cs (- (2 * Real.pi) * sn x) x := by
  have := ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos
  refine this.congr_deriv ?_; simp [sn]; ring
lemma sn_d (x : ℝ) : HasDerivAt sn (2 * Real.pi * cs x) x := by
  have := ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  refine this.congr_deriv ?_; simp [cs]; ring

noncomputable def sk (x y : ℝ) : V3 := ![sn x, sn y, 1 + cs x + cs y]
noncomputable def lam (x y : ℝ) : ℝ := (1 - cs x) * (1 - cs y)
noncomputable def N (x y : ℝ) : V3 := ![lam x y * sn x, lam x y * sn y, 1 + cs x + cs y]

lemma N_sk (x y : ℝ) : 0 < ip (N x y) (sk x y) := by
  have e : ip (N x y) (sk x y) = lam x y * (sn x ^ 2 + sn y ^ 2) + (1 + cs x + cs y) ^ 2 := by
    simp [ip, N, sk]; ring
  rw [e]
  have a := sc x
  have b := sc y
  have a1 : cs x ≤ 1 := Real.cos_le_one _
  have b1 : cs y ≤ 1 := Real.cos_le_one _
  have l0 : 0 ≤ lam x y := mul_nonneg (by linarith) (by linarith)
  have t1 : 0 ≤ lam x y * (sn x ^ 2 + sn y ^ 2) := by positivity
  by_contra hn
  have h1 : (1 + cs x + cs y) ^ 2 = 0 := by nlinarith [sq_nonneg (1 + cs x + cs y)]
  have h2 : 1 + cs x + cs y = 0 := by simpa using h1
  have h3 : lam x y * (sn x ^ 2 + sn y ^ 2) = 0 := by linarith
  have cx : cs x = - 1 - cs y := by linarith
  have a2 : -1 ≤ cs x := Real.neg_one_le_cos _
  have b2 : -1 ≤ cs y := Real.neg_one_le_cos _
  have p1 : 0 < 1 - cs x := by linarith
  have p2 : 0 < 1 - cs y := by linarith
  have l1 : 0 < lam x y := mul_pos p1 p2
  have : sn x ^ 2 + sn y ^ 2 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact h
  nlinarith
lemma N_ne (x y : ℝ) : ip (N x y) (N x y) ≠ 0 :=
  (ip_pos_of (a := sk x y) (by rw [ip_comm]; exact N_sk x y)).ne'

lemma sk_cd (i j : Fin 4) : ContDiff ℝ 2 (fun x : E4 => sk (x i) (x j)) := by
  have a := contDiff_apply ℝ ℝ (n := 2) i
  have b := contDiff_apply ℝ ℝ (n := 2) j
  rw [contDiff_pi]; intro m
  fin_cases m
  · exact sn_cd.comp a
  · exact sn_cd.comp b
  · exact (contDiff_const.add (cs_cd.comp a)).add (cs_cd.comp b)
lemma N_cd (i j : Fin 4) : ContDiff ℝ 2 (fun x : E4 => N (x i) (x j)) := by
  have a := contDiff_apply ℝ ℝ (n := 2) i
  have b := contDiff_apply ℝ ℝ (n := 2) j
  have l : ContDiff ℝ 2 (fun x : E4 => lam (x i) (x j)) :=
    (contDiff_const.sub (cs_cd.comp a)).mul (contDiff_const.sub (cs_cd.comp b))
  rw [contDiff_pi]; intro m
  fin_cases m
  · exact l.mul (sn_cd.comp a)
  · exact l.mul (sn_cd.comp b)
  · exact (contDiff_const.add (cs_cd.comp a)).add (cs_cd.comp b)

lemma two_per {α : Type*} (f : ℝ → ℝ → α) (h1 : ∀ x y, f (x+1) y = f x y)
    (h2 : ∀ x y, f x (y+1) = f x y) (i j m : Fin 4) : Per (fun x : E4 => f (x i) (x j)) m := by
  intro x
  by_cases a : i = m <;> by_cases b : j = m <;> simp [a, b, h1, h2]
lemma sk_per (i j m : Fin 4) : Per (fun x : E4 => sk (x i) (x j)) m :=
  two_per sk (by intros; simp only [sk, cs_per, sn_per]) (by intros; simp only [sk, cs_per, sn_per]) i j m
lemma N_per (i j m : Fin 4) : Per (fun x : E4 => N (x i) (x j)) m :=
  two_per N (by intros; simp only [N, lam, cs_per, sn_per])
    (by intros; simp only [N, lam, cs_per, sn_per]) i j m

lemma pd_line {G : E4 → V3} (hG : ContDiff ℝ 2 G) {m : Fin 4} {x : E4} {v : V3}
    (h : HasDerivAt (fun t : ℝ => G (x + t • Pi.single m (1:ℝ))) v 0) : pd G m x = v := by
  have a : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • Pi.single m (1:ℝ)) := by
    simpa using (hG.differentiable (by norm_num) x).hasFDerivAt
  exact (a.comp_hasDerivAt 0 (line x _)).unique h

noncomputable def Sf (x y : ℝ) : ℝ := cs x + cs y + cs x * cs y

lemma w_sk {i j : Fin 4} (hij : i ≠ j) (x : E4) :
    w (fun x : E4 => sk (x i) (x j)) i j x
      = (2 * Real.pi) ^ 2 * (Sf (x i) (x j) * rh (sk (x i) (x j)) ^ 3) := by
  have L : ∀ a : ℝ, HasDerivAt (fun t : ℝ => a + t) 1 0 := fun a => (hasDerivAt_id (0:ℝ)).const_add a
  have C : ∀ a : ℝ, HasDerivAt (fun t : ℝ => cs (a + t)) (- (2 * Real.pi) * sn a) 0 := by
    intro a
    have : HasDerivAt cs (- (2 * Real.pi) * sn a) (a + 0) := by rw [add_zero]; exact cs_d a
    simpa [Function.comp_def] using this.comp 0 (L a)
  have S : ∀ a : ℝ, HasDerivAt (fun t : ℝ => sn (a + t)) (2 * Real.pi * cs a) 0 := by
    intro a
    have : HasDerivAt sn (2 * Real.pi * cs a) (a + 0) := by rw [add_zero]; exact sn_d a
    simpa [Function.comp_def] using this.comp 0 (L a)
  have h1 : pd (fun x : E4 => sk (x i) (x j)) i x
      = ![2 * Real.pi * cs (x i), 0, - (2 * Real.pi) * sn (x i)] := by
    apply pd_line (sk_cd i j)
    have e : (fun t : ℝ => sk ((x + t • Pi.single i (1:ℝ) : E4) i) ((x + t • Pi.single i (1:ℝ) : E4) j))
        = fun t => sk (x i + t) (x j) := by
      funext t; simp [hij.symm]
    rw [e, hasDerivAt_pi]; intro m
    fin_cases m
    · exact S _
    · exact hasDerivAt_const _ _
    · exact ((C _).const_add 1).add_const _
  have h2 : pd (fun x : E4 => sk (x i) (x j)) j x
      = ![0, 2 * Real.pi * cs (x j), - (2 * Real.pi) * sn (x j)] := by
    apply pd_line (sk_cd i j)
    have e : (fun t : ℝ => sk ((x + t • Pi.single j (1:ℝ) : E4) i) ((x + t • Pi.single j (1:ℝ) : E4) j))
        = fun t => sk (x i) (x j + t) := by
      funext t; simp [hij]
    rw [e, hasDerivAt_pi]; intro m
    fin_cases m
    · exact hasDerivAt_const _ _
    · exact S _
    · exact (C _).const_add _
  simp only [w, h1, h2]
  rw [← mul_assoc]; congr 1
  simp [det3, sk, Sf]
  linear_combination (2 * Real.pi)^2 * cs (x j) * sc (x i) + (2 * Real.pi)^2 * cs (x i) * sc (x j)

lemma ip_sk (x y : ℝ) : ip (sk x y) (sk x y) = 3 + 2 * Sf x y := by
  simp [ip, sk, Sf]; linear_combination sc x + sc y

lemma av_half {g : E4 → ℝ} (hg : ContDiff ℝ 1 g) (hp : ∀ i, Per g i) (a : E4)
    (h : ∀ x, g (x + a) = - g x) : av g = 0 := by
  have := shiftavg hg hp a
  simp only [h, integral_neg] at this
  unfold av; linarith

lemma av_S {i j : Fin 4} (hij : i ≠ j) : av (fun x => Sf (x i) (x j)) = 0 := by
  have a : ContDiff ℝ 1 (fun x : E4 => cs (x i)) :=
    (cs_cd.of_le (by norm_num)).comp (contDiff_apply ℝ ℝ i)
  have b : ContDiff ℝ 1 (fun x : E4 => cs (x j)) :=
    (cs_cd.of_le (by norm_num)).comp (contDiff_apply ℝ ℝ j)
  have h1 : av (fun x => cs (x i) * (1 + cs (x j))) = 0 :=
    av_half (a.mul (contDiff_const.add b)) (two_per (fun x y => cs x * (1 + cs y))
      (by intros; simp only [cs_per]) (by intros; simp only [cs_per]) i j)
      (Pi.single i (1/2)) (by
        intro x
        have e1 : (x + Pi.single i (1/2) : E4) i = x i + 1/2 := by simp
        have e2 : (x + Pi.single i (1/2) : E4) j = x j := by simp [hij.symm]
        rw [e1, e2, cs_half]; ring)
  have h2 : av (fun x => cs (x j)) = 0 :=
    av_half b (two_per (fun x y => cs y)
      (by intros; rfl) (by intros; simp only [cs_per]) i j)
      (Pi.single j (1/2)) (by
        intro x
        have e1 : (x + Pi.single j (1/2) : E4) j = x j + 1/2 := by simp
        rw [e1, cs_half])
  have : av (fun x => Sf (x i) (x j)) = av (fun x => cs (x i) * (1 + cs (x j))) + av (fun x => cs (x j)) := by
    unfold av
    rw [← integral_add]
    · congr 1; funext x; simp only [Sf]; ring
    · exact (a.mul (contDiff_const.add b)).continuous.continuousOn.integrableOn_compact isCompact_Icc
    · exact b.continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [this, h1, h2, add_zero]

lemma av_sk {i j : Fin 4} (hij : i ≠ j) : av (w (fun x : E4 => sk (x i) (x j)) i j) ≠ 0 := by
  have k0 : ∀ x y, ip (sk x y) (sk x y) ≠ 0 := fun x y => (ip_pos_of (N_sk x y)).ne'
  set c : ℝ := (√3)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have r0 : ∀ x y, 0 < rh (sk x y) := fun x y => inv_pos.2 (Real.sqrt_pos.2 (ip_pos (k0 x y)))
  have cw := (w_contDiff (sk_cd i j) (fun x => k0 _ _) i j).continuous
  have cS : Continuous (fun x : E4 => Sf (x i) (x j)) := by
    have := cs_cd.continuous
    unfold Sf; fun_prop
  let g : E4 → ℝ := fun x => (2 * Real.pi) ^ 2 * c ^ 3 * Sf (x i) (x j)
    - w (fun x : E4 => sk (x i) (x j)) i j x
  have cg : Continuous g := (continuous_const.mul cS).sub cw
  have ge : ∀ x, g x = (2 * Real.pi) ^ 2 * (Sf (x i) (x j) * (c ^ 3 - rh (sk (x i) (x j)) ^ 3)) := by
    intro x; simp only [g, w_sk hij]; ring
  have g0 : ∀ x, 0 ≤ g x := by
    intro x
    rw [ge]
    apply mul_nonneg (by positivity)
    rcases le_total 0 (Sf (x i) (x j)) with h | h
    · apply mul_nonneg h
      apply sub_nonneg.2
      apply pow_le_pow_left₀ (r0 _ _).le
      exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by rw [ip_sk]; linarith))
    · apply mul_nonneg_of_nonpos_of_nonpos h
      apply sub_nonpos.2
      apply pow_le_pow_left₀ c0.le
      exact inv_anti₀ (Real.sqrt_pos.2 (ip_pos (k0 _ _)))
        (Real.sqrt_le_sqrt (by rw [ip_sk]; linarith))
  let p : E4 := fun _ => 1/6
  have hp : 0 < g p := by
    rw [ge]
    have cp : cs (1/6) = 1/2 := by
      unfold cs; rw [show 2 * Real.pi * (1/6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    have hS : Sf (p i) (p j) = 5/4 := by simp only [p, Sf, cp]; norm_num
    have : rh (sk (p i) (p j)) ^ 3 < c ^ 3 := by
      apply pow_lt_pow_left₀ _ (r0 _ _).le (by norm_num)
      exact inv_strictAnti₀ (by positivity)
        (Real.sqrt_lt_sqrt (by norm_num) (by rw [ip_sk, hS]; norm_num))
    rw [hS]
    have := sub_pos.2 this
    positivity
  have Ig : IntegrableOn g (Q 4) := cg.continuousOn.integrableOn_compact isCompact_Icc
  have pos : 0 < ∫ x in Q 4, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall g0) Ig]
    let U : Set E4 := Set.pi Set.univ fun _ => Set.Ioo (0:ℝ) 1
    have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have o : IsOpen (Function.support g ∩ U) := cg.isOpen_support.inter hU
    refine lt_of_lt_of_le (o.measure_pos volume ⟨p, hp.ne', ?_⟩) (measure_mono ?_)
    · intro _ _; constructor <;> norm_num [p]
    · rintro x ⟨a, b⟩
      exact ⟨a, fun m => (b m trivial).1.le, fun m => (b m trivial).2.le⟩
  have e : ∫ x in Q 4, g x = (2 * Real.pi) ^ 2 * c ^ 3 * av (fun x => Sf (x i) (x j))
      - av (w (fun x : E4 => sk (x i) (x j)) i j) := by
    simp only [g]
    rw [integral_sub, integral_const_mul]; · rfl
    · exact (continuous_const.mul cS).continuousOn.integrableOn_compact isCompact_Icc
    · exact cw.continuousOn.integrableOn_compact isCompact_Icc
  rw [av_S hij] at e
  intro h
  rw [h] at e; linarith

abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
lemma mem_S2 (v : V3) : WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ ip v v = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [ip, sq]
lemma ip_smul (r : ℝ) (v : V3) : ip (r • v) (r • v) = r ^ 2 * ip v v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]; ring
noncomputable def q (z : ℝ × ℝ) : S2 := ⟨WithLp.toLp 2 (rh (N z.1 z.2) • N z.1 z.2), by
  rw [mem_S2, ip_smul]
  unfold rh; rw [inv_pow, Real.sq_sqrt (ip_nonneg _)]; exact inv_mul_cancel₀ (N_ne _ _)⟩
lemma q_cont : Continuous q := by
  have a := cs_cd.continuous
  have b := sn_cd.continuous
  have c : Continuous fun z : ℝ × ℝ => N z.1 z.2 := by
    refine continuous_pi fun m => ?_
    fin_cases m <;> simp [N, lam] <;> fun_prop
  have d : Continuous fun z : ℝ × ℝ => ip (N z.1 z.2) (N z.1 z.2) := by unfold ip; fun_prop
  have e : Continuous fun z : ℝ × ℝ => rh (N z.1 z.2) :=
    (Real.continuous_sqrt.comp d).inv₀ fun z => (Real.sqrt_pos.2 (ip_pos (N_ne _ _))).ne'
  exact ((PiLp.continuous_toLp 2 _).comp (e.smul c)).subtype_mk _
lemma q_congr {x y x' y' : ℝ} (h : N x y = N x' y') : q (x, y) = q (x', y') := by
  apply Subtype.ext; simp only [q, h]
lemma q_axis (x : ℝ) : q (x, 0) = q (0, 0) ∧ q (0, x) = q (0, 0) := by
  have key : ∀ x y, lam x y = 0 → 0 < 1 + cs x + cs y → rh (N x y) • N x y = ![0, 0, 1] := by
    intro x y h hp
    have hn : N x y = ![0, 0, 1 + cs x + cs y] := by simp [N, h]
    have hi : ip (N x y) (N x y) = (1 + cs x + cs y)^2 := by simp [hn, ip, sq]
    have hr : rh (N x y) = (1 + cs x + cs y)⁻¹ := by unfold rh; rw [hi, Real.sqrt_sq hp.le]
    rw [hr, hn]; funext m; fin_cases m <;> simp [hp.ne']
  have b := Real.neg_one_le_cos (2 * Real.pi * x)
  change -1 ≤ cs x at b
  have k0 := key 0 0 (by simp [lam, cs0]) (by rw [cs0]; norm_num)
  have k1 := key x 0 (by simp [lam, cs0]) (by rw [cs0]; linarith)
  have k2 := key 0 x (by simp [lam, cs0]) (by rw [cs0]; linarith)
  constructor <;> apply Subtype.ext <;> simp only [q, k0, k1, k2]

lemma noH (μ : S2 × S2 → S2) (hμ : Continuous μ) (h1 : ∀ a, μ (a, q (0,0)) = a)
    (h2 : ∀ b, μ (q (0,0), b) = b) : False := by
  let F : E4 → V3 := fun x => WithLp.ofLp (μ (q (x 0, x 1), q (x 2, x 3))).1
  have cF : Continuous F := by
    have := q_cont
    exact (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (hμ.comp (by fun_prop)))
  have pq : ∀ i j m : Fin 4, Per (fun x : E4 => q (x i, x j)) m := fun i j m =>
    two_per (fun x y => q (x, y))
      (by intros; apply q_congr; simp only [N, lam, cs_per, sn_per])
      (by intros; apply q_congr; simp only [N, lam, cs_per, sn_per]) i j m
  have pF : ∀ i x, F (x + Pi.single i 1) = F x := by
    intro i x
    have a := pq 0 1 i x
    have b := pq 2 3 i x
    simp only at a b
    simp only [F, a, b]
  have F1 : ∀ x, ip (F x) (F x) = 1 := fun x => (mem_S2 _).1 (μ _).2
  obtain ⟨H, hH, pH, hHF⟩ := moll cF pF F1
  have H0 : ∀ x, ip (H x) (H x) ≠ 0 := fun x =>
    (ip_pos_of (a := F x) (by rw [ip_comm]; exact hHF x)).ne'
  have rel := av_rel hH H0 pH
  have nz : ∀ i j : Fin 4, i ≠ j → (∀ x, F (pr i j x) = rh (N (x i) (x j)) • N (x i) (x j)) →
      av (w H i j) ≠ 0 := by
    intro i j hij hF
    rw [shrink hH H0 pH hij, cmp (A := fun x => H (pr i j x)) (hH.comp (pr_contDiff i j)) (N_cd i j) ?_ hij
      (pr_per pH i j i (Or.inl rfl)) (pr_per pH i j j (Or.inr rfl)) (N_per i j i) (N_per i j j),
      cmp (N_cd i j) (sk_cd i j) (fun x => N_sk _ _) hij (N_per i j i) (N_per i j j)
      (sk_per i j i) (sk_per i j j)]
    · exact av_sk hij
    · intro x
      have := hHF (pr i j x)
      rw [hF] at this
      have e : ip (H (pr i j x)) (rh (N (x i) (x j)) • N (x i) (x j))
          = rh (N (x i) (x j)) * ip (H (pr i j x)) (N (x i) (x j)) := by
        simp only [ip, Pi.smul_apply, smul_eq_mul]; ring
      rw [e] at this
      exact pos_of_mul_pos_right this (inv_nonneg.2 (Real.sqrt_nonneg _))
  have ze : ∀ i j : Fin 4, i ≠ j → (∀ x, F (pr i j x) = WithLp.ofLp (q (0,0)).1) →
      av (w H i j) = 0 := by
    intro i j hij hF
    rw [shrink hH H0 pH hij, cmp (A := fun x => H (pr i j x)) (hH.comp (pr_contDiff i j))
      (contDiff_const (c := WithLp.ofLp (q (0,0)).1)) ?_ hij
      (pr_per pH i j i (Or.inl rfl)) (pr_per pH i j j (Or.inr rfl)) (fun _ => rfl) (fun _ => rfl)]
    · have : ∀ x, w (fun _ : E4 => (WithLp.ofLp (q (0,0)).1 : V3)) i j x = 0 := by
        intro x; simp [w, pd, det3]
      simp [av, this]
    · intro x
      have := hHF (pr i j x)
      rwa [hF] at this
  have a01 := nz 0 1 (by decide) (by intro x; simp [F, pr, h1]; rfl)
  have a23 := nz 2 3 (by decide) (by intro x; simp [F, pr, h2]; rfl)
  have a02 := ze 0 2 (by decide) (by intro x; simp [F, pr, (q_axis _).1, h1])
  have a03 := ze 0 3 (by decide) (by intro x; simp [F, pr, (q_axis _).1, (q_axis _).2, h1])
  rw [a02, a03] at rel
  simp at rel
  exact rel.elim a01 a23

def cg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : X ≃ₜ Y) : C(X, X) ≃ₜ C(Y, Y) where
  toFun f := ((g : C(X, Y)).comp f).comp (g.symm : C(Y, X))
  invFun f := ((g.symm : C(Y, X)).comp f).comp (g : C(X, Y))
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  continuous_toFun := (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_postcomp _)
  continuous_invFun := (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_postcomp _)

lemma final (h : C(S2, S2) ≃ₜ C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) : False := by
  obtain ⟨g⟩ := quat
  have : CompactSpace (Metric.sphere (0 : Quaternion ℝ) 1) := g.compactSpace
  obtain ⟨μ, a, b, c⟩ := mal (h.trans (cg g)) (q (0,0))
  exact noH μ a b c
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_8729.main) := by
  intro h
  obtain ⟨e⟩ := h 2 3 (by norm_num) (by norm_num)
  exact OMA.final e
