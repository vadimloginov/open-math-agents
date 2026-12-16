import OMAStatements.S_mo_495257
import Mathlib

-- Problem: mo-495257
-- Upstream: https://mathoverflow.net/questions/495257
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_495257
open OMA.S_mo_495257 Real MeasureTheory Set
noncomputable section
abbrev I := Fin 4
abbrev X := I → ℝ
def R (a b : I) (x : X) := x a * x a + x b * x b
def e (i : I) : X := Pi.single i 1
def W (a b : I) (x : X) (j : I) :=
  (x a * e j b - x b * e j a) / R a b x
def U := {x : X | R 0 1 x ≠ 0} ∩ {x : X | R 2 3 x ≠ 0}
lemma op : IsOpen U := by
  unfold U R
  exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

lemma dw {a b : I} {x : X} (h : R a b x ≠ 0) (j : I) :
    DifferentiableAt ℝ (fun y => W a b y j) x := by
  unfold W R
  unfold R at h
  fun_prop (disch := assumption)

lemma symW {a b : I} {x : X} (h : R a b x ≠ 0) (i j : I) :
    partialDeriv (fun y => W a b y j) x i = partialDeriv (fun y => W a b y i) x j := by
  have aux (k l : I) : partialDeriv (fun y => W a b y l) x k =
      ((e k a * e l b - e k b * e l a) * R a b x -
      (x a * e l b - x b * e l a) *
      (e k a * x a + x a * e k a + (e k b * x b + x b * e k b))) / R a b x ^ 2 := by
    let p : ℝ → X := fun s => x + s • e k
    have hp : HasDerivAt p (e k) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e k)).const_add x
    have hz : p 0 = x := by simp [p]
    have q := (dw h l).hasFDerivAt
    rw [← hz] at q
    have d := q.comp_hasDerivAt 0 hp
    have u := hasDerivAt_pi.mp hp a
    have v := hasDerivAt_pi.mp hp b
    have r := ((u.mul_const (e l b)).sub (v.mul_const (e l a))).div
      ((u.mul u).add (v.mul v)) (by change R a b (p 0) ≠ 0; rwa [hz])
    have eq := d.unique r
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, hz] at eq
    exact eq
  rw [aux, aux]
  unfold R
  ring

def A (t : ℝ) (x : X) (a b : Fin 2) (i : I) :=
  if a = b then (if a = 0 then t else -t) * W 0 1 x i else W 2 3 x i

lemma smooth (a b : Fin 2) (i : I) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × X => A p.1 p.2 a b i) (univ ×ˢ U) := by
  have hw (c d : I) (h : ∀ x ∈ U, R c d x ≠ 0) :
      ContDiffOn ℝ ⊤ (fun p : ℝ × X => W c d p.2 i) (univ ×ˢ U) := by
    unfold W
    apply ContDiffOn.div
    · fun_prop
    · unfold R
      fun_prop
    · exact fun p hp => h _ hp.2
  unfold A
  by_cases hab : a = b
  · simp only [if_pos hab]
    apply ContDiffOn.mul _ (hw 0 1 fun _ hx => hx.1)
    by_cases ha : a = 0 <;> simp only [ha, if_true, if_false] <;> fun_prop
  · simp only [if_neg hab]
    exact hw 2 3 fun _ hx => hx.2

lemma scale {x : X} {f : X → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : I) :
    partialDeriv (fun y => c * f y) x i = c * partialDeriv f x i := by
  change fderiv ℝ (fun y => c • f y) x (e i) = _
  rw [fderiv_fun_const_smul hf]
  rfl

lemma dA (t : ℝ) {x : X} (hx : x ∈ U) (a b : Fin 2) (i j : I) :
    partialDeriv (fun y => A t y a b j) x i - partialDeriv (fun y => A t y a b i) x j = 0 := by
  apply sub_eq_zero.mpr
  unfold A
  by_cases hab : a = b
  · simp only [if_pos hab]
    rw [scale (dw hx.1 j), scale (dw hx.1 i), symW hx.1 i j]
  · simp only [if_neg hab]
    exact symW hx.2 i j

def B (t : ℝ) (x : X) (i j : I) :=
  2 * t * (W 0 1 x i * W 2 3 x j - W 0 1 x j * W 2 3 x i)

lemma pf (t : ℝ) {x : X} (hx : x ∈ U) (i j : I) :
    pfaffian (n := 2) A t x i j = B t x i j := by
  unfold pfaffian curvature
  rw [dA t hx]
  simp [Fin.sum_univ_two, A, B]
  ring

lemma skew (t : ℝ) (x : X) (hx : x ∈ U) (a b : Fin 2) (i j : I) :
    curvature (n := 2) A t x a b i j = -curvature (n := 2) A t x b a i j := by
  unfold curvature
  simp only [dA t hx, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> norm_num [A] <;> ring

lemma closed (t : ℝ) (x : X) (hx : x ∈ U) (i j k : I) :
    partialDeriv (fun y => pfaffian (n := 2) A t y j k) x i +
    partialDeriv (fun y => pfaffian (n := 2) A t y k i) x j +
    partialDeriv (fun y => pfaffian (n := 2) A t y i j) x k = 0 := by
  have aux (l m n : I) :
      partialDeriv (fun y => pfaffian (n := 2) A t y m n) x l =
      2 * t * ((W 0 1 x m * partialDeriv (fun y => W 2 3 y n) x l +
        W 2 3 x n * partialDeriv (fun y => W 0 1 y m) x l) -
        (W 0 1 x n * partialDeriv (fun y => W 2 3 y m) x l +
        W 2 3 x m * partialDeriv (fun y => W 0 1 y n) x l)) := by
    have eq : (fun y => pfaffian (n := 2) A t y m n) =ᶠ[nhds x] (fun y => B t y m n) :=
      Filter.eventually_of_mem (op.mem_nhds hx) fun _ hy => pf t hy m n
    have u : DifferentiableAt ℝ (fun y => W 0 1 y m * W 2 3 y n) x := (dw hx.1 m).mul (dw hx.2 n)
    have v : DifferentiableAt ℝ (fun y => W 0 1 y n * W 2 3 y m) x := (dw hx.1 n).mul (dw hx.2 m)
    unfold partialDeriv
    rw [eq.fderiv_eq]
    unfold B
    rw [fderiv_fun_mul (differentiableAt_const _) (show DifferentiableAt ℝ (fun y => W 0 1 y m * W 2 3 y n - W 0 1 y n * W 2 3 y m) x from u.sub v), fderiv_fun_sub u v,
        fderiv_fun_mul (dw hx.1 m) (dw hx.2 n), fderiv_fun_mul (dw hx.1 n) (dw hx.2 m)]
    simp
  rw [aux, aux, aux, symW hx.1 i j, symW hx.1 i k, symW hx.1 j k,
    symW hx.2 i j, symW hx.2 i k, symW hx.2 j k]
  ring

def T (p : ℝ × ℝ) : X := ![cos p.1, sin p.1, cos p.2, sin p.2]

lemma T0 (p : ℝ × ℝ) : T p 0 = cos p.1 := rfl
lemma T1 (p : ℝ × ℝ) : T p 1 = sin p.1 := rfl
lemma T2 (p : ℝ × ℝ) : T p 2 = cos p.2 := rfl
lemma T3 (p : ℝ × ℝ) : T p 3 = sin p.2 := rfl

lemma memT (p : ℝ × ℝ) : T p ∈ U := by
  constructor <;> norm_num [R, T0, T1, T2, T3, ← sq, cos_sq_add_sin_sq]

lemma diffT : Differentiable ℝ T := by
  apply differentiable_pi.mpr
  intro i
  change Fin 4 at i
  fin_cases i <;> simp [T]

def V (s : ℝ) (i j : I) := (-sin s) • e i + cos s • e j

lemma tx (x y : ℝ) :
    HasDerivAt (fun s => T (s,y)) (V x 0 1) x := by
  apply hasDerivAt_pi.mpr
  intro i
  change Fin 4 at i
  fin_cases i <;> norm_num [T, V, e, Pi.single_apply, hasDerivAt_cos, hasDerivAt_sin,
    hasDerivAt_const]

lemma ty (x y : ℝ) :
    HasDerivAt (fun s => T (x,s)) (V y 2 3) y := by
  apply hasDerivAt_pi.mpr
  intro i
  change Fin 4 at i
  fin_cases i <;> simp +decide [T, V, e, hasDerivAt_cos, hasDerivAt_sin,
    hasDerivAt_const]

lemma dx {f : ℝ × ℝ → ℝ} {x y z : ℝ} (hf : DifferentiableAt ℝ f (x,y))
    (h : HasDerivAt (fun s => f (s,y)) z x) :
    fderiv ℝ f (x,y) (1,0) = z :=
  (hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).unique h

lemma dy {f : ℝ × ℝ → ℝ} {x y z : ℝ} (hf : DifferentiableAt ℝ f (x,y))
    (h : HasDerivAt (fun s => f (x,s)) z y) :
    fderiv ℝ f (x,y) (0,1) = z :=
  (hf.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).unique h

lemma impossible (f g : ℝ × ℝ → ℝ) (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (hf : ∀ y, f (2 * π,y) = f (0,y)) (hg : ∀ x, g (x,2 * π) = g (x,0))
    (h : ∀ p, fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1) = 2) : False := by
  have hi : IntegrableOn (fun p => fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1))
      (uIcc 0 (2 * π) ×ˢ uIcc 0 (2 * π)) := by
    simp only [h]
    exact continuousOn_const.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have he := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g)
    0 0 (2 * π) (2 * π) df.continuous.continuousOn dg.continuous.continuousOn
    (fun p _ => (df p).hasFDerivAt) (fun p _ => (dg p).hasFDerivAt) hi
  simp [h, hf, hg, intervalIntegral.integral_const, Real.pi_ne_zero] at he

def F (η : X → I → ℝ) (p : ℝ × ℝ) :=
  η (T p) 3 * cos p.2 - η (T p) 2 * sin p.2
def G (η : X → I → ℝ) (p : ℝ × ℝ) :=
  η (T p) 0 * sin p.1 - η (T p) 1 * cos p.1

lemma contra (η : X → I → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ⊤ (fun x => η x i) U)
    (he : ∀ x ∈ U, ∀ i j, partialDeriv (fun y => η y j) x i -
      partialDeriv (fun y => η y i) x j =
      pfaffian (n := 2) A 1 x i j - pfaffian (n := 2) A 0 x i j) : False := by
  have d (p : ℝ × ℝ) (i : I) : DifferentiableAt ℝ (fun x => η x i) (T p) :=
    ((hd i).differentiableOn (by simp) _ (memT p)).differentiableAt (op.mem_nhds (memT p))
  have dd (i : I) : Differentiable ℝ (fun p => η (T p) i) :=
    fun p => (d p i).comp p (diffT p)
  have df : Differentiable ℝ (F η) :=
    ((dd 3).mul differentiable_snd.cos).sub ((dd 2).mul differentiable_snd.sin)
  have dg : Differentiable ℝ (G η) :=
    ((dd 0).mul differentiable_fst.sin).sub ((dd 1).mul differentiable_fst.cos)
  apply impossible _ _ df dg
  · intro y
    simp [F, T]
  · intro x
    simp [G, T]
  rintro ⟨x,y⟩
  have u (i : I) := (d (x,y) i).hasFDerivAt.comp_hasDerivAt x (tx x y)
  have v (i : I) := (d (x,y) i).hasFDerivAt.comp_hasDerivAt y (ty x y)
  rw [dx (df (x,y)) (((u 3).mul_const (cos y)).sub ((u 2).mul_const (sin y))),
      dy (dg (x,y)) (((v 0).mul_const (sin x)).sub ((v 1).mul_const (cos x)))]
  have h (i j : I) := he (T (x,y)) (memT _) i j
  have a := h 0 2
  have b := h 0 3
  have c := h 1 2
  have d' := h 1 3
  simp only [pf _ (memT _), B, W, R, e, Pi.single_apply, partialDeriv] at a b c d'
  simp +decide [T0, T1, T2, T3, ← sq, cos_sq_add_sin_sq] at a b c d'
  simp only [V, map_add, map_smul, smul_eq_mul, e]
  linear_combination sin x * sin y * a - sin x * cos y * b - cos x * sin y * c +
    cos x * cos y * d' + 2 * (sin y ^ 2 + cos y ^ 2) * sin_sq_add_cos_sq x +
    2 * sin_sq_add_cos_sq y

end
end OMA.Aux_mo_495257

open OMA.Aux_mo_495257

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495257.main) := by
  intro h
  obtain ⟨η, hd, he⟩ := h 2 (by decide) U op A smooth skew closed 0 1
  exact contra η hd he
