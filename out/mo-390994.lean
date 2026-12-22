import OMAStatements.S_mo_390994
import Mathlib
-- ID: mo-390994
-- UTC: 2026-12-22T07:13:22.043Z
-- SHA: b8355c87f683f5f52bde20dde1fd190731f0e5d3
-- Model: GPT-6
open OMA.S_mo_390994 MvPolynomial
open Filter Topology
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390994.main) := by
  classical
  intro H
  obtain ⟨A, _, P, hP, h⟩ := H ℂ 4 3 (by decide) (by decide)
  let V := Fin 4 × Fin 3
  let D (x : Fin 3 → ℂ) : MvPolynomial (Fin 4 × Fin 3) ℂ :=
    (Matrix.of fun p q : Fin 4 =>
      ∑ j : Fin 3, (∑ i : Fin 4, X (i,j) * C (A i p q)) * C (x j)).det
  have hd (x : Fin 3 → ℂ) (G : Matrix (Fin 4) (Fin 3) ℂ) :
      eval (fun t => G t.1 t.2) (D x) =
      eval x (pencilDetPoly (restrictPencil A G)) := by
    unfold D pencilDetPoly
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext p q
    simp [restrictPencil, Matrix.sum_apply]
  have dep (x : Fin 13 → Fin 3 → ℂ) :
      ∃ Q : MvPolynomial (Fin 13) ℂ, Q ≠ 0 ∧
        ∀ G : Matrix (Fin 4) (Fin 3) ℂ,
          eval (fun i => eval (x i) (pencilDetPoly (restrictPencil A G))) Q = 0 := by
    have hn : ¬ AlgebraicIndependent ℂ (fun i => D (x i)) := by
      intro hi
      have hh := hi.cardinalMk_le_trdeg
      rw [MvPolynomial.trdeg_of_isDomain] at hh
      norm_num [Cardinal.mk_fintype] at hh
    unfold AlgebraicIndependent Function.Injective at hn
    push Not at hn
    obtain ⟨p,q,hpq,hne⟩ := hn
    refine ⟨p-q, sub_ne_zero.mpr hne, fun G => ?_⟩
    have he : (eval (fun t : Fin 4 × Fin 3 => G t.1 t.2)).comp
        (aeval (fun i => D (x i))).toRingHom =
        eval (fun i => eval (x i) (pencilDetPoly (restrictPencil A G))) := by
      ext i
      · simp
      · simp [hd]
    rw [← he, RingHom.comp_apply]
    change eval _ (aeval _ (p-q)) = _
    rw [map_sub, hpq, sub_self, map_zero]
  let M := Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  let L (B : M) (x : Fin 3 → ℂ) := ∑ j, x j • B j
  let f (B : M) (x : Fin 3 → ℂ) :=
    ((Polynomial.X : Polynomial ℂ) • (B 0).map Polynomial.C +
      (L B x).map Polynomial.C).det
  have val (B : M) (x : Fin 3 → ℂ) : eval x (pencilDetPoly B) = (L B x).det := by
    unfold pencilDetPoly
    rw [RingHom.map_det]
    congr 1
    ext p q
    simp [L, Matrix.sum_apply, mul_comm]
  have line (B : M) (x : Fin 3 → ℂ) (t : ℂ) :
      Polynomial.eval t (f B x) = eval (x + Pi.single 0 t) (pencilDetPoly B) := by
    rw [val, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext p q
    simp [L, Matrix.sum_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
      ite_mul, Finset.sum_ite_eq, add_comm]
    rw [Polynomial.eval_finsetSum]
    simp [mul_comm]
  have bound (B : M) (x : Fin 3 → ℂ) : (f B x).natDegree ≤ 4 := by
    simpa using Polynomial.natDegree_det_X_add_C_le (B 0) (L B x)
  have coeff (B : M) (x : Fin 3 → ℂ) : (f B x).coeff 4 = (B 0).det := by
    simpa using Polynomial.coeff_det_X_add_C_card (B 0) (L B x)
  have transfer (B : M) (hb : (B 0).det ≠ 0)
      (hp : eval (fun t => B t.1 t.2.1 t.2.2) P ≠ 0) :
      ∃ G : Matrix (Fin 4) (Fin 3) ℂ, ∀ x : Fin 3 → ℂ, x 1 ≠ 0 →
        (f B x).Separable →
        eval x (pencilDetPoly B) = eval x (pencilDetPoly (restrictPencil A G)) := by
    let e : Fin 3 → ℂ := Pi.single 0 1
    have he (U : M) : eval e (pencilDetPoly U) = (U 0).det := by
      rw [val]
      simp [L, e, Pi.single_apply, ite_smul]
    obtain ⟨G, _, hg⟩ := h B hp (by
      intro hz
      apply hb
      rw [← he, hz, map_zero])
    have hn : ((restrictPencil A G) 0).det ≠ 0 := by
      rw [← he, ne_eq, ← hg e (by simp [e]), he]
      exact hb
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq
      ((B 0).det / ((restrictPencil A G) 0).det) (n := 4) (by decide)
    have scale (j) : restrictPencil A (c • G) j = c • restrictPencil A G j := by
      simp [restrictPencil, Finset.smul_sum, mul_smul]
    let U := restrictPencil A (c • G)
    have hu : (U 0).det = (B 0).det := by
      unfold U
      rw [scale, Matrix.det_smul, Fintype.card_fin, hc, div_mul_cancel₀ _ hn]
    refine ⟨c • G, fun x hx hs => ?_⟩
    have hdg : (f B x).natDegree = 4 :=
      le_antisymm (bound B x) (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff]))
    have hf : f B x ≠ 0 := by intro hz; simp [hz] at hdg
    have hu' : f U x ≠ 0 := by
      intro hz
      apply hb
      rw [← hu, ← coeff U x, hz, Polynomial.coeff_zero]
    have dvd : f B x ∣ f U x := by
      apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hf
      apply (Multiset.le_iff_subset (Polynomial.nodup_roots hs)).mpr
      intro t ht
      rw [Polynomial.mem_roots hu', Polynomial.IsRoot, line]
      rw [Polynomial.mem_roots hf, Polynomial.IsRoot, line] at ht
      have nz : x + Pi.single 0 t ≠ 0 := by
        intro hz
        exact hx (by simpa [Pi.single_apply] using congrFun hz 1)
      rw [val] at ht ⊢
      have ht' := (hg _ nz).mp ((val B _).trans ht)
      rw [val] at ht'
      have eqL : L U (x + Pi.single 0 t) = c • L (restrictPencil A G) (x + Pi.single 0 t) := by
        simp [U, L, scale, Finset.smul_sum, smul_comm c]
      rw [eqL, Matrix.det_smul, ht', mul_zero]
    have eq : f U x = f B x := by
      obtain ⟨q,hq⟩ := dvd
      have qn : q ≠ 0 := by intro hz; simp [hq, hz] at hu'
      have b := bound U x
      rw [hq, Polynomial.natDegree_mul hf qn, hdg] at b
      have qC := Polynomial.eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
      rw [qC] at hq
      have hh := coeff U x
      rw [hu, hq, Polynomial.coeff_mul_C, coeff] at hh
      have h1 := mul_left_cancel₀ hb (hh.trans (mul_one _).symm)
      rw [hq, h1, map_one, mul_one]
    have hh := congrArg (Polynomial.eval (0 : ℂ)) eq.symm
    simpa [line, U] using hh
  let W := Fin 3 × Fin 4 × Fin 4
  let R := MvPolynomial W ℂ
  let Y : Fin 3 → Matrix (Fin 4) (Fin 4) R :=
    fun i => Matrix.of fun p q => X (i,p,q)
  let ev (B : M) := eval (fun t : W => B t.1 t.2.1 t.2.2)
  let T (x : Fin 3 → ℂ) := ∑ j, (C (x j) : R) • Y j
  let F (x : Fin 3 → ℂ) :=
    ((Polynomial.X : Polynomial R) • (Y 0).map Polynomial.C +
      (T x).map Polynomial.C).det
  have E (B : M) (x : Fin 3 → ℂ) : (F x).map (ev B) = f B x := by
    change Polynomial.mapRingHom (ev B) _ = _
    unfold F f
    rw [RingHom.map_det]
    congr 1
    ext p q
    simp [T, Y, ev, L, Matrix.sum_apply]
    simp [Polynomial.coeff_C, apply_ite]
    split <;> grind
  let res (x : Fin 3 → ℂ) := Polynomial.resultant (F x) (F x).derivative 4 3
  have sep (B : M) (x : Fin 3 → ℂ) (hb : (B 0).det ≠ 0) :
      ev B (res x) ≠ 0 ↔ (f B x).Separable := by
    have hdg : (f B x).natDegree = 4 :=
      le_antisymm (bound B x) (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff]))
    have hf : f B x ≠ 0 := by intro hz; simp [hz] at hdg
    unfold res
    rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, E,
      show 3 = (f B x).derivative.natDegree by rw [Polynomial.natDegree_derivative, hdg],
      ← hdg, ne_eq, Polynomial.resultant_eq_zero_iff]
    simp [hf, Polynomial.Separable]
  let Z : M := ![1, Matrix.diagonal (fun i : Fin 4 => -(i.val : ℂ)), 0]
  have z0 : (Z 0).det ≠ 0 := by simp [Z]
  have zsep (x : Fin 3 → ℂ) (hx : x 1 = 1) : res x ≠ 0 := by
    apply mt (congrArg (ev Z)) 
    rw [map_zero]
    apply (sep Z x z0).mpr
    have zz : f Z x = ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((i.val : ℂ) - x 0)) := by
      unfold f
      rw [← Matrix.det_diagonal]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Z, L, Fin.sum_univ_succ, hx, Matrix.diagonal_apply]
        ring
      · simp [Z, L, Fin.sum_univ_succ, hx, Matrix.diagonal_apply, hij, Matrix.one_apply]
    rw [zz, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij
    exact Fin.ext (by exact_mod_cast sub_left_inj.mp hij)
  let a : Fin 13 → ℂ := ![0,1,2,3,0,1,2,3,0,1,2,0,1]
  let b : Fin 13 → ℂ := ![0,0,0,0,1,1,1,1,2,2,2,3,3]
  let x (i : Fin 13) : Fin 3 → ℂ := ![a i, 1, b i]
  obtain ⟨Q,hQ,hG⟩ := dep x
  let J := aeval (fun i => (T (x i)).det) Q
  have detE (B : M) : ev B (Y 0).det = (B 0).det := by
    rw [RingHom.map_det]; congr 1; ext; simp [ev,Y]
  have JE (B : M) : ev B J = eval (fun i => eval (x i) (pencilDetPoly B)) Q := by
    have hh : (ev B).comp (aeval (fun i => (T (x i)).det)).toRingHom =
        eval (fun i => eval (x i) (pencilDetPoly B)) := by
      ext i
      · simp [ev]
        change ev B (C i) = i
        simp [ev]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          aeval_X, eval_X, val, RingHom.map_det]
        congr 1
        ext p q
        simp [T, Y, ev, L, Matrix.sum_apply]
    exact DFunLike.congr_fun hh Q
  have jz : J = 0 := by
    have hn : (Y 0).det ≠ 0 := by
      intro hz; apply z0; rw [← detE, hz, map_zero]
    have hn' : (∏ i, res (x i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zsep _ rfl
    apply (mul_eq_zero.mp (show (P * (Y 0).det * ∏ i, res (x i)) * J = 0 from ?_)).resolve_left
      (mul_ne_zero (mul_ne_zero hP hn) hn')
    apply MvPolynomial.funext
    intro w
    let B : M := fun i => Matrix.of fun p q => w (i,p,q)
    change ev B _ = ev B _
    rw [map_zero, map_mul, map_mul, map_mul, detE, map_prod]
    by_cases hp : ev B P = 0
    · simp [hp]
    by_cases hb : (B 0).det = 0
    · simp [hb]
    by_cases hs : (∏ i, ev B (res (x i))) = 0
    · simp [hs]
    obtain ⟨G,hg⟩ := transfer B hb hp
    have eq (i) := hg (x i) (by simp [x]) ((sep _ _ hb).mp
      (Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)))
    rw [JE, show (fun i => eval (x i) (pencilDetPoly B)) = _ from _root_.funext eq, hG, mul_zero]
  let U := Fin 13 → ℂ
  let family (u : U) : M :=
    ![1, Matrix.diagonal ![u 0,u 1 - 1,u 2 - 2,u 3 - 3],
      !![u 4,1,0,0;u 8,u 5,1,0;u 11,u 9,u 6,1;0,u 12,u 10,u 7]]
  let g (u : U) (s t : ℂ) :=
    ((s + u 0 + t*u 4) * ((s + (u 1 - 1) + t*u 5) * (s + (u 2 - 2) + t*u 6) * (s + (u 3 - 3) + t*u 7) -
    (s + (u 1 - 1) + t*u 5) * t * (t*u 10) - t * (t*u 9) * (s + (u 3 - 3) + t*u 7) + t*t*(t*u 12)) -
    t * ((t*u 8) * (s + (u 2 - 2) + t*u 6) * (s + (u 3 - 3) + t*u 7) - (t*u 8)*t*(t*u 10) -
    t*(t*u 11)*(s + (u 3 - 3) + t*u 7)))
  let Φ : U → U := fun u i => g u (a i) (b i)
  have zero (u : U) : eval (Φ u) Q = 0 := by
    have eq : Φ u = fun i => eval (x i) (pencilDetPoly (family u)) := by
      funext i
      rw [val, Matrix.det_succ_row_zero]
      simp [Φ,g,L,x,family,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Fin.succAbove, Fin.insertNth]
      <;> ring
    rw [eq, ← JE, jz, map_zero]
  have smooth : ContDiffAt ℂ 1 Φ 0 := by
    unfold Φ g
    fun_prop
  have strict := smooth.hasStrictFDerivAt (by decide)
  let d (v : U) (s t : ℂ) :=
    (v 0+t*v 4)*(s-1)*(s-2)*(s-3) + s*(v 1+t*v 5)*(s-2)*(s-3) +
    s*(s-1)*(v 2+t*v 6)*(s-3) + s*(s-1)*(s-2)*(v 3+t*v 7) -
    t^2*(v 8*(s-2)*(s-3) + s*v 9*(s-3) + s*(s-1)*v 10) +
    t^3*(v 11*(s-3) + s*v 12)
  have diff (v : U) (s t : ℂ) :
      HasDerivAt (fun z : ℂ => g (z • v) s t) (d v s t) 0 := by
    have cs := hasDerivAt_const (0 : ℂ) s
    have ct := hasDerivAt_const (0 : ℂ) t
    have dv (i : Fin 13) := (hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_const (0 : ℂ) (v i))
    have d0 := (cs.add (dv 0)).add (ct.mul (dv 4))
    have d1 := (cs.add ((dv 1).sub (hasDerivAt_const (0 : ℂ) (1 : ℂ)))).add (ct.mul (dv 5))
    have d2 := (cs.add ((dv 2).sub (hasDerivAt_const (0 : ℂ) (2 : ℂ)))).add (ct.mul (dv 6))
    have d3 := (cs.add ((dv 3).sub (hasDerivAt_const (0 : ℂ) (3 : ℂ)))).add (ct.mul (dv 7))
    have r (i : Fin 13) := ct.mul (dv i)
    have H1 := ((((d1.mul d2).mul d3).sub ((d1.mul ct).mul (r 10))).sub
      ((ct.mul (r 9)).mul d3)).add ((ct.mul ct).mul (r 12))
    have H2 := ((((r 8).mul d2).mul d3).sub (((r 8).mul ct).mul (r 10))).sub
      ((ct.mul (r 11)).mul d3)
    convert (d0.mul H1).sub (ct.mul H2) using 1
    all_goals first | rfl | (dsimp [d]; ring)
  have inj : Function.Injective (fderiv ℂ Φ 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv' : HasDerivAt (fun z : ℂ => z • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
    have eq := strict.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv' (by simp)
    rw [hv] at eq
    have hi (i : Fin 13) : d v (a i) (b i) = 0 :=
      (diff v _ _).unique (hasDerivAt_pi.mp eq i)
    have h0 : d v 0 0 = 0 := hi 0
    have h1 : d v 1 0 = 0 := hi 1
    have h2 : d v 2 0 = 0 := hi 2
    have h3 : d v 3 0 = 0 := hi 3
    have h4 : d v 0 1 = 0 := hi 4
    have h5 : d v 1 1 = 0 := hi 5
    have h6 : d v 2 1 = 0 := hi 6
    have h7 : d v 3 1 = 0 := hi 7
    have h8 : d v 0 2 = 0 := hi 8
    have h9 : d v 1 2 = 0 := hi 9
    have h10 : d v 2 2 = 0 := hi 10
    have h11 : d v 0 3 = 0 := hi 11
    have h12 : d v 1 3 = 0 := hi 12
    dsimp only [d] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    funext j
    change v j = 0
    fin_cases j
    · change v 0 = 0
      linear_combination (-36/216) * h0
    · change v 1 = 0
      linear_combination (108/216) * h1
    · change v 2 = 0
      linear_combination (-108/216) * h2
    · change v 3 = 0
      linear_combination (36/216) * h3
    · change v 4 = 0
      linear_combination (66/216) * h0 + (-108/216) * h4 + (54/216) * h8 + (-12/216) * h11
    · change v 5 = 0
      linear_combination (-198/216) * h1 + (324/216) * h5 + (-162/216) * h9 + (36/216) * h12
    · change v 6 = 0
      linear_combination (-36/216) * h0 + (72/216) * h1 + (162/216) * h2 + (108/216) * h4 + (-216/216) * h5 + (-216/216) * h6 + (-108/216) * h8 + (216/216) * h9 + (54/216) * h10 + (36/216) * h11 + (-72/216) * h12
    · change v 7 = 0
      linear_combination (6/216) * h0 + (18/216) * h1 + (-54/216) * h2 + (-36/216) * h3 + (-36/216) * h4 + (108/216) * h6 + (36/216) * h7 + (54/216) * h8 + (-54/216) * h9 + (-54/216) * h10 + (-24/216) * h11 + (36/216) * h12
    · change v 8 = 0
      linear_combination (-36/216) * h0 + (90/216) * h4 + (-72/216) * h8 + (18/216) * h11
    · change v 9 = 0
      linear_combination (-36/216) * h0 + (108/216) * h1 + (90/216) * h4 + (-270/216) * h5 + (-72/216) * h8 + (216/216) * h9 + (18/216) * h11 + (-54/216) * h12
    · change v 10 = 0
      linear_combination (18/216) * h0 + (-54/216) * h2 + (-72/216) * h4 + (54/216) * h5 + (108/216) * h6 + (90/216) * h8 + (-108/216) * h9 + (-54/216) * h10 + (-36/216) * h11 + (54/216) * h12
    · change v 11 = 0
      linear_combination (12/216) * h0 + (-36/216) * h4 + (36/216) * h8 + (-12/216) * h11
    · change v 12 = 0
      linear_combination (24/216) * h0 + (-36/216) * h1 + (-72/216) * h4 + (108/216) * h5 + (72/216) * h8 + (-108/216) * h9 + (-24/216) * h11 + (36/216) * h12
  have sur : (fderiv ℂ Φ 0).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective inj)
  have hr : Set.range Φ ∈ 𝓝 (Φ 0) := by
    rw [← strict.map_nhds_eq_of_surj sur]
    exact Filter.range_mem_map
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hr
  apply hQ
  apply MvPolynomial.funext_set (fun i => Metric.ball (Φ 0 i) ε)
    (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hε))
  intro y hy
  obtain ⟨u,rfl⟩ := he (show y ∈ Metric.ball (Φ 0) ε from
    (dist_pi_lt_iff hε).mpr fun i => hy i (Set.mem_univ _))
  rw [zero, map_zero]
