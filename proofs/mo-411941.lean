import OMAStatements.S_mo_411941
import Mathlib

-- Problem: mo-411941
-- Upstream: https://mathoverflow.net/questions/411941
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_411941
open Set MeasureTheory OMA.S_mo_411941

lemma compactB (b : ℝ) : IsCompact (body b) := by
  refine (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_ ?_
  · have cr : Continuous radialSq := by unfold radialSq; fun_prop
    have cc : Continuous (cylinderSq b) := by unfold cylinderSq; fun_prop
    exact (isClosed_le cr continuous_const).inter
      (isClosed_le cc continuous_const)
  · intro p hp
    have h := hp.1
    unfold radialSq at h
    have aux (i : Fin 3) : p i ^ 2 ≤ 1 := by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    exact ⟨fun i => by change -1 ≤ p i; nlinarith [aux i],
      fun i => by change p i ≤ 1; nlinarith [aux i]⟩

lemma inside (b : ℝ) : (interior (body b)).Nonempty := by
  have ho : IsOpen {p : V | radialSq p < 1 ∧ cylinderSq b p < 1} := by
    have cr : Continuous radialSq := by unfold radialSq; fun_prop
    have cc : Continuous (cylinderSq b) := by unfold cylinderSq; fun_prop
    exact (isOpen_lt cr continuous_const).inter
      (isOpen_lt cc continuous_const)
  exact ⟨0, interior_maximal (s := body b) (fun _ h => ⟨h.1.le, h.2.le⟩) ho
    (by norm_num [radialSq, cylinderSq])⟩

lemma convexB (b : ℝ) : Convex ℝ (body b) := by
  intro p hp q hq u v hu hv huv
  have sq (x y : ℝ) : (u*x+v*y)^2 ≤ u*x^2+v*y^2 := by
    have h := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y))
    linear_combination h + (u*x^2 + v*y^2) * huv
  rcases hp with ⟨hp, hp'⟩
  rcases hq with ⟨hq, hq'⟩
  simp only [body, mem_ofPred_eq, radialSq, cylinderSq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at *
  constructor
  · linarith [sq (p 0) (q 0), sq (p 1) (q 1), sq (p 2) (q 2),
      mul_le_mul_of_nonneg_left hp hu, mul_le_mul_of_nonneg_left hq hv]
  · rw [show b*(u*p 1+v*q 1) = u*(b*p 1)+v*(b*q 1) by ring]
    linarith [sq (p 0) (q 0), sq (b*p 1) (b*q 1),
      mul_le_mul_of_nonneg_left hp' hu, mul_le_mul_of_nonneg_left hq' hv]

def flipC (i j : Fin 3) (x : ℝ) := if j = i then -x else x

lemma oddB (b : ℝ) (i : Fin 3) (F : V → ℝ)
    (h : ∀ p : V, F (fun j => flipC i j (p j)) = -F p) :
    (∫ p in body b, F p) = 0 := by
  let r : V → V := fun p j => flipC i j (p j)
  have mp : MeasurePreserving r volume volume := by
    apply volume_preserving_pi (f := flipC i)
    intro j
    by_cases hj : j = i
    · rw [show flipC i j = Neg.neg by funext x; simp [flipC, hj]]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ))
    · rw [show flipC i j = id by funext x; simp [flipC, hj]]
      exact (MeasurePreserving.id (volume : Measure ℝ))
  have inv : Function.Involutive r := by
    intro p
    funext j
    by_cases hj : j = i <;> simp [r, flipC, hj]
  let e : V ≃ᵐ V := ⟨⟨r, r, inv, inv⟩, mp.measurable, mp.measurable⟩
  have pre : r ⁻¹' body b = body b := by
    ext p
    have hs (j : Fin 3) : (r p j)^2 = (p j)^2 := by simp [r, flipC]
    simp only [mem_preimage, body, mem_ofPred_eq, radialSq, cylinderSq, mul_pow, hs]
  have mr := mp.restrict_preimage (compactB b).measurableSet
  rw [pre] at mr
  have eq := mr.integral_comp (show MeasurableEmbedding r from e.measurableEmbedding) F
  change ∀ p, F (r p) = -F p at h
  simp_rw [h, integral_neg] at eq
  linarith

lemma center (b : ℝ) : CenteredPrincipal (body b) := by
  refine ⟨fun i => oddB b i _ ?_, oddB b 1 _ ?_, oddB b 1 _ ?_⟩ <;>
    intro p <;> simp [flipC]

noncomputable def foot (t : ℝ) := vec (Real.sin t) 0 (-Real.cos t)

lemma foot_mem (b t : ℝ) : foot t ∈ body b := by
  simp [body, foot, vec, radialSq, cylinderSq, Real.sin_sq_add_cos_sq]
  exact Real.abs_sin_le_one t

lemma rot (t : ℝ) : rotateY t (foot t) = vec 0 0 (-1) := by
  funext i
  fin_cases i <;> simp [rotateY, foot, vec] <;> nlinarith [Real.sin_sq_add_cos_sq t]

lemma placed (x t : ℝ) : place x t (foot t) = vec x 0 0 := by
  unfold place
  rw [rot]
  funext i
  fin_cases i <;> simp [vec]

lemma touch (b x t : ℝ) (p : V) (hp : p ∈ body b) :
    0 ≤ place x t p 2 ∧ (place x t p 2 = 0 ↔ p = foot t) := by
  have h := hp.1
  unfold radialSq at h
  have hd : (p 0 - Real.sin t)^2 + (p 1)^2 + (p 2 + Real.cos t)^2 ≤
      2 * place x t p 2 := by
    simp [place, rotateY, vec]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h0 := sq_nonneg (p 0 - Real.sin t)
  have h1 := sq_nonneg (p 1)
  have h2 := sq_nonneg (p 2 + Real.cos t)
  refine ⟨by linarith, ?_, ?_⟩
  · intro he
    funext i
    fin_cases i <;> simp [foot, vec] <;> nlinarith
  · rintro rfl
    simp [placed, vec]

lemma still (x : ℝ → ℝ) (t v : ℝ) (dx : HasDerivAt x v t) (i : Fin 3) :
    HasDerivAt (fun s => place (x s) (x s) (foot (x t)) i) 0 t := by
  fin_cases i
  · have d := dx.add ((dx.cos.mul_const (Real.sin (x t))).add
      (dx.sin.mul_const (-Real.cos (x t))))
    convert d using 1 <;> try rfl
    linear_combination v * Real.sin_sq_add_cos_sq (x t)
  · simpa [place, rotateY, foot, vec] using (hasDerivAt_const t (0 : ℝ))
  · have d := (((dx.sin.neg.mul_const (Real.sin (x t))).add
      (dx.cos.mul_const (-Real.cos (x t)))).const_add (1 : ℝ))
    convert d using 1 <;> try rfl
    ring

lemma motion (b g n : ℝ) (hg : 0 < g) (hn : 0 < n) :
    StraightRoll (body b) g n := by
  let m := mass (body b)
  let J := inertiaY (body b)
  have hm : 0 < m := by
    apply ENNReal.toReal_pos _ (compactB b).measure_lt_top.ne
    exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume (inside b))
      (measure_mono interior_subset)).ne'
  have hj : 0 ≤ J := by
    unfold J inertiaY
    exact integral_nonneg (fun _ => by positivity)
  let a := m*g/(m+J)
  have ha : 0 < a := by unfold a; positivity
  let x := fun t : ℝ => a/2*t^2
  let v := fun t : ℝ => a*t
  let f := -(J*a)
  have dx (t : ℝ) : HasDerivAt x (v t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (a/2) using 1 <;> try rfl
    unfold v
    ring
  have dv (t : ℝ) : HasDerivAt v a t := by
    simpa [v] using (hasDerivAt_id' t).const_mul a
  refine ⟨center b, x, x, v, v, fun _ => a, fun _ => a, fun t => foot (x t),
    f, |f|/(m*n), by simp [x], by simp [x], by simp [v], by simp [v], ?_,
    by positivity, ?_, ?_⟩
  · intro s hs t _ hst
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst (show 0 ≤ s from hs) (by decide : 2 ≠ 0))
      (by positivity : 0 < a/2)
  · exact (div_mul_cancel₀ |f| (by positivity : m*n ≠ 0)).ge
  · intro t _
    refine ⟨dx t, dx t, dv t, dv t, ?_, neg_neg (J*a) |>.symm, foot_mem b _,
      rot _, placed _ _, touch b _ _, still x t _ (dx t)⟩
    change m*a = m*g + -(J*a)
    have h : a*(m+J) = m*g := div_mul_cancel₀ _ (by positivity)
    linarith

end OMA.Aux_mo_411941

open OMA.S_mo_411941 OMA.Aux_mo_411941

theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro b hb
  refine ⟨compactB b, convexB b, inside b, ?_, motion b⟩
  refine ⟨vec 0 (1/b) (1/2), ?_, ?_⟩
  · have h : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hb
    have h' : 0 < b := by linarith
    change (0 : ℝ)^2 + (1/b)^2 + (1/2)^2 ≤ 1 ∧ (0 : ℝ)^2 + (b*(1/b))^2 ≤ 1
    rw [mul_one_div_cancel h'.ne']
    constructor
    · nlinarith [show 0 < 1/b by positivity]
    · norm_num
  · intro hp
    have h := hp.2
    change (Real.cos (Real.pi/2)*0 + Real.sin (Real.pi/2)*(1/2))^2 +
      (b*(1/b))^2 ≤ 1 at h
    rw [mul_one_div_cancel (by linarith : b ≠ 0)] at h
    norm_num at h
