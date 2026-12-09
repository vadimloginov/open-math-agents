import OMAStatements.S_mo_307352
import Mathlib

-- Problem: mo-307352
-- Upstream: https://mathoverflow.net/questions/307352
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux307352

open OMA.S_mo_307352

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem hdet (g : SL) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

theorem hN (g : SL) : 0 < g.1 0 0 ^ 2 + g.1 1 0 ^ 2 := by
  by_contra h
  have ha : g.1 0 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0)]
  have hc : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0)]
  have := hdet g
  rw [ha, hc] at this
  simp at this

/-- log of the norm of the first column -/
noncomputable def ell (g : SL) : ℝ := Real.log (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) / 2

noncomputable def w (g : SL) : ℝ := Real.exp (-(ell g))

theorem hw (g : SL) : w g ^ 2 * (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) = 1 := by
  unfold w ell
  rw [← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * (-(Real.log (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) / 2))
      = -Real.log (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) := by push_cast; ring
  rw [this, Real.exp_neg, Real.exp_log (hN g)]
  exact inv_mul_cancel₀ (hN g).ne'

theorem hwexp (g : SL) : w g * Real.exp (ell g) = 1 := by
  unfold w
  rw [← Real.exp_add]; simp

theorem cont_ent (i j : Fin 2) : Continuous fun g : SL => g.1 i j :=
  (continuous_subtype_val).matrix_elem i j

theorem cont_ell : Continuous ell := by
  unfold ell
  refine Continuous.div_const (Continuous.log ?_ fun g => (hN g).ne') 2
  exact ((cont_ent 0 0).pow 2).add ((cont_ent 1 0).pow 2)

theorem cont_w : Continuous w := by
  unfold w
  exact Real.continuous_exp.comp cont_ell.neg

noncomputable def r (g : SL) : Circle :=
  ⟨((g.1 0 0 : ℝ) + (g.1 1 0 : ℝ) * Complex.I) * (w g : ℝ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    have h : Complex.normSq (((g.1 0 0 : ℝ) + (g.1 1 0 : ℝ) * Complex.I) * (w g : ℝ)) = 1 := by
      rw [Complex.normSq_apply]
      simp
      linear_combination hw g
    rw [Complex.normSq_eq_norm_sq] at h
    have h0 := norm_nonneg (((g.1 0 0 : ℝ) + (g.1 1 0 : ℝ) * Complex.I) * (w g : ℝ))
    nlinarith⟩

theorem r_coe (g : SL) :
    ((r g : Circle) : ℂ) = ((g.1 0 0 : ℝ) + (g.1 1 0 : ℝ) * Complex.I) * (w g : ℝ) := rfl

theorem cont_r : Continuous r := by
  refine Continuous.subtype_mk ?_ _
  have h1 := cont_ent 0 0
  have h2 := cont_ent 1 0
  have h3 := cont_w
  fun_prop

theorem cont_rot : Continuous rot := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h2 : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

noncomputable def Hmat (s : ℝ) (g : SL) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g.1 0 0 * w g * Real.exp (s * ell g),
     g.1 0 0 * w g * (s * ((g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) * w g))
       - g.1 1 0 * w g * Real.exp (-(s * ell g));
     g.1 1 0 * w g * Real.exp (s * ell g),
     g.1 1 0 * w g * (s * ((g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) * w g))
       + g.1 0 0 * w g * Real.exp (-(s * ell g))]

noncomputable def H (s : ℝ) (g : SL) : SL :=
  ⟨Hmat s g, by
    unfold Hmat
    rw [Matrix.det_fin_two_of]
    have hE : Real.exp (s * ell g) * Real.exp (-(s * ell g)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (Real.exp (s * ell g) * Real.exp (-(s * ell g))) * hw g + hE⟩

theorem cont_H : Continuous fun p : unitInterval × SL => H (p.1 : ℝ) p.2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  have h1 : ∀ i j, Continuous fun p : unitInterval × SL => p.2.1 i j :=
    fun i j => (cont_ent i j).comp continuous_snd
  have h3 : Continuous fun p : unitInterval × SL => w p.2 := cont_w.comp continuous_snd
  have h4 : Continuous fun p : unitInterval × SL => ell p.2 := cont_ell.comp continuous_snd
  have h5 : Continuous fun p : unitInterval × SL => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have a00 := h1 0 0
  have a01 := h1 0 1
  have a10 := h1 1 0
  have a11 := h1 1 1
  fin_cases i <;> fin_cases j <;> simp [Hmat] <;> fun_prop

theorem H_zero (g : SL) : H 0 g = rot (r g) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Hmat, rot, r_coe]

theorem H_one (g : SL) : H 1 g = g := by
  apply Subtype.ext
  have hw2 := hw g
  have hd := hdet g
  have he := hwexp g
  have hw' : Real.exp (-(ell g)) = w g := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Hmat, hw']
  · linear_combination (g.1 0 0) * he
  · linear_combination (g.1 0 1) * hw2 + (w g ^ 2 * g.1 1 0) * hd
  · linear_combination (g.1 1 0) * he
  · linear_combination (g.1 1 1) * hw2 - (w g ^ 2 * g.1 0 0) * hd

theorem r_rot (z : Circle) : r (rot z) = z := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  have hw1 : w (rot z) = 1 := by
    have : ell (rot z) = 0 := by
      unfold ell
      have : (rot z).1 0 0 ^ 2 + (rot z).1 1 0 ^ 2 = 1 := by
        simp [rot]; linear_combination h
      rw [this]; simp
    unfold w; rw [this]; simp
  apply Circle.ext
  rw [r_coe, hw1]
  simp [rot, Complex.re_add_im]

theorem rot_mul (z v : Circle) : rot (z * v) = rot z * rot v := by
  apply Subtype.ext
  show (rot (z * v)).1 = (rot z).1 * (rot v).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA.Aux307352

theorem OMA.solution : type_of% @OMA.S_mo_307352.main := by
  refine ⟨OMA.Aux307352.rot_mul, ?_⟩
  refine ⟨⟨⟨OMA.S_mo_307352.rot, OMA.Aux307352.cont_rot⟩,
    ⟨OMA.Aux307352.r, OMA.Aux307352.cont_r⟩, ?_, ?_⟩, fun z => rfl⟩
  · have : (ContinuousMap.comp ⟨OMA.Aux307352.r, OMA.Aux307352.cont_r⟩
        ⟨OMA.S_mo_307352.rot, OMA.Aux307352.cont_rot⟩) = ContinuousMap.id Circle := by
      ext z
      simp [OMA.Aux307352.r_rot]
    rw [this]
  · refine ⟨⟨⟨fun p => OMA.Aux307352.H (p.1 : ℝ) p.2, OMA.Aux307352.cont_H⟩, ?_, ?_⟩⟩
    · intro g
      simp [OMA.Aux307352.H_zero]
    · intro g
      simp [OMA.Aux307352.H_one]
