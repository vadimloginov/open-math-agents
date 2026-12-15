import OMAStatements.S_mo_449916
import Mathlib

-- Problem: mo-449916
-- Upstream: https://mathoverflow.net/questions/449916
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped ContDiff


namespace OMA.Aux_mo_449916
open OMA.S_mo_449916 Complex
open scoped ContDiff Topology
noncomputable section
abbrev E := Chart 1
def A (i : Fin 2) : Numerator 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
    (ContinuousLinearMap.proj i)
lemma Aa (i : Fin 2) (v : Fin 1 → E) : A i v = v 0 i := rfl
def W (t : ℂ) (x : E) := x 0 * (1 + t * x 1)
def D (t : ℂ) (x v : E) := x 0 * (t * v 1) + (1 + t * x 1) * v 0
def R (i : Fin 2) (t : ℂ) (x : E) : Numerator 1 :=
  conjCLE (x i) • ((x 0 * t) • A 1 + (1 + t * x 1) • A 0)
lemma Ra (i : Fin 2) (t : ℂ) (x : E) (v : Fin 1 → E) :
    R i t x v = conjCLE (x i) * D t x (v 0) := by
  simp [R, Aa, D, mul_assoc, mul_add]
lemma Rs (i : Fin 2) (t : ℂ) : ContDiff ℝ ∞ (R i t) := by
  unfold R
  fun_prop
lemma Wa (t : ℂ) (x v : E) : fderiv ℂ (W t) x v = D t x v := by
  have h := (hasFDerivAt_apply (𝕜 := ℂ) 0 x).mul
    (((hasFDerivAt_apply (𝕜 := ℂ) 1 x).const_mul t).const_add 1)
  unfold W
  rw [show fderiv ℂ (fun y : E => y 0 * (1 + t * y 1)) x = _ from h.fderiv]
  simp [D]
lemma Da (i : Fin 2) (t : ℂ) (x u v : E) :
    fderiv ℝ (fun y => conjCLE (y i) * D t y v) x u =
    conjCLE (x i) * (t * v 1 * u 0 + v 0 * (t * u 1)) + D t x v * conjCLE (u i) := by
  have h := (conjCLE.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) i x)).mul
    (((hasFDerivAt_apply (𝕜 := ℝ) 0 x).mul_const (t * v 1)).add
      ((((hasFDerivAt_apply (𝕜 := ℝ) 1 x).const_mul t).const_add 1).mul_const (v 0)))
  rw [show fderiv ℝ (fun y => conjCLE (y i) * D t y v) x = _ from h.fderiv]
  simp [D, mul_add]
lemma extR (i : Fin 2) (t : ℂ) (x : E) (v : Fin 2 → E) :
    extDeriv (R i t) x v =
      D t x (v 1) * conjCLE (v 0 i) - D t x (v 0) * conjCLE (v 1 i) := by
  rw [extDeriv_apply ((Rs i t).differentiable (by simp) x), Fin.sum_univ_two]
  simp only [Ra, Da]
  simp [Fin.removeNth, Fin.succAbove, D]
  ring
def U : Set E := {x | 1 + x 1 ≠ 0}
def F : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
lemma Fa (x : E) : affineValue F x = x 0 := by
  simp [affineValue, F]
lemma localW (t : ℂ) (ht : ∀ x ∈ U, 1 + t * x 1 ≠ 0) :
    IsLocalEquation (affineValue F) U (W t) := by
  refine ⟨by unfold W; fun_prop, fun x hx => ⟨by simp [Fa, W, ht x hx], fun _ h => ?_⟩⟩
  have H := Wa t x ![1,0]
  simp [h, D] at H
  exact ht x hx H.symm
lemma fac (i : Fin 2) (t : ℂ) (ht : ∀ x ∈ U, 1 + t * x 1 ≠ 0) :
    Factors (affineValue F) U 2 0 (W t) (R i t) := by
  refine ⟨localW t ht, (Rs i t).contDiffOn, fun x _ _ v => ?_⟩
  simp [wedgeAt, Fin.sum_univ_two, Wa, Ra, Fin.removeNth, Fin.succAbove]
  ring
def B (x : E) (v : Fin 2 → E) :=
  (1/2 : ℂ) * (extDeriv (R 0 0) x v / W 0 x) +
  (1/2 : ℂ) * (extDeriv (R 1 1) x v / W 1 x)
lemma red : Reduces (affineValue F) U 1 0 B false := by
  refine ⟨2, ![W 0,W 1], ![R 0 0,R 1 1], fun _ _ => 1/2, ?_, by simp,
    fun _ => contDiffOn_const, fun _ _ => ?_, fun x _ _ v => ?_⟩
  · intro i
    fin_cases i
    · exact fac 0 0 (by simp)
    · exact fac 1 1 (by simpa using (fun x (h : x ∈ U) => show 1 + x 1 ≠ 0 from h))
  · norm_num [Fin.sum_univ_two]
  · simp [B, Fin.sum_univ_two]
lemma first : Reduces (affineValue F) U 2 (rationalTop 0 F 3) 0 true := by
  refine ⟨1, fun _ => W 0, fun _ _ => 0, fun _ _ => 1, fun _ => ?_,
    fun _ _ => ⟨fun _ => 0, contDiffOn_const, by simp⟩,
    fun _ => contDiffOn_const, by simp, fun x _ _ v => ?_⟩
  · exact ⟨localW 0 (by simp), contDiffOn_const, by simp [rationalTop, affineValue, wedgeAt]⟩
  · simp [extDeriv_apply (differentiableAt_const (𝕜 := ℝ) (0 : Numerator 1))]
lemma pluck (V : Set E) (w : E → ℂ) (ρ : E → Numerator 1)
    (h : Factors (affineValue F) V 1 B w ρ) (x : E) (hx : x ∈ V)
    (hf : affineValue F x ≠ 0) (a b c d : E) :
    B x ![a,b] * B x ![c,d] - B x ![a,c] * B x ![b,d] +
      B x ![a,d] * B x ![b,c] = 0 := by
  have hh (u v : E) : B x ![u,v] =
      (fderiv ℂ w x u * ρ x ![v] - fderiv ℂ w x v * ρ x ![u]) / w x := by
    rw [h.2.2 x hx hf]
    have h0 : Fin.removeNth 0 (![u,v] : Fin 2 → E) = ![v] := by
      funext i; fin_cases i; rfl
    have h1 : Fin.removeNth 1 (![u,v] : Fin 2 → E) = ![u] := by
      funext i; fin_cases i; rfl
    simp [wedgeAt, Fin.sum_univ_two, h0, h1, sub_eq_add_neg]
  simp only [hh]
  ring
lemma impossible (V : Set E) (w : E → ℂ) (ρ : E → Numerator 1)
    (h : Factors (affineValue F) V 1 B w ρ) (z : ℂ) (hz : z ≠ 0)
    (hv : (![z,0] : E) ∈ V) : False := by
  have H := pluck V w ρ h _ hv (by simpa [Fa] using hz)
    ![1,0] ![I,0] ![0,1] ![0,I]
  simp [B, W, extR, D] at H
  field_simp at H
  ring_nf at H
  rw [I_sq] at H
  apply hz
  linear_combination -H / 4
end
end OMA.Aux_mo_449916

open OMA.Aux_mo_449916 OMA.S_mo_449916 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449916.main) := by
  intro H
  obtain ⟨V,w,ρ,ho,hp,_,h⟩ := H 1 0 1 0 (by decide) rfl 0 F
    (MvPolynomial.isHomogeneous_zero _ _ _) (MvPolynomial.isHomogeneous_X _ _)
    (by intro z _ _; exact ⟨1, by simp [F]⟩) U 0
    (isOpen_ne_fun (by fun_prop) continuous_const) (by simp [U]) (by simp [Fa])
    0 B first red
  have ht : Tendsto (fun z : ℂ => (![z,0] : E)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact tendsto_id.mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  obtain ⟨z,hv,hz⟩ := ((ht.eventually (ho.eventually_mem hp)).and
    self_mem_nhdsWithin).exists
  exact impossible V w ρ h z hz hv
