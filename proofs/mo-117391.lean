import OMAStatements.S_mo_117391
import Mathlib

-- Problem: mo-117391
-- Upstream: https://mathoverflow.net/questions/117391
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Set
open scoped Topology


namespace OMA.Aux_mo_117391
open OMA.S_mo_117391
noncomputable section

abbrev V := E 1

def flat (a : ℝ) (ha : 0 < a) : Metric 1 where
  form _ := a • innerSL ℝ
  smooth := contDiff_const
  symmetric := by intro x u v; exact congrArg (a * ·) (real_inner_comm v u)
  positive := by
    intro x u hu
    exact mul_pos ha (real_inner_self_pos.mpr hu)

variable (a : ℝ) (ha : 0 < a)

def conn : Connection (flat a ha) where
  gamma _ := 0
  smooth := contDiff_const
  torsionFree := by simp
  compatible := by intros; simp [flat]

lemma rot : Rotational (flat a ha) := by
  intro A _ x u v
  exact congrArg (a * ·) (A.inner_map_map u v)

lemma line (x v : V) :
    Geodesic (conn a ha) (fun t => x + t • v) ∧
    x + (0 : ℝ) • v = x ∧ deriv (fun t : ℝ => x + t • v) 0 = v := by
  have hd : deriv (fun t : ℝ => x + t • v) = fun _ => v := by
    funext t
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x).deriv
  refine ⟨⟨by fun_prop, ?_⟩, by simp, by rw [hd]⟩
  simp [hd, conn]

lemma completeFlat : Complete (conn a ha) :=
  fun x v => ⟨_, line a ha x v⟩

lemma injFlat : InjectivityAtLeast (conn a ha) 1 := by
  let B := {v : V | (flat a ha).form 0 v v < (1 : ℝ) ^ 2}
  have ho : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  refine ⟨id, ⟨ho, by simpa [B] using ho, contDiffOn_id, id, contDiffOn_id,
    fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro v _
  obtain ⟨hg, hx, hv⟩ := line a ha 0 v
  exact ⟨_, hg, hx, hv, by simp⟩

lemma zeroCurv (j : ℕ) : ∀ x v, curvatureDeriv (conn a ha) j x v = 0 := by
  induction j with
  | zero => simp [curvatureDeriv, curvature, conn]
  | succ j ih => simp [curvatureDeriv, covDeriv, ih]

def g := flat 1 one_pos
def h := flat 4 (by norm_num)
def scale : V →L[ℝ] V := (2 : ℝ) • ContinuousLinearMap.id ℝ V

lemma diff : DiffeoOn univ scale := by
  let inv : V →L[ℝ] V := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ V
  have l : Function.LeftInverse inv scale := by
    intro x
    simp [inv, scale, smul_smul]
  have r : Function.RightInverse inv scale := by
    intro x
    simp [inv, scale, smul_smul]
  exact ⟨isOpen_univ, by rw [image_univ, r.surjective.range_eq]; exact isOpen_univ,
    scale.contDiff.contDiffOn, inv, inv.contDiff.contDiffOn, fun x _ => l x, fun x _ => r x⟩

lemma lim : SmoothLimit (fun _ => g) h := by
  refine ⟨fun _ => univ, fun _ => scale, monotone_const, iUnion_const univ,
    fun _ => ⟨mem_univ _, map_zero scale, diff⟩, ?_⟩
  intro m u v K _
  have eq : pullback g scale u v = fun x => h.form x u v := by
    funext x
    unfold pullback
    rw [scale.fderiv]
    simp [g, h, flat, scale]
    ring
  simp only [eq]
  intro s hs
  exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hs

end
end OMA.Aux_mo_117391

open OMA.S_mo_117391 OMA.Aux_mo_117391

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117391.main) := by
  intro H
  have bounds : UniformCurvatureBounds (fun _ : ℕ => conn 1 one_pos) := by
    intro j
    refine ⟨0, le_rfl, ?_⟩
    intro k x v _
    simp [zeroCurv]
  obtain ⟨σ, A, _, _, hs⟩ := H 1 (fun _ => g) h (fun _ => conn 1 one_pos)
    (conn 4 (by norm_num)) (fun _ => completeFlat _ _) (completeFlat _ _)
    (fun _ => rot _ _) (rot _ _) bounds ⟨1, one_pos, fun _ => injFlat _ _⟩ lim
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have he (k : ℕ) : pullback g (A k) u u = fun _ => inner ℝ u u := by
    funext x
    unfold pullback
    have hd : fderiv ℝ (A k) x = (A k).toContinuousLinearEquiv.toContinuousLinearMap :=
      (A k).toContinuousLinearEquiv.toContinuousLinearMap.fderiv
    rw [hd]
    change 1 * inner ℝ (A k u) (A k u) = _
    rw [one_mul, (A k).inner_map_map]
  have ht := (hs 0 u u {0} (isCompact_singleton)).tendsto_at (mem_singleton _)
  simp only [Function.comp_apply, he] at ht
  have hh := tendsto_nhds_unique ht tendsto_const_nhds
  have hv := congrArg (fun f : V [×0]→L[ℝ] ℝ => f 0) hh
  simp only [iteratedFDeriv_zero_apply] at hv
  change 4 * inner ℝ u u = inner ℝ u u at hv
  linarith [real_inner_self_pos.mpr hu]
