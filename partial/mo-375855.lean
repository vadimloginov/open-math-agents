import OMAStatements.S_mo_375855
import Mathlib

-- ID: mo-375855
-- UTC: 2026-12-22T18:15:04Z
-- Source: 7681b953e0a4800886451ff44466b0db54d6a5c3
-- Local statement: 2e828a813c03f5a52b8c91aabe01898519e1f830
-- Model: GPT-6
-- Translation atlases in every dimension. The general case still needs
-- a compatible atlas and a positive closed form for arbitrary transitions.
open OMA.S_mo_375855
open scoped ContDiff Topology

theorem OMA.partial_1 {n : ℕ} {X : Type} [TopologicalSpace X]
    (A : Atlas n X) (ha : ComplexAtlas A)
    (ht : ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      ∃ c : Coordinate n, (fun u => A b ((A a).symm u)) =ᶠ[𝓝 (A a x)] fun u => u + c) :
    ∃ B : Atlas n X, ComplexAtlas B ∧ SameSmoothStructure A B ∧ HasKahlerForm B := by
  let W : RealTwoForm n := {
    toFun := fun v => ∑ j, ((v 0 j).re * (v 1 j).im - (v 0 j).im * (v 1 j).re)
    map_update_add' := by
      intro _ v i x y
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      fin_cases i <;> simp [Function.update] <;> ring
    map_update_smul' := by
      intro _ v i c x
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      fin_cases i <;> simp [Function.update] <;> ring
    cont := by fun_prop
    map_eq_zero_of_eq' := by
      intro v i j e h
      have E : v 0 = v 1 := by
        fin_cases i <;> fin_cases j <;> first | exact e | exact e.symm | exact (h rfl).elim
      simp [E, mul_comm] }
  have D (a b x : X) (hx : x ∈ (A a).source) (hy : x ∈ (A b).source) :
      ContDiffAt ℝ ∞ (fun u => A b ((A a).symm u)) (A a x) := by
    obtain ⟨c, hc⟩ := ht a b x hx hy
    exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc
  refine ⟨A, ha, fun a b x hx hy => ⟨D a b x hx hy, D b a x hy hx⟩,
    fun _ _ => W, fun _ => contDiffOn_const, ?_, ?_⟩
  · intro a b x hx hy
    obtain ⟨c, hc⟩ := ht a b x hx hy
    dsimp only
    rw [hc.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rfl
  intro a u _
  refine ⟨by simp [extDeriv]; unfold ContinuousAlternatingMap.alternatizeUncurryFin; exact map_zero _, ?_, ?_⟩
  · intro v w
    change (∑ k, ((Complex.I * v k).re * (Complex.I * w k).im -
      (Complex.I * v k).im * (Complex.I * w k).re)) =
      ∑ k, ((v k).re * (w k).im - (v k).im * (w k).re)
    apply Finset.sum_congr rfl
    intro k _
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  intro v hv
  have E : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := E
  change 0 < ∑ k, ((v k).re * (Complex.I * v k).im - (v k).im * (Complex.I * v k).re)
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add, zero_sub, mul_neg, sub_neg_eq_add, ← sq]
  apply Finset.sum_pos' (fun k _ => by positivity)
  refine ⟨j, Finset.mem_univ _, ?_⟩
  rw [sq, sq, ← Complex.normSq_apply]
  exact Complex.normSq_pos.mpr hj
