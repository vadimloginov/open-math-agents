import OMAStatements.S_mo_251890
import Mathlib

-- Problem: mo-251890
-- Upstream: https://mathoverflow.net/questions/251890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set
open scoped Manifold ContDiff Topology


open OMA.S_mo_251890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251890.main) := by
  intro h
  have H := h ℝ ℝ
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let p : UnitInterval → TestFunction ℝ ℝ := fun t =>
    ⟨fun x => t.val * b x, (contDiff_const.mul b.contDiff).contMDiff,
      HasCompactSupport.mul_left (f := fun _ => t.val) b.hasCompactSupport⟩
  let z : UnitInterval := ⟨0, by norm_num⟩
  have hp : IsPlot ℝ ℝ p := by
    refine ⟨⟨fun q => q.1 * b q.2, ?_, fun _ _ => rfl⟩,
      tsupport b, b.hasCompactSupport, ?_⟩
    · exact (contMDiff_fst.mul (b.contDiff.comp_contMDiff contMDiff_snd)).contMDiffOn
    · intro t x hx
      change t.val * b x = 0 * b x
      simp [image_eq_zero_of_notMem_tsupport hx]
  let X : ℕ → SmoothField ℝ ℝ := fun _ =>
    ⟨fun _ => 0, Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))⟩
  let ε : ℝ → ℝ := fun x => if x = 0 then 1 else |x|
  have he : ∀ x, 0 < ε x := by
    intro x
    unfold ε
    split
    · exact zero_lt_one
    · exact abs_pos.mpr ‹x ≠ 0›
  let U : Set (TestFunction ℝ ℝ) := {f | ∀ (x : ℝ) (w : List ℕ), w.Nodup →
    |wordDerivative ℝ ℝ X (fun y => f.val y - (p z).val y) w x| < ε x}
  have hu : IsOpen[strongTopology ℝ ℝ] U := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨p z, ε, X, he, ?_, rfl⟩
    intro x
    exact ⟨univ, Filter.univ_mem, by simp [X]⟩
  have ho : IsOpen (p ⁻¹' U) :=
    isOpen_coinduced.mp (isOpen_iSup_iff.mp (H U hu) ⟨p, hp⟩)
  have hz : z ∈ p ⁻¹' U := by
    intro x w _
    cases w with
    | nil => simpa only [wordDerivative, sub_self, abs_zero] using he x
    | cons i w =>
      have hw : wordDerivative ℝ ℝ X (fun y => (p z).val y - (p z).val y) (i :: w) x = 0 := by
        let D := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (wordDerivative ℝ ℝ X (fun y => (p z).val y - (p z).val y) w) x
        exact map_zero D
      rw [hw, abs_zero]
      exact he x
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp ho z hz
  let t : UnitInterval := ⟨min (r / 2) 1, by
    constructor
    · exact le_min (by positivity) zero_le_one
    · exact min_le_right _ _⟩
  have ht : 0 < t.val := lt_min (by positivity) zero_lt_one
  have htU : p t ∈ U := by
    apply hrU
    change dist t.val (0 : ℝ) < r
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb : b t.val = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact t.property.2
  have bad := htU t.val [] List.nodup_nil
  change |t.val * b t.val - 0 * b t.val| < ε t.val at bad
  simp [hb, ε, ht.ne'] at bad
