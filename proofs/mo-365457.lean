import OMAStatements.S_mo_365457
import Mathlib

-- Problem: mo-365457
-- Upstream: https://mathoverflow.net/questions/365457
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_365457

namespace OMA.Aux_mo_365457

lemma straight {k a b c : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hc : a + b ≤ c) : comparisonAngle k a b c = Real.pi := by
  have h := Real.cosh_strictMonoOn.monotoneOn
    (Set.mem_Ici.mpr (show 0 ≤ k * (a + b) by positivity))
    (Set.mem_Ici.mpr (show 0 ≤ k * c from mul_nonneg hk.le (by linarith)))
    (mul_le_mul_of_nonneg_left hc hk.le)
  rw [mul_add, Real.cosh_add] at h
  apply Real.arccos_eq_pi.mpr
  apply (div_le_iff₀ (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hk ha))
    (Real.sinh_pos_iff.mpr (mul_pos hk hb)))).mpr
  linarith

end OMA.Aux_mo_365457

open OMA.Aux_mo_365457

theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  intro X inst B nb closed
  rintro ⟨k, hk, comp⟩ γ path h0 h1 t ht hit
  let i : Isometry (Subtype.val : B → X) := Isometry.of_dist_eq fun _ _ => rfl
  let L := Metric.toGlueL i i
  let R := Metric.toGlueR i i
  have glue : L (γ t) = R (γ t) := congrFun (Metric.toGlue_commute i i) ⟨γ t, hit⟩
  have cross (x y : X) (d : ℝ) (hd : ∀ b : B, d ≤ dist x b.val + dist y b.val) :
      d ≤ dist (L x) (R y) := by
    change d ≤ (⨅ b : B, dist x b.val + dist y b.val) + (0 : ℝ)
    rw [add_zero]
    exact le_ciInf hd
  have sep : 0 < dist (L (γ 1)) (R (γ 1)) := by
    apply lt_of_lt_of_le ((closed.notMem_iff_infDist_pos (Set.nonempty_coe_sort.mp nb)).mp h1)
    exact cross _ _ _ fun b => le_add_of_le_of_nonneg
      (Metric.infDist_le_dist_of_mem b.property) dist_nonneg
  have a : 0 < dist (γ t) (γ 0) := dist_pos.mpr (fun e => h0 (e ▸ hit))
  have b : 0 < dist (γ t) (γ 1) := dist_pos.mpr (fun e => h1 (e ▸ hit))
  have sum : dist (γ t) (γ 0) + dist (γ t) (γ 1) = dist (γ 0) (γ 1) := by
    rw [path t ht 0 ⟨le_rfl, zero_le_one⟩, path t ht 1 ⟨zero_le_one, le_rfl⟩,
      sub_zero, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  have eq : dist (L (γ t)) (R (γ 1)) = dist (γ t) (γ 1) := by rw [glue]; rfl
  have h := comp (L (γ t)) (L (γ 0)) (L (γ 1)) (R (γ 1)) a b (eq.symm ▸ b)
  rw [eq, dist_comm (R (γ 1)) (L (γ 0))] at h
  change comparisonAngle k (dist (γ t) (γ 0)) (dist (γ t) (γ 1)) (dist (γ 0) (γ 1)) +
    comparisonAngle k (dist (γ t) (γ 1)) (dist (γ t) (γ 1)) (dist (L (γ 1)) (R (γ 1))) +
    comparisonAngle k (dist (γ t) (γ 1)) (dist (γ t) (γ 0)) (dist (L (γ 0)) (R (γ 1))) ≤ _ at h
  have bound := cross (γ 0) (γ 1) (dist (γ 0) (γ 1)) fun z => by
    rw [dist_comm (γ 1) z.val]
    exact dist_triangle _ _ _
  rw [straight hk a b sum.le, straight hk b a ((add_comm _ _).le.trans (sum.le.trans bound))] at h
  have pos : 0 < comparisonAngle k (dist (γ t) (γ 1)) (dist (γ t) (γ 1))
      (dist (L (γ 1)) (R (γ 1))) := by
    have s := Real.sinh_pos_iff.mpr (mul_pos hk b)
    apply Real.arccos_pos.mpr
    apply (div_lt_iff₀ (mul_pos s s)).mpr
    linarith [Real.one_lt_cosh.mpr (mul_pos hk sep).ne',
      Real.cosh_sq_sub_sinh_sq (k * dist (γ t) (γ 1))]
  linarith
