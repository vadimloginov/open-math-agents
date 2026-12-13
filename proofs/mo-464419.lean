import OMAStatements.S_mo_464419
import Mathlib

-- Problem: mo-464419
-- Upstream: https://mathoverflow.net/questions/464419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_464419
noncomputable section
abbrev E := lp (fun _ : ℕ => ℝ) 2
abbrev S := Metric.sphere (0 : E) 1

lemma hp : 0 < (2 : ENNReal).toReal := by norm_num

def shift (x : E) : E :=
  ⟨fun i => Nat.casesOn i 0 (fun n => x n), by
    apply memℓp_gen
    apply (summable_nat_add_iff 1).mp
    exact (memℓp_gen_iff hp).mp x.property⟩

lemma sz (x : E) : shift x 0 = 0 := rfl
lemma ss (x : E) (n : ℕ) : shift x (n+1) = x n := rfl

lemma sn (x : E) : ‖shift x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x,
    ((memℓp_gen_iff hp).mp (shift x).property).tsum_eq_zero_add]
  simp only [sz, ss, norm_zero, Real.zero_rpow hp.ne', zero_add]

lemma sc : Continuous shift := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  have h : shift x - shift y = shift (x-y) := by
    apply lp.ext
    funext n
    cases n <;> simp [sz, ss]
  rw [dist_eq_norm, dist_eq_norm, h, sn]

lemma unit (x : S) : ‖(x : E)‖ = 1 := by
  simp

def moved : C(S,S) :=
  ⟨fun x => ⟨shift x, by simp [sn]⟩,
    (sc.comp continuous_subtype_val).subtype_mk (fun x => by simp [Function.comp, sn])⟩

def pole : S :=
  ⟨lp.single 2 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, lp.norm_single (by norm_num)]
    simp⟩

lemma join (f g : C(S,S))
    (h : ∀ (x : S) (a b : ℝ), a ≠ 0 → b ≠ 0 →
      a • (f x : E) + b • (g x : E) ≠ 0) : f.Homotopic g := by
  let v : unitInterval × S → E := fun p =>
    (1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E)
  have hc : Continuous v := by unfold v; fun_prop
  have hn (p : unitInterval × S) : v p ≠ 0 := by
    unfold v
    by_cases ht : (p.1 : ℝ) = 0
    · simp [ht]
      exact norm_ne_zero_iff.mp (by simp)
    by_cases hu : 1 - (p.1 : ℝ) = 0
    · simp [hu, ht]
      exact norm_ne_zero_iff.mp (by simp)
    exact h _ _ _ hu ht
  have hm (p) : ‖v p‖⁻¹ • v p ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn p))]
  refine ⟨{ toFun := fun p => ⟨_, hm p⟩
            continuous_toFun := ((hc.norm.inv₀ (fun p =>
              norm_ne_zero_iff.mpr (hn p))).smul hc).subtype_mk hm
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simp [v]
  · intro x
    apply Subtype.ext
    simp [v]

end
end OMA.Aux_mo_464419

open OMA.Aux_mo_464419 in
theorem OMA.solution : type_of% @OMA.S_mo_464419.main := by
  apply (contractible_iff_id_nullhomotopic S).mpr
  refine ⟨pole, (join (ContinuousMap.id S) moved ?_).trans
    (join moved (ContinuousMap.const S pole) ?_)⟩
  · intro x a b ha _ he
    change a • (x : E) + b • shift x = (0 : E) at he
    have hc (n : ℕ) : a * (x : E) n + b * shift x n = 0 := congrArg (fun y : E => y n) he
    have hx : (x : E) = 0 := by
      apply lp.ext
      funext n
      change (x : E) n = 0
      induction n with
      | zero => simpa [sz, ha] using hc 0
      | succ n ih => simpa [ss, ih, ha] using hc (n+1)
    have hu := unit x
    rw [hx, norm_zero] at hu
    exact zero_ne_one hu
  · intro x a b _ hb he
    change a • shift x + b • (lp.single 2 0 1 : E) = (0 : E) at he
    apply hb
    have h : a * shift x 0 + b * (lp.single 2 0 1 : E) 0 = 0 :=
      congrArg (fun y : E => y 0) he
    simpa [sz] using h
