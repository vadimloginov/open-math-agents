import OMAStatements.S_mo_237837
import Mathlib

-- Problem: mo-237837
-- Upstream: https://mathoverflow.net/questions/237837
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



noncomputable section
namespace OMA.Aux_mo_237837

abbrev H := lp (fun _ : ℕ => ℂ) 2
abbrev X := {x : H // x ≠ 0}

lemma hp : 0 < (2 : ENNReal).toReal := by norm_num

def shift (x : H) : H := by
  refine ⟨fun n => Nat.casesOn n 0 (fun k => x k), memℓp_gen ?_⟩
  rw [← summable_nat_add_iff 1]
  exact (lp.hasSum_norm hp x).summable

lemma coord_add (u v : H) (i : ℕ) : (u + v) i = u i + v i := rfl
lemma coord_smul (r : ℝ) (u : H) (i : ℕ) : (r • u) i = r • u i := rfl

lemma sz (x : H) : shift x 0 = 0 := rfl
lemma ss (x : H) (n : ℕ) : shift x (n+1) = x n := rfl

lemma iso : Isometry shift := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp,
    ((lp.hasSum_norm hp (shift x - shift y)).summable).tsum_eq_zero_add]
  simp only [lp.coeFn_sub, Pi.sub_apply, sz, ss, sub_zero, norm_zero,
    Real.zero_rpow hp.ne', zero_add]

lemma sn (x : X) : shift x.val ≠ 0 := by
  intro h
  apply x.property
  apply lp.ext
  funext n
  rw [← ss, h]
  rfl

def e : H := lp.single 2 0 1
lemma ez : e 0 = 1 := by simp [e, lp.single_apply]

def line (f g : C(X, X))
    (h : ∀ (t : unitInterval) (x : X), (1 - (t : ℝ)) • (f x).val + (t : ℝ) • (g x).val ≠ 0) :
    f.Homotopy g where
  toFun p := ⟨_, h p.1 p.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp

end OMA.Aux_mo_237837

open OMA.Aux_mo_237837

theorem OMA.solution : type_of% @OMA.S_mo_237837.main := by
  let s : C(X, X) := ⟨fun x => ⟨shift x.val, sn x⟩,
    (iso.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have en : e ≠ 0 := by
    intro h
    have hh := ez
    rw [h, lp.coeFn_zero, Pi.zero_apply] at hh
    exact zero_ne_one hh
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨e, en⟩, ContinuousMap.Homotopic.trans (g := s) ⟨line _ _ ?_⟩ ⟨line _ _ ?_⟩⟩
  · intro t x
    change (1 - (t : ℝ)) • x.val + (t : ℝ) • shift x.val ≠ 0
    by_cases ht : (t : ℝ) = 1
    · simpa [ht] using sn x
    intro h
    have hc : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have hz (n : ℕ) : x.val n = 0 := by
      induction n with
      | zero =>
        have a := congrArg (fun y : H => y 0) h
        simpa only [lp.coeFn_zero, Pi.zero_apply, smul_zero, add_zero, or_iff_right hc, coord_add, coord_smul, sz, smul_eq_zero] using a
      | succ n ih =>
        have a := congrArg (fun y : H => y (n+1)) h
        simpa only [lp.coeFn_zero, Pi.zero_apply, smul_zero, add_zero, or_iff_right hc, coord_add, coord_smul, ss, ih, smul_eq_zero] using a
    exact x.property (lp.ext (funext hz))
  · intro t x
    change (1 - (t : ℝ)) • shift x.val + (t : ℝ) • e ≠ 0
    by_cases ht : (t : ℝ) = 0
    · simpa [ht] using sn x
    intro h
    have a := congrArg (fun y : H => y 0) h
    simp [coord_add, coord_smul, sz, ez, ht] at a

end
