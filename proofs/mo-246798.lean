import OMAStatements.S_mo_246798
import Mathlib

-- Problem: mo-246798
-- Upstream: https://mathoverflow.net/questions/246798
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter MeasureTheory OMA.S_mo_246798
namespace OMA.Aux_mo_246798

noncomputable def T : PositiveDS (Measure.dirac (0 : ℕ)) where
  op := LinearMap.id
  positive _ h := h
  contractive _ _ _ := le_rfl

lemma orbit (F : ℕ → ℕ → ℂ) (h : ∀ k, F k 0 = 1) :
    OrbitRep T (F 0) F := by
  have he (k : ℕ) : F k =ᵐ[Measure.dirac 0] fun _ => (1 : ℂ) := by
    simp [Filter.EventuallyEq, h]
  have hm : MemLp (F 0) 1 (Measure.dirac 0) :=
    (memLp_const (1 : ℂ)).ae_eq (he 0).symm
  refine ⟨hm, rfl, fun k => ?_⟩
  change F k =ᵐ[Measure.dirac 0] ⇑(id^[k] (hm.toLp (F 0)))
  rw [Function.iterate_id]
  exact ((he k).trans (he 0).symm).trans hm.coeFn_toLp.symm

end OMA.Aux_mo_246798
open OMA.Aux_mo_246798

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246798.main) := by
  intro H
  obtain ⟨S, _, hs, h⟩ := H ℕ (Measure.dirac 0) T 2 (by norm_num)
    (fun _ => 1) (memLp_const _) _ (orbit (fun _ _ => 1) (by simp))
  have hx : 0 ∈ S := by
    by_contra hn
    simp [hn] at hs
  let G : ℕ → ℕ → ℂ := fun k y =>
    if y = 0 then 1 else ((k : ℂ) + 1)^2 - (k : ℂ)^2
  have hg : G 0 = fun _ => 1 := by ext y; simp [G]
  obtain ⟨c, hc⟩ := h ℕ (Measure.dirac 0) T (G 0)
    (by rw [hg]; exact memLp_const _) G (orbit G (by simp [G])) 0 hx 1
  have ht : Tendsto (fun n : ℕ => (n : ℂ)) atTop (nhds c) := by
    apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [G, one_ne_zero, if_false, one_mul]
    have e := Finset.sum_range_sub (fun k : ℕ => (k : ℂ)^2) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero] at e
    rw [e, sq, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]
  have hr := (Complex.continuous_re.tendsto c).comp ht
  simp only [Function.comp_def, Complex.natCast_re] at hr
  exact not_tendsto_atTop_of_tendsto_nhds hr tendsto_natCast_atTop_atTop
