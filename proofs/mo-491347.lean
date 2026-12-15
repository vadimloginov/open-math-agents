import OMAStatements.S_mo_491347
import Mathlib

-- Problem: mo-491347
-- Upstream: https://mathoverflow.net/questions/491347
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_491347
open OMA.S_mo_491347

lemma criterion {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ) :
    SchwartzPairingConverges H c ↔ IsTemperedCoeff H c := by
  classical
  let w := fun x => 1 + H.sigma x
  have hw (x) : 1 ≤ w x := le_add_of_nonneg_right (H.sigma_nonneg x)
  have wp (x) : 0 < w x := zero_lt_one.trans_le (hw x)
  have vx := H.vol_pos
  have xx := H.xi_pos
  constructor
  · intro h
    let a := fun x => H.vol x * H.xi x * ‖c x‖
    suffices ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ x, a x ≤ B * w x ^ d by
      obtain ⟨B,d,hB,hb⟩ := this
      obtain ⟨k,e,hk,hl⟩ := H.vol_xi_sq_lower
      refine ⟨B / k, d + e, by positivity, fun x => ?_⟩
      have px := xx x
      have pw := wp x
      have l : k ≤ H.vol x * H.xi x ^ 2 * w x ^ e :=
        (div_le_iff₀ (pow_pos (wp x) e)).mp (hl x)
      apply le_of_mul_le_mul_left _ hk
      calc
        _ ≤ (H.vol x * H.xi x ^ 2 * w x ^ e) * ‖c x‖ :=
          mul_le_mul_of_nonneg_right l (norm_nonneg _)
        _ = a x * (H.xi x * w x ^ e) := by unfold a; ring
        _ ≤ B * w x ^ d * (H.xi x * w x ^ e) :=
          mul_le_mul_of_nonneg_right (hb x) (by positivity)
        _ = _ := by change _ = k * (B / k * H.xi x * w x ^ (d + e)); rw [pow_add]; field_simp
    by_contra! hn
    choose u hu using fun n : ℕ => hn n n (Nat.cast_nonneg n)
    let j := fun x => if p : x ∈ Set.range u then p.choose else 0
    have hj (x) (p : x ∈ Set.range u) : u (j x) = x := by
      simp only [j, dif_pos p]
      exact p.choose_spec
    let f : X → ℂ := fun x => if x ∈ Set.range u then
      ((H.xi x / w x ^ j x : ℝ) : ℂ) else 0
    have hf (x) (p : x ∈ Set.range u) : ‖f x‖ = H.xi x / w x ^ j x := by
      have px := xx x
      have pw := wp x
      rw [show f x = _ from if_pos p, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hs : IsHCSchwartz H f := by
      intro d
      obtain ⟨B,hB⟩ := ((Set.finite_Iio d).image (fun n => w (u n) ^ d)).bddAbove
      refine ⟨max 1 B, by positivity, fun x => ?_⟩
      have px := xx x
      have pw := wp x
      change ‖f x‖ ≤ max 1 B * H.xi x / w x ^ d
      by_cases p : x ∈ Set.range u
      · rw [hf x p, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_right_comm (max 1 B), mul_comm _ (H.xi x)]
        apply mul_le_mul_of_nonneg_left _ (xx x).le
        by_cases q : j x < d
        · have hb : w (u (j x)) ^ d ≤ B := hB ⟨j x,q,rfl⟩
          rw [hj x p] at hb
          exact (hb.trans (le_max_right _ _)).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hw x)))
        · exact (pow_le_pow_right₀ (hw x) (le_of_not_gt q)).trans
            (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      · simp only [f, if_neg p, norm_zero]
        positivity
    let g := fun x => ‖(H.vol x : ℂ) * f x * c x‖
    have sg : Summable g := (h f hs).norm
    obtain ⟨N,hN⟩ := exists_nat_gt (∑' x, g x)
    have small (x) (p : x ∈ Set.range u) : j x < N := by
      have pw := wp x
      have b := hu (j x)
      rw [hj x p] at b
      have lt : (j x : ℝ) < g x := by
        unfold g
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (vx x).le, hf x p,
          ← mul_div_assoc, div_mul_eq_mul_div]
        exact (lt_div_iff₀ (by positivity)).mpr b
      exact_mod_cast lt.trans ((sg.le_tsum x (fun y _ => norm_nonneg _)).trans_lt hN)
    obtain ⟨M,hM⟩ := ((Set.finite_Iio N).image (fun n => a (u n))).bddAbove
    obtain ⟨m,hm⟩ := exists_nat_gt M
    have p : u m ∈ Set.range u := ⟨m,rfl⟩
    have b : a (u m) ≤ M := hM ⟨j (u m), small _ p, congrArg a (hj _ p)⟩
    exact (hu m).not_ge (b.trans (hm.le.trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hw _)))))
  · rintro ⟨C,D,hC,hc⟩ f hf
    obtain ⟨d,hd⟩ := H.xi_sq_summable
    obtain ⟨B,hB,hb⟩ := hf (d+D)
    apply Summable.of_norm_bounded (hd.mul_left (B*C))
    intro x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (vx x).le]
    have px := xx x
    have pv := vx x
    have pos := H.sigma_nonneg x
    calc
      _ ≤ H.vol x * (B * H.xi x / (1 + H.sigma x) ^ (d+D)) *
          (C * H.xi x * (1 + H.sigma x) ^ D) := by
            gcongr
            · exact hb x
            · exact hc x
      _ = _ := by rw [pow_add]; field_simp

noncomputable def lattice : HarishChandraSpace ℤ where
  vol _ := 1
  sigma n := |(n : ℝ)|
  xi _ := 1
  vol_pos _ := one_pos
  sigma_nonneg _ := abs_nonneg _
  xi_pos _ := one_pos
  xi_sq_summable := by
    refine ⟨2, ?_⟩
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [abs_of_nonneg, add_comm] using h
  vol_xi_sq_lower := ⟨1,0,one_pos,by simp⟩

lemma growth {r C : ℝ} {d : ℕ} (h : ∀ n : ℕ, r ^ n ≤ C * (1 + n : ℝ) ^ d) :
    r ≤ 1 := by
  by_contra! hr
  have pr : 0 < r := zero_lt_one.trans hr
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (C*r)
  rw [mul_zero] at t
  obtain ⟨m,hm⟩ := ((t.eventually (gt_mem_nhds zero_lt_one)).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.2.ne'
  have b : C * r * (((n+1 : ℕ) : ℝ) ^ d / r ^ (n+1)) < 1 := hm.1
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ,
    Nat.cast_add, Nat.cast_one, add_comm (n : ℝ), mul_right_comm] at b
  exact b.not_ge (mul_le_mul_of_nonneg_right (h n) pr.le)

lemma torus (z : ℂ) (hz : z ≠ 0) :
    IsTemperedCoeff lattice (fun n => z ^ n) ↔ ‖z‖ = 1 := by
  simp only [IsTemperedCoeff, lattice, mul_one, norm_zpow]
  constructor
  · rintro ⟨C,d,_,h⟩
    have p : 0 < ‖z‖ := norm_pos_iff.mpr hz
    apply le_antisymm
    · apply growth (C := C) (d := d)
      intro n
      simpa using h n
    · apply (inv_le_one₀ p).mp
      apply growth (C := C) (d := d)
      intro n
      simpa [zpow_neg, inv_pow] using h (-(n : ℤ))
  · intro h
    exact ⟨1,0,zero_le_one,by simp [h]⟩

end OMA.Aux_mo_491347

open OMA.Aux_mo_491347 OMA.S_mo_491347

theorem OMA.solution : type_of% @OMA.S_mo_491347.main := by
  refine ⟨fun H c => criterion H c, fun z hz => ?_⟩
  simpa only [SchwartzPairingConverges, IsHCSchwartz, lattice, Complex.ofReal_one,
    one_mul, mul_one] using (criterion lattice (fun n => z ^ n)).trans (torus z hz)
