import OMAStatements.S_mo_159878
import Mathlib

-- Problem: mo-159878
-- Upstream: https://mathoverflow.net/questions/159878
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_159878

noncomputable def a (t : ℝ) : ℝ :=
  if (⌊t⁻¹⌋₊ : ℝ) < t⁻¹ then (⌊t⁻¹⌋₊ : ℝ) else 0

noncomputable def u (t x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 Real.pi then a t * (2*t + x*x) else 0

lemma pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ u t x := by
  unfold u a
  split_ifs <;> first | positivity | nlinarith [mul_self_nonneg x]

lemma time {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 Real.pi) :
    deriv (fun s => u s x) t = a t * 2 := by
  by_cases h : (⌊t⁻¹⌋₊ : ℝ) < t⁻¹
  · let n := ⌊t⁻¹⌋₊
    have hc : ContinuousAt (fun s : ℝ => s⁻¹) t :=
      continuousAt_id.inv₀ ht.ne'
    have he : (fun s => u s x) =ᶠ[nhds t] (fun s => a t * (2*s + x*x)) := by
      filter_upwards [hc.eventually (isOpen_Ioo.eventually_mem
        (show t⁻¹ ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ) from ⟨h, Nat.lt_floor_add_one _⟩))]
        with s hs
      change (n : ℝ) < s⁻¹ ∧ s⁻¹ < (n : ℝ) + 1 at hs
      have hn := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hs.1.le)).mpr
        ⟨hs.1.le, hs.2⟩
      simp only [u, if_pos hx, a, hn, if_pos hs.1, if_pos h, n]
    rw [he.deriv_eq]
    exact (((hasDerivAt_id' t).const_mul 2 |>.add_const (x*x)).const_mul (a t) |>.deriv).trans
      (by ring)
  · have ha : a t = 0 := if_neg h
    have hm : IsLocalMin (fun s => u s x) t := by
      filter_upwards [lt_mem_nhds ht] with s hs
      change u t x ≤ u s x
      simpa [u, hx, ha] using pos hs x
    rw [hm.deriv_eq_zero, ha, zero_mul]

lemma space {x : ℝ} (t : ℝ) (hx : x ∈ Set.Ioo 0 Real.pi) :
    deriv (deriv (u t)) x = a t * 2 := by
  have he : u t =ᶠ[nhds x] (fun y => a t * (2*t + y*y)) := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
    exact if_pos hy
  rw [he.deriv.deriv_eq]
  have hd : deriv (fun y => a t * (2*t + y*y)) = (fun y => a t * (2*y)) := by
    funext y
    have d := hasDerivAt_id' y
    refine (((d.mul d).const_add (2*t)).const_mul (a t)).deriv.trans ?_
    ring
  rw [hd, (((hasDerivAt_id' x).const_mul 2).const_mul (a t)).deriv]
  ring

lemma edge {t x : ℝ} (ht : 0 < t) (hx : x ∉ Set.Ioo 0 Real.pi) :
    deriv (u t) x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with y
  change u t x ≤ u t y
  rw [show u t x = 0 from if_neg hx]
  exact pos ht y

end OMA.Aux_mo_159878

open OMA.Aux_mo_159878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159878.main) := by
  intro H
  obtain ⟨M, hM⟩ := H 1 zero_lt_one u
    ⟨0, by intro x _; simp [u, a]⟩
    (by intro t ht x hx; exact sub_eq_zero.mpr ((time ht.1 hx).trans (space t hx).symm))
    (by intro t ht; exact ⟨edge ht.1 (by simp), edge ht.1 (by simp)⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
  obtain ⟨hm, hp⟩ := max_lt_iff.mp hn
  let t := ((n : ℝ) + 1/2)⁻¹
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by unfold t; positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hi : t⁻¹ = (n : ℝ) + 1/2 := inv_inv _
  have hf : ⌊t⁻¹⌋₊ = n := (Nat.floor_eq_iff (by positivity)).mpr
    ⟨by rw [hi]; linarith, by rw [hi]; linarith⟩
  have ha : a t = n := by
    unfold a
    rw [hf, if_pos (by rw [hi]; linarith)]
  have hx : (1 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
  specialize hM t ht 1 hx
  rw [time ht.1 hx, ha] at hM
  linarith [le_abs_self ((n : ℝ) * 2)]
