import OMAStatements.S_mo_256551
import Mathlib

-- Problem: mo-256551
-- Upstream: https://mathoverflow.net/questions/256551
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_256551

open OMA.S_mo_256551

lemma glue {a b : ℝ → ℝ} {d : ℝ} (ha : HasDerivAt a d 0)
    (hb : HasDerivAt b d 0) (e : a 0 = b 0) :
    HasDerivAt (fun y => if 0 ≤ y then a y else b y) d 0 := by
  apply hasDerivWithinAt_univ.mp
  rw [← (Set.Iio_union_Ici : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ)]
  apply HasDerivWithinAt.union
  · exact hb.hasDerivWithinAt.congr (fun _ h => if_neg (not_le.mpr h)) (by simp [e])
  · exact ha.hasDerivWithinAt.congr (fun _ h => if_pos h) (by simp)

lemma reflect {a : ℝ → ℝ} {d z : ℝ} (h : HasDerivAt a d (-z)) :
    HasDerivAt (fun y => a (-y)) (-d) z := by
  simpa [Function.comp_def] using h.comp z (hasDerivAt_id' z).neg

lemma timeExt {a b : ℝ → ℝ → ℝ}
    (h : ∀ t z, 0 ≤ z → HasDerivAt (fun s => a s z) (b t z) t) (t z : ℝ) :
    HasDerivAt (fun s => oddExt a s z) (oddExt b t z) t := by
  by_cases hz : 0 ≤ z
  · simpa only [oddExt, if_pos hz] using h t z hz
  · simp only [oddExt, if_neg hz]
    exact (h t (-z) (by linarith)).neg

end OMA.Aux_mo_256551

open OMA.S_mo_256551 OMA.Aux_mo_256551

theorem OMA.solution : type_of% @OMA.S_mo_256551.main := by
  intro c σ st stt sz szz τ rt rtt rz rzz f hc hst hstt hsz hszz hrt hrtt hrz hrzz
    wave initS initR bd w wt wtt wz wzz g
  have dt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => w s z) (wt t z) t :=
    fun t z h => (hst t z h).sub (hrt t z h)
  have dtt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => wt s z) (wtt t z) t :=
    fun t z h => (hstt t z h).sub (hrtt t z h)
  have dz : ∀ t z, 0 ≤ z → HasDerivAt (w t) (wz t z) z :=
    fun t z h => (hsz t z h).sub (hrz t z h)
  have dzz : ∀ t z, 0 ≤ z → HasDerivAt (wz t) (wzz t z) z :=
    fun t z h => (hszz t z h).sub (hrzz t z h)
  have eqn (t z) (h : 0 ≤ z) : wtt t z = c ^ 2 * wzz t z + g t z := by
    dsimp [wtt, wzz, g]
    rw [wave t z h]
    ring
  have zero (t) : w t 0 = 0 := by simp [w, (bd t).1, (bd t).2]
  refine ⟨fun t z h => if_pos h, fun t => by simp [oddExt, zero], ?_, ?_, ?_⟩
  · intro z
    have hi (y) (h : 0 ≤ y) : w 0 y = 0 ∧ wt 0 y = 0 := by
      simp [w, wt, (initS y h).1, (initS y h).2, (initR y h).1, (initR y h).2]
    have he : oddExt w 0 z = 0 ∧ oddExt wt 0 z = 0 := by
      by_cases h : 0 ≤ z
      · simpa [oddExt, h] using hi z h
      · simpa [oddExt, h] using hi (-z) (by linarith)
    exact ⟨he.1, by simpa only [he.2] using timeExt dt 0 z⟩
  · intro t z hz
    refine ⟨timeExt dt t z, timeExt dtt t z, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hz with h | h
      · rw [evenExt, if_neg (not_le.mpr h)]
        have hd := (reflect (dz t (-z) (by linarith))).neg
        rw [neg_neg] at hd
        apply hd.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds h] with y hy using if_neg (not_le.mpr hy)
      · rw [evenExt, if_pos h.le]
        apply (dz t z h.le).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h] with y hy using if_pos hy.le
    · rcases lt_or_gt_of_ne hz with h | h
      · rw [oddExt, if_neg (not_le.mpr h)]
        apply (reflect (dzz t (-z) (by linarith))).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds h] with y hy using if_neg (not_le.mpr hy)
      · rw [oddExt, if_pos h.le]
        apply (dzz t z h.le).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h] with y hy using if_pos hy.le
    · by_cases h : 0 ≤ z
      · simpa only [oddExt, if_pos h] using eqn t z h
      · simp only [oddExt, if_neg h, eqn t (-z) (by linarith)]
        ring
  · intro t hg
    have zt (s) : wt s 0 = 0 := by
      have hd := dt s 0 le_rfl
      simp only [zero] at hd
      exact hd.unique (hasDerivAt_const s 0)
    have ztt : wtt t 0 = 0 := by
      have hd := dtt t 0 le_rfl
      simp only [zt] at hd
      exact hd.unique (hasDerivAt_const t 0)
    have zzz : wzz t 0 = 0 := by
      have he := eqn t 0 le_rfl
      rw [ztt, hg, add_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hc)
    refine ⟨?_, ?_, by simp [oddExt, ztt, hg]⟩
    · rw [evenExt, if_pos le_rfl]
      apply glue (a := w t) (b := fun y => -w t (-y)) (dz t 0 le_rfl)
      · have hd := (reflect (z := 0) (dz t (-0) (by simp))).neg
        simpa [Pi.neg_def] using hd
      · simp [zero]
    · apply glue (a := wz t) (b := fun y => wz t (-y))
      · simpa only [zzz] using dzz t 0 le_rfl
      · simpa [zzz] using reflect (z := 0) (dzz t (-0) (by simp))
      · simp
