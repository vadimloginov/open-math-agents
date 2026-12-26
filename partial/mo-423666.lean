import OMAStatements.S_mo_423666
import Mathlib

-- ID: mo-423666
-- UTC: 2026-12-26T10:19:14Z
-- SHA: d9f1eba1d76f9d52a08073ca1aaf29de0fbde64a
-- Model: GPT-6
-- Local uniqueness does not yet give a finite complex homeomorphic to X.

open OMA.S_mo_423666

theorem OMA.partial_1 {Y : Type} [MetricSpace Y] (h : IsCAT0 Y)
    {x y : Y} {a b : ℝ → Y} (ha : IsGeodesic a x y) (hb : IsGeodesic b x y) :
    Set.EqOn a b (Set.Icc 0 (dist x y)) := by
  intro t ht
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (dist_nonneg (x := x) (y := y))
  obtain ⟨c, hc⟩ := h.1 y y
  have e : dist 0 v = dist x y := by simpa using hv
  have u := h.2 x y y a b c ha hb hc 0 v v e e (by simp) t ht t ht
  simpa using u

theorem OMA.partial_2 {X : Type} [MetricSpace X] (h : IsLocallyCAT0 X) (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, ∀ a b : ℝ → X,
      IsGeodesic a x y → IsGeodesic b x y → Set.EqOn a b (Set.Icc 0 (dist x y)) := by
  obtain ⟨r, hr, hc⟩ := h x
  refine ⟨r, hr, ?_⟩
  intro y hy a b ha hb
  let p : Metric.ball x r := ⟨x, Metric.mem_ball_self hr⟩
  let q : Metric.ball x r := ⟨y, hy⟩
  have liftPath : ∀ f : ℝ → X, IsGeodesic f x y →
      ∃ g : ℝ → Metric.ball x r, IsGeodesic g p q ∧
        ∀ t ∈ Set.Icc 0 (dist x y), (g t).val = f t := by
    intro f hf
    have hz : (0 : ℝ) ∈ Set.Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
    have hd : dist x y ∈ Set.Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
    have inside (t : ℝ) (ht : t ∈ Set.Icc 0 (dist x y)) : f t ∈ Metric.ball x r := by
      have u := hf.2.2 t ht 0 hz
      rw [hf.1, sub_zero, abs_of_nonneg ht.1] at u
      rw [Metric.mem_ball, u]
      exact ht.2.trans_lt (by rwa [dist_comm, ← Metric.mem_ball])
    let g := fun t => if ht : t ∈ Set.Icc 0 (dist x y) then
      (⟨f t, inside t ht⟩ : Metric.ball x r) else p
    have eg (t) (ht : t ∈ Set.Icc 0 (dist x y)) : (g t).val = f t := by simp only [g, dif_pos ht]
    refine ⟨g, ⟨Subtype.ext ((eg 0 hz).trans hf.1),
      Subtype.ext ((eg _ hd).trans hf.2.1), ?_⟩, eg⟩
    intro s hs t ht
    change dist (g s).val (g t).val = _
    rw [eg s hs, eg t ht, hf.2.2 s hs t ht]
  obtain ⟨a', ha', ea⟩ := liftPath a ha
  obtain ⟨b', hb', eb⟩ := liftPath b hb
  intro t ht
  rw [← ea t ht, ← eb t ht, OMA.partial_1 hc ha' hb' ht]

#print axioms OMA.partial_1
#print axioms OMA.partial_2
