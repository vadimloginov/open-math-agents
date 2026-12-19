import OMAStatements.S_mo_500513
import Mathlib

-- Problem: mo-500513
-- Upstream: https://mathoverflow.net/questions/500513
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_500513
open OMA.S_mo_500513 Topology

lemma nu_inj (t1 t2 : ℂ) (h1 : t1 ≠ 1) (h2 : t2 ≠ 1) (h : nu t1 = nu t2) : t1 = t2 := by
  simp only [nu, Prod.mk.injEq] at h
  obtain ⟨ha, hb⟩ := h
  have k : (t1 - t2) * (t1 * (t1 - 1)) = 0 := by linear_combination hb - t2 * ha
  rcases mul_eq_zero.mp k with k | k
  · exact sub_eq_zero.mp k
  · have e1 : t1 = 0 := by
      rcases mul_eq_zero.mp k with k | k
      · exact k
      · exact absurd (sub_eq_zero.mp k) h1
    have k2 : t2 * (t2 - 1) = 0 := by rw [← ha]; exact k
    have e2 : t2 = 0 := by
      rcases mul_eq_zero.mp k2 with k | k
      · exact k
      · exact absurd (sub_eq_zero.mp k) h2
    rw [e1, e2]

lemma exY (q : ℂ × ℂ) (hq : q ∈ Set.range nu) : ∃ t : Y, nu t = q := by
  obtain ⟨s, rfl⟩ := hq
  by_cases hs : s = 1
  · refine ⟨⟨0, by norm_num⟩, ?_⟩
    subst hs; simp [nu]
  · exact ⟨⟨s, hs⟩, rfl⟩

lemma hit (t : Y) (p : Ambient) (h : nu t = p.1) : shift (p.2 - t) (graph t) = p := by
  simp only [shift, graph]; ext <;> simp [h]

lemma disj (x : ℂ) (h1 : x ∈ Metric.ball (1:ℂ) (1/2)) : x ∉ Metric.ball (0:ℂ) (1/2) := by
  intro h0
  rw [Metric.mem_ball] at h0 h1
  have := dist_triangle (0:ℂ) x 1
  rw [dist_comm] at h0
  have e : dist (0:ℂ) 1 = 1 := by simp [Complex.dist_eq]
  linarith

lemma fwd (ε : ℂ) (W : Set Y) (f : Y → ℂ) (h : along ε W f) (t : Y) (ht : t ∈ W) :
    ∃ c, ∀ᶠ s in 𝓝 t, f s = c := by
  obtain ⟨U, _, _, htU, g, ⟨hg1, _⟩, hfg⟩ := h t ht
  refine ⟨g t, ?_⟩
  have := (continuous_subtype_val.tendsto t).eventually (hg1 t htU)
  filter_upwards [this, hfg] with s a b
  rw [b, a]

lemma bwd (ε : ℂ) (f : Y → ℂ) (t : Y) (c : ℂ) (hc : ∀ᶠ s in 𝓝 t, f s = c) :
    ∃ U : Set ℂ, IsOpen U ∧ (0 ∈ U ↔ 1 ∈ U) ∧ (t : ℂ) ∈ U ∧
    ∃ g, sections ε U g ∧ ∀ᶠ s in 𝓝 t, f s = g s := by
  classical
  by_cases h0 : (t : ℂ) = 0
  · have m0 : (0:ℂ) ∈ Metric.ball (0:ℂ) (1/2) := Metric.mem_ball_self (by norm_num)
    have m1 : (1:ℂ) ∈ Metric.ball (1:ℂ) (1/2) := Metric.mem_ball_self (by norm_num)
    refine ⟨Metric.ball 0 (1/2) ∪ Metric.ball 1 (1/2), Metric.isOpen_ball.union Metric.isOpen_ball,
      iff_of_true (Or.inl m0) (Or.inr m1), by rw [h0]; exact Or.inl m0,
      fun s => if s ∈ Metric.ball (0:ℂ) (1/2) then c else ε * c, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rcases hs with hs | hs
      · filter_upwards [Metric.isOpen_ball.mem_nhds hs] with x hx
        simp only [if_pos hx, if_pos hs]
      · filter_upwards [Metric.isOpen_ball.mem_nhds hs] with x hx
        simp only [if_neg (disj x hx), if_neg (disj s hs)]
    · intro _
      simp only [if_pos m0, if_neg (disj 1 m1)]
    · have : ∀ᶠ s : Y in 𝓝 t, (s : ℂ) ∈ Metric.ball (0:ℂ) (1/2) :=
        (continuous_subtype_val.tendsto t).eventually
          (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact m0))
      filter_upwards [this, hc] with s a b
      simp only [if_pos a, b]
  · refine ⟨({0, 1} : Set ℂ)ᶜ, (Set.toFinite _).isClosed.isOpen_compl, by simp, ?_,
      fun _ => c, ⟨fun _ _ => Filter.Eventually.of_forall (fun _ => rfl), fun h => by simp at h⟩, hc⟩
    simp [h0, t.2]

end OMA.P_mo_500513

open OMA.S_mo_500513 OMA.P_mo_500513 in
theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a h
    have := congrArg Prod.snd h
    simp only [shift] at this
    linear_combination this
  · intro p hp
    obtain ⟨t, ht⟩ := exY p.1 hp
    refine ⟨t, ⟨_, hit t p ht⟩, ?_⟩
    rintro t' ⟨a, rfl⟩
    exact Subtype.ext (nu_inj _ _ t'.2 t.2 (by rw [ht]; rfl))
  · intro Z hZ
    rcases hZ with hZ | rfl
    · left
      refine ⟨nu '' (Subtype.val '' Z), (hZ.image _).image _, ?_⟩
      ext p
      constructor
      · rintro ⟨t, ht, a, rfl⟩
        exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩
        exact ⟨t, ht, _, hit t p hp⟩
    · right
      ext p
      constructor
      · rintro ⟨t, _, a, rfl⟩
        exact ⟨t, rfl⟩
      · intro hp
        obtain ⟨t, ht⟩ := exY p.1 hp
        exact ⟨t, trivial, _, hit t p ht⟩
  · refine ⟨fun _ => 1, ⟨fun _ _ => Filter.Eventually.of_forall (fun _ => rfl), fun _ => by simp⟩, ?_⟩
    intro h
    have := congrFun h 0
    simp at this
  · rintro g ⟨h1, h2⟩
    have hl : IsLocallyConstant g :=
      (IsLocallyConstant.iff_eventually_eq g).mpr (fun x => h1 x trivial)
    have e := hl.apply_eq_of_preconnectedSpace 1 0
    have := h2 trivial
    have z : g 0 = 0 := by linear_combination (this - e) / 2
    funext x
    rw [hl.apply_eq_of_preconnectedSpace x 0, z]; rfl
  · intro W _ f
    constructor
    · intro h t ht
      obtain ⟨c, hc⟩ := fwd _ W f h t ht
      exact bwd _ f t c hc
    · intro h t ht
      obtain ⟨c, hc⟩ := fwd _ W f h t ht
      exact bwd _ f t c hc
