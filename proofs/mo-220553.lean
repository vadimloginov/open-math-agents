import OMAStatements.S_mo_220553
import Mathlib

-- Problem: mo-220553
-- Upstream: https://mathoverflow.net/questions/220553
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_220553.main := by
  intro E _ _ M _ _ _ _ _ _ F hF p
  by_cases hE : ∃ v : E, v ≠ 0
  · exfalso
    obtain ⟨v, hv⟩ := hE
    have h := hF.positive_hessian p v v hv hv
    have key : (fun t : ℝ => F ⟨p, v + t • v⟩) =ᶠ[nhds 0]
        fun t => (1 + t) * F ⟨p, v⟩ := by
      have hc : Continuous fun t : ℝ => 1 + t := by fun_prop
      have : ∀ᶠ t : ℝ in nhds 0, 0 < 1 + t :=
        hc.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < 1 + 0 by norm_num))
      filter_upwards [this] with t ht
      have e : v + t • v = (1 + t) • v := by rw [add_smul, one_smul]
      rw [e]
      exact hF.homogeneous p v (1 + t) ht
    have hd : deriv (fun t : ℝ => F ⟨p, v + t • v⟩) =ᶠ[nhds 0]
        fun _ => F ⟨p, v⟩ := by
      filter_upwards [key.eventuallyEq_nhds] with s hs
      rw [hs.deriv_eq]
      simp
    have h4 : deriv (deriv fun t : ℝ => F ⟨p, v + t • v⟩) 0 = 0 :=
      hd.deriv_eq.trans (deriv_const _ _)
    have h5 : (0:ℝ) < 0 := lt_of_lt_of_eq h h4
    exact lt_irrefl _ h5
  · have hsub : Subsingleton E := ⟨fun a b => by
      have ha : a = 0 := by_contra fun h => hE ⟨a, h⟩
      have hb : b = 0 := by_contra fun h => hE ⟨b, h⟩
      rw [ha, hb]⟩
    have hF0 : ∀ x : M, ∀ w : TangentSpace (modelWithCornersSelf ℝ E) x, F ⟨x, w⟩ = 0 := by
      intro x w
      have h2 := hF.homogeneous x w 2 (by norm_num)
      have : (2:ℝ) • w = w := @Subsingleton.elim E hsub _ _
      rw [this] at h2
      linarith
    have hopen : IsOpen ({p} : Set M) := by
      have hs : (chartAt E p).source = {p} := by
        ext x
        constructor
        · intro hx
          exact (chartAt E p).injOn hx (mem_chart_source E p) (Subsingleton.elim _ _)
        · rintro rfl; exact mem_chart_source E x
      rw [← hs]; exact (chartAt E p).open_source
    refine ⟨fun _ => {p}, fun _ => ⟨hopen, rfl, ?_⟩, fun V hV => ⟨0, ?_⟩⟩
    · intro x hx y hy
      obtain rfl : x = p := hx
      obtain rfl : y = x := hy
      have hsp : ∀ (g : ℝ → M) t, OMA.S_mo_220553.speed F g t = 0 := fun g t => hF0 _ _
      refine ⟨Path.refl _, ⟨⟨contMDiffOn_const, ⟨0, fun t _ => hsp _ t⟩, ?_⟩,
        fun t => Set.mem_singleton _⟩, ?_⟩
      · intro t _
        refine ⟨1, one_pos, fun a _ b _ _ η _ _ _ => ?_⟩
        simp [OMA.S_mo_220553.length, hsp]
      · rintro γ ⟨_, hγ⟩
        ext t
        exact hγ t
    · simpa using mem_of_mem_nhds hV
