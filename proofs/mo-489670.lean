import OMAStatements.S_mo_489670
import Mathlib

-- Problem: mo-489670
-- Upstream: https://mathoverflow.net/questions/489670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_489670.main := by
  intro H _ _ hex T₁ T₂ h
  let values (T : H →L[ℝ] H) (v : H) : Set ℝ :=
    {r | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)}
  have bound (T : H →L[ℝ] H) (u : H) (hu : ‖u‖ = 1) :
      |inner ℝ u (T u)| ≤ ‖T‖ := by
    calc
      _ ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T‖ := by simpa [hu] using T.le_opNorm u
  have lower (T : H →L[ℝ] H) (v : H) : BddBelow (values T v) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨u, hu, _, rfl⟩
    exact (abs_le.mp (bound T u hu)).1
  have nonempty (v : H) : (values T₂ v).Nonempty := by
    obtain ⟨u, hu, huv⟩ := hex v
    exact ⟨_, u, hu, huv, rfl⟩
  have mono (v : H) : sInf (values T₁ v) ≤ sInf (values T₂ v) := by
    apply le_csInf (nonempty v)
    rintro _ ⟨u, hu, huv, rfl⟩
    exact (csInf_le (lower T₁ v) ⟨u, hu, huv, rfl⟩).trans (h u)
  have upper : BddAbove {m : ℝ | ∃ v : H, m = sInf (values T₂ v)} := by
    refine ⟨‖T₂‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu, huv⟩ := hex v
    exact (csInf_le (lower T₂ v) ⟨u, hu, huv, rfl⟩).trans (abs_le.mp (bound T₂ u hu)).2
  unfold OMA.S_mo_489670.secondEig
  refine csSup_le ⟨sInf (values T₁ 0), (0 : H), rfl⟩ ?_
  rintro _ ⟨v, rfl⟩
  exact (mono v).trans (le_csSup upper ⟨v, rfl⟩)
