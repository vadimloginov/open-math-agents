import OMAStatements.S_mo_264208
import Mathlib

-- Problem: mo-264208
-- Upstream: https://mathoverflow.net/questions/264208
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_264208.main := by
  intro T G _ _ M
  have hk : ∀ (k : ℤ) (g : G k), M.fibre k g = OMA.S_mo_264208.alpha → k = 0 := by
    intro k g h
    have h1 := M.commutator k g 0
    rw [h] at h1
    simpa [OMA.S_mo_264208.alpha] using h1
  have key : ∀ g : G 0, M.fibre 0 g = OMA.S_mo_264208.alpha →
      JoinedIn (OMA.S_mo_264208.fields M)
        (fun _ : T => M.normalize (fun i => ((OMA.S_mo_264208.alpha i : ℤ) : ℝ)))
        (fun x => M.normalize (M.velocity 0 g x)) := by
    intro g hg
    obtain ⟨l, ⟨p, hp⟩, hv⟩ := M.linearize g
    have hl : (fun _ : T => M.normalize (fun i => ((OMA.S_mo_264208.alpha i : ℤ) : ℝ)))
        = (fun x => M.normalize (M.velocity 0 l x)) := by
      funext x
      congr 1
      funext i
      rw [hv x i, ← M.column g i, hg]
    rw [hl]
    refine ⟨p.map M.transport, fun t => ⟨0, p t, ?_, rfl⟩⟩
    have ht : M.H (p t) = M.H g := hp t
    funext i
    rw [M.column, ht, ← M.column, hg]
  have hid : M.fibre 0 M.identity = OMA.S_mo_264208.alpha := by
    funext i
    rw [M.column, M.idColumn]
  refine ⟨hk, _, (key M.identity hid).source_mem, ?_⟩
  rintro f ⟨k, g, hg, rfl⟩
  obtain rfl := hk k g hg
  exact key g hg
