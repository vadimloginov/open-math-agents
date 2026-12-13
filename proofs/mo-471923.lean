import OMAStatements.S_mo_471923
import Mathlib

-- Problem: mo-471923
-- Upstream: https://mathoverflow.net/questions/471923
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits


theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C inst
  constructor
  · intro X Y i hi
    refine ⟨by simp, ⟨Fork.IsLimit.mk _ (fun s => s.ι ≫ retraction i) ?_ ?_⟩⟩
    · intro s
      change (s.ι ≫ retraction i) ≫ i = s.ι
      rw [Category.assoc, ← s.condition, Category.comp_id]
    · intro s m hm
      change m ≫ i = s.ι at hm
      rw [← hm, Category.assoc, IsSplitMono.id]
      exact (Category.comp_id m).symm
  · rintro X Y Z i f g h ⟨lim⟩
    have mi : Mono i := Fork.IsLimit.mono lim
    refine ⟨mi, ?_⟩
    intro A B e he u v sq
    have hv : v ≫ f = v ≫ g := by
      apply (cancel_epi e).mp
      rw [← Category.assoc, ← Category.assoc, sq, Category.assoc, Category.assoc, h]
    obtain ⟨d, hd, uniq⟩ := Fork.IsLimit.existsUnique lim v hv
    change d ≫ i = v at hd
    refine ⟨d, ⟨?_, hd⟩, fun m hm => uniq m hm.2⟩
    apply (cancel_mono i).mp
    rw [Category.assoc, hd, sq]
