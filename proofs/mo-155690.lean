import OMAStatements.S_mo_155690
import Mathlib

-- Problem: mo-155690
-- Upstream: https://mathoverflow.net/questions/155690
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_155690.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro Obj S F
    have key : ∀ X (a : F.val X), F.map (S.i0 X) (F.map (S.proj X) a) = a := by
      intro X a; rw [← F.map_comp, S.proj_i0, F.map_id]
    have key1 : ∀ X (a : F.val X), F.map (S.i1 X) (F.map (S.proj X) a) = a := by
      intro X a; rw [← F.map_comp, S.proj_i1, F.map_id]
    refine ⟨⟨fun h X => ⟨key X, fun b => ?_⟩, fun h X => ⟨fun a b hab => ?_, fun b => ⟨_, (h X).2 b⟩⟩⟩, fun h => ⟨fun X b => ?_, ?_⟩⟩
    · obtain ⟨a, rfl⟩ := (h X).2 b
      rw [key]
    · rw [← (h X).1 a, ← (h X).1 b, hab]
    · obtain ⟨a, rfl⟩ := (h X).2 b
      rw [key, key1]
    · intro X Y f g ⟨H, h0, h1⟩ a
      subst h0; subst h1
      rw [F.map_comp, F.map_comp]
      obtain ⟨c, hc⟩ := (h X).2 (F.map H a)
      rw [← hc, key, key1]
  · intro Obj S F hP X
    obtain ⟨s, h1, h2⟩ := hP X
    refine ⟨fun a b hab => ?_, fun b => ⟨F.map s b, ?_⟩⟩
    · have := congrArg (F.map s) hab
      rw [← F.map_comp, ← F.map_comp, h1, F.map_id, F.map_id] at this
      exact this
    · rw [← F.map_comp, h2, F.map_id]
  · refine ⟨fun ⟨c, hc⟩ => ?_, fun p q h => ?_, fun p q => rfl⟩
    · have := congrFun hc 1
      exact absurd this (by show ¬ ((0:Int) = 1); decide)
    · have h2 := congrArg Int.natAbs h
      rw [Int.natAbs_mul] at h2
      have h3 := Nat.eq_one_of_mul_eq_one_right h2
      omega
  · intro X Y
    exact ⟨{ toFun := fun f x => f.toFun (some x)
             invFun := fun g => ⟨fun o => match o with | none => Y.pt | some x => g x, rfl⟩
             left_inv := by
               intro f
               cases f with
               | mk t ht =>
                 congr
                 funext o
                 cases o with
                 | none => exact ht.symm
                 | some _ => rfl
             right_inv := fun g => rfl }⟩
  · refine ⟨fun X => ⟨⟨⟨fun _ => X.pt, rfl⟩, fun g => ?_⟩, ⟨⟨fun _ => (), rfl⟩, fun g => rfl⟩⟩, fun ⟨f⟩ => nomatch f ()⟩
    cases g with
    | mk t ht =>
      congr
      funext u
      exact ht
  · refine ⟨fun X => ⟨{ toFun := Quot.lift (fun p : Option Unit × X.Carrier => p.1.elim X.pt (fun _ => p.2)) ?_,
                        invFun := fun x => Quot.mk _ (some (), x),
                        left_inv := ?_,
                        right_inv := fun y => rfl }⟩, fun X Y => ⟨⟨fun o => o.elim (Quot.mk _ (none, none)) (fun p => Quot.mk _ (some p.1, some p.2)),
                        Quot.lift (fun p : Option X × Option Y => p.1.bind (fun x => p.2.map (fun y => (x, y)))) ?_,
                        ?_, ?_⟩⟩⟩
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ (h | ⟨ha, hb⟩)
      · rw [h]
      · cases a1 <;> cases b1 <;> simp_all [OMA.S_mo_155690.sphereZero, OMA.S_mo_155690.addBasepoint]
    · apply Quot.ind
      rintro ⟨a1, a2⟩
      cases a1 with
      | none => exact Quot.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
      | some u => cases u; rfl
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ (h | ⟨ha, hb⟩)
      · rw [h]
      · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [OMA.S_mo_155690.addBasepoint]
    · intro o; cases o <;> rfl
    · apply Quot.ind
      rintro ⟨a1, a2⟩
      cases a1 <;> cases a2 <;> first | rfl | exact Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩) | exact Quot.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  · refine ⟨fun a b c => ?_, fun a => ?_, by decide, ⟨OMA.S_mo_155690.S3.sr2, rfl⟩⟩
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> rfl
