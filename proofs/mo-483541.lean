import OMAStatements.S_mo_483541
import Mathlib

-- Problem: mo-483541
-- Upstream: https://mathoverflow.net/questions/483541
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_483541.main := by
  intro g hg
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  let enc : Option (Fin m) × Bool → ℕ := fun p =>
    match p with
    | (none, b) => b.toNat
    | (some i, b) => 2 * (i.val + 1) + b.toNat
  have henc : Function.Injective enc := by
    rintro ⟨_ | i, _ | _⟩ ⟨_ | j, _ | _⟩ h <;> simp [enc] at h ⊢ <;>
      first | omega | exact Fin.ext (by omega)
  let C : OMA.S_mo_483541.Gluing 1 (Option (Fin m)) := fun p => (0, some (enc p : ℂ))
  refine ⟨1, m, C, OMA.S_mo_483541.insertBridge C, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro a b h
      simp only [C, Prod.mk.injEq, Option.some.injEq, Nat.cast_inj, true_and] at h
      exact henc h
    · intro i j
      rw [Subsingleton.elim i j]
    · intro i
      exact ⟨(none, false), (none, true), by simp, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rintro ⟨(_ | _ | e), (_ | _)⟩ ⟨(_ | _ | f), (_ | _)⟩ h <;>
        simp [OMA.S_mo_483541.insertBridge, OMA.S_mo_483541.oldPoint, C, enc] at h ⊢ <;>
        first | omega | (exact Fin.ext (by omega)) | (norm_cast at h; omega) | (exact absurd h (by norm_cast; omega)) |
          (have h3 := congrArg Complex.re h; simp at h3; linarith) | skip
    · have h01 : OMA.S_mo_483541.Adjacent (OMA.S_mo_483541.insertBridge C) 0 1 :=
        ⟨none, false, rfl, rfl⟩
      have h10 : OMA.S_mo_483541.Adjacent (OMA.S_mo_483541.insertBridge C) 1 0 :=
        ⟨none, true, rfl, rfl⟩
      intro i j
      fin_cases i <;> fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01
      · exact Relation.ReflTransGen.single h10
      · exact Relation.ReflTransGen.refl
    · intro i
      fin_cases i
      · exact ⟨(some none, false), (none, false), by simp, rfl, rfl⟩
      · exact ⟨(some none, true), (none, true), by simp, rfl, rfl⟩
  · simp [OMA.S_mo_483541.genus]
  · simp [OMA.S_mo_483541.genus]; ring
  · rintro ⟨e⟩
    have := Fintype.card_congr e
    simp at this
  · rintro ⟨(_ | _ | e), (_ | _)⟩ <;>
      simp [OMA.S_mo_483541.insertBridge, OMA.S_mo_483541.oldPoint,
        OMA.S_mo_483541.bridgeMark, C] <;>
      exact (Fin.castSucc_lt_last _).ne
