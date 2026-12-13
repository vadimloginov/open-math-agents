import OMAStatements.S_mo_207603
import Mathlib

-- Problem: mo-207603
-- Upstream: https://mathoverflow.net/questions/207603
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_207603.main := by
  intro A Y _ G _ free
  let R := OMA.S_mo_207603.DiagRel G (Y := Y)
  have eqv : Equivalence R := by
    constructor
    · intro p
      exact ⟨1, by simp⟩
    · rintro p _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp⟩
    · rintro p _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by simp [mul_assoc, mul_smul]⟩
  let act (a : A) : Quot R → Quot R :=
    Quot.lift (fun p : A × Y => Quot.mk R (a * p.1, p.2)) (by
      rintro p _ ⟨g, rfl⟩
      exact Quot.sound ⟨g, by simp [mul_left_comm]⟩)
  refine ⟨fun g p h => free g p.2 (congrArg Prod.snd h), act, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a x
    induction x using Quot.inductionOn with
    | h p =>
      intro hx
      change Quot.mk R (a * p.1, p.2) = Quot.mk R p at hx
      obtain ⟨g, hg⟩ := eqv.eqvGen_iff.mp (Quot.eqvGen_exact hx.symm)
      have hg1 := free g p.2 (congrArg Prod.snd hg)
      have he : a * p.1 = g.val * p.1 := congrArg Prod.fst hg.symm
      exact (mul_right_cancel he).trans (congrArg Subtype.val hg1)
  · rintro ⟨g, hg⟩ ⟨y⟩ φ hφ ⟨c, hc⟩
    have e : act g.val (Quot.mk R (1, g • y)) = Quot.mk R (1, y) :=
      Quot.sound (r := R) (eqv.symm ⟨g, rfl⟩)
    have h := hφ g.val (Quot.mk R (1, g • y))
    rw [e, hc, hc] at h
    apply hg
    apply Subtype.ext
    exact mul_right_cancel (h.symm.trans (one_mul c).symm)
