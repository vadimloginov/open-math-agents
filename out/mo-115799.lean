import OMAStatements.S_mo_115799
import Mathlib

-- ID: mo-115799
-- UTC: 2026-12-22T22:21:41Z
-- SHA: 788c73118f5e47a20e818f9496931043ff90016c
-- Model: GPT-6

open CategoryTheory CategoryTheory.Limits OMA.S_mo_115799

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C cat fin homfin eqdec X cs hall good
  have term (A : C) : terminalTest A ↔ Nonempty (IsTerminal A) := by
    constructor
    · intro h
      exact ⟨IsTerminal.ofUniqueHom (fun Z => (h Z).choose)
        (fun Z m => (h Z).choose_spec.2 m trivial)⟩
    · rintro ⟨h⟩ Z
      exact ⟨h.from Z, trivial, fun m _ => h.hom_ext _ _⟩
  have spec (c : ProductCandidate X) : validCandidate c ↔ good c := by
    unfold validCandidate good
    rw [term, term]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h
      exact ⟨BinaryFan.IsLimit.mk _ (fun {Z} a b => (h Z a b).choose)
        (fun {Z} a b => (h Z a b).choose_spec.1.1)
        (fun {Z} a b => (h Z a b).choose_spec.1.2)
        (fun {Z} a b m e f => (h Z a b).choose_spec.2 m ⟨e, f⟩)⟩
    · rintro ⟨h⟩ Z a b
      let t := BinaryFan.mk a b
      have e := h.fac t ⟨WalkingPair.left⟩
      have f := h.fac t ⟨WalkingPair.right⟩
      exact ⟨h.lift t, ⟨e, f⟩, fun m hm =>
        BinaryFan.IsLimit.hom_ext h (hm.1.trans e.symm) (hm.2.trans f.symm)⟩
  unfold factorSearch
  constructor
  · intro c hc
    exact (spec c).mp (of_decide_eq_true (List.find?_some (p := fun d : ProductCandidate X => decide (validCandidate d)) hc))
  · simp only [List.find?_eq_none, hall, forall_const, decide_eq_true_eq, spec, not_exists]
