import OMAStatements.S_mo_468034
import Mathlib

-- Problem: mo-468034
-- Upstream: https://mathoverflow.net/questions/468034
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_468034

theorem OMA.solution : type_of% @OMA.S_mo_468034.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y G inst s a b K H L hb hs hh hH hw
    have quotient (D : Y) (f g : G) : b D (f / g) = b D f - b D g := by
      have h := hb D (f / g) g
      rw [div_mul_cancel] at h
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      refine ⟨v / u, fun D => ?_⟩
      dsimp only
      rw [quotient]
      omega
    · obtain ⟨w, ⟨f, hf⟩, hw⟩ := hw
      refine ⟨fun D => w D - H D, ?_, f, ?_⟩
      · rintro _ ⟨P, rfl⟩
        dsimp only
        rw [hw, hH, sub_self]
      · intro D
        dsimp only
        rw [← hf D]
        omega
    · rintro E F he hf ⟨u, hu⟩ ⟨v, hv⟩
      have diff (D : Y) : b D (u / v) = E D - F D := by
        rw [quotient, ← hu D, ← hv D]
        omega
      have h := hh (u / v) (by
        intro P
        rw [← hs, diff, he _ ⟨P, rfl⟩, hf _ ⟨P, rfl⟩, sub_self])
      funext D
      exact sub_eq_zero.mp ((diff D).symm.trans (h D))
  · intro R inst d hd w u hw
    obtain ⟨ha, hm, ht⟩ := hw
    let z : Fin d := ⟨0, hd⟩
    let B : Fin d → Fin d → R := stdBasis d
    let T := fun (s : Finset (Fin d)) (j : Fin d) =>
      if j ∈ s then blowupPullback u j else B j
    have step (s : Finset (Fin d)) (hz : z ∉ s) :
        w (T s) = u z ^ s.card * w B := by
      induction s using Finset.induction_on with
      | empty => simp [T]
      | @insert i s hi ih =>
        simp only [Finset.mem_insert, not_or] at hz
        have hn : i.val ≠ 0 := fun h => hz.1 (Fin.ext h.symm)
        have ins : T (insert i s) = updateSlot (T s) i
            (vecAdd (vecSmul (u i) (B z)) (vecSmul (u z) (B i))) := by
          funext j
          by_cases h : j = i
          · subst j
            simp [T, updateSlot, blowupPullback, hn, B, z]
          · simp [T, updateSlot, h]
        have orig : updateSlot (T s) i (B i) = T s := by
          funext j
          by_cases h : j = i
          · subst j
            simp [updateSlot, T, hi]
          · simp [updateSlot, h]
        have zero : w (updateSlot (T s) i (B z)) = 0 := by
          apply ht _ z i hz.1
          simp [updateSlot, hz.1, T, hz.2]
        rw [ins, ha, hm, hm, zero, orig, ih hz.2, Finset.card_insert_of_notMem hi,
          pow_succ', mul_zero, zero_add, mul_assoc]
    have all : T (Finset.univ.erase z) = blowupPullback u := by
      funext j
      by_cases h : j = z
      · subst j
        simp [T, blowupPullback, z, B]
      · simp [T, h]
    rw [← all, step _ (Finset.notMem_erase _ _), Finset.card_erase_of_mem
      (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  · rintro R M N inst add act b e hb ⟨hl, hr, he⟩ ⟨g, hg⟩ x y
    obtain ⟨r, rfl⟩ := hg x
    obtain ⟨s, rfl⟩ := hg y
    rw [hl, hr, he, hb, hb]
