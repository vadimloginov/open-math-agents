import OMAStatements.S_mo_290014
import Mathlib

-- Problem: mo-290014
-- Upstream: https://mathoverflow.net/questions/290014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_290014
open OMA.S_mo_290014

def decode (g : List Bool → Bool) : List Bool → List Bool
  | true :: true :: x => List.replicate (x.length ^ 3) (!g x) ++ x
  | false :: false :: x => List.replicate (x.length ^ 3) (g x) ++ x
  | y => y.drop 2

lemma left (g : List Bool → Bool) (z : List Bool) :
    decode g (milovanovF g z) = z := by
  unfold milovanovF
  split
  · next h =>
      cases e : g (Classical.choose h) <;>
        simpa [decode, e] using (Classical.choose_spec h).2.symm
  · split
    · next h =>
        cases e : g (Classical.choose h) <;>
          simpa [decode, e] using (Classical.choose_spec h).2.symm
    · rfl

lemma bound (g : List Bool → Bool) (y : List Bool) :
    (decode g y).length ≤ y.length ^ 3 + y.length := by
  unfold decode
  split
  · simp only [List.length_append, List.length_replicate, List.length_cons]
    gcongr <;> omega
  · simp only [List.length_append, List.length_replicate, List.length_cons]
    gcongr <;> omega
  · rw [List.length_drop]
    omega

lemma uniqueTail (b c : Bool) (x y : List Bool)
    (h : List.replicate (x.length ^ 3) b ++ x = List.replicate (y.length ^ 3) c ++ y) :
    x = y := by
  have he := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at he
  have hl : x.length = y.length := by
    rcases lt_trichotomy x.length y.length with hlt | eq | hgt
    · have : x.length ^ 3 ≤ y.length ^ 3 := Nat.pow_le_pow_left hlt.le _
      omega
    · exact eq
    · have : y.length ^ 3 ≤ x.length ^ 3 := Nat.pow_le_pow_left hgt.le _
      omega
  rw [hl] at h
  have hd (a : Bool) (l : List Bool) (n : Nat) : List.drop n (List.replicate n a ++ l) = l := by
    simpa only [List.length_replicate] using @List.drop_left Bool (List.replicate n a) l
  exact (hd b x _).symm.trans ((congrArg (List.drop (y.length ^ 3)) h).trans (hd c y _))

lemma first (b : Bool) (x : List Bool) (hx : 1 ≤ x.length) :
    (List.replicate (x.length ^ 3) b ++ x).head? = some b := by
  have hp : 0 < x.length ^ 3 := pow_pos hx _
  rw [← Nat.succ_pred_eq_of_pos hp, List.replicate_succ]
  rfl

end OMA.Aux_mo_290014

open OMA.S_mo_290014 OMA.Aux_mo_290014

theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  have inj : Function.Injective (milovanovF g) := Function.LeftInverse.injective (left g)
  refine ⟨inj, fun z => ?_, fun x hx => ?_⟩
  · simpa only [left] using bound g (milovanovF g z)
  · let z := List.replicate (x.length ^ 3) (!g x) ++ x
    have hz : z.head? = some (!g x) := first _ _ hx
    have hf : milovanovF g z = [true, true] ++ x := by
      unfold milovanovF
      split
      · next h =>
          obtain ⟨hy, he⟩ := Classical.choose_spec h
          have ht := uniqueTail _ _ _ _ he
          have hb := congrArg List.head? he
          rw [hz, first _ _ hy] at hb
          simp [← ht, show g x = true by simpa using hb]
      · next h =>
          have hb : (!g x) = true := by
            cases e : (!g x)
            · exact False.elim (h ⟨x, hx, by simp [z, e]⟩)
            · rfl
          have h1 : IsCubicPad true z := ⟨x, hx, by simp [z, hb]⟩
          rw [dif_pos h1]
          have ht := uniqueTail _ _ _ _ (Classical.choose_spec h1).2
          simp [← ht, show g x = false by simpa using hb]
    exact ⟨z, ⟨hf, hz⟩, fun _ he => inj (he.trans hf.symm)⟩
