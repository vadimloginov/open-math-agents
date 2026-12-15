import OMAStatements.S_mo_355552
import Mathlib

-- Problem: mo-355552
-- Upstream: https://mathoverflow.net/questions/355552
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_355552

namespace OMA.Aux_mo_355552

theorem cancel {m : Nat} (a b : Fin m → Bool) :
    charMul a b = charOne m ↔ a = b := by
  constructor
  · intro h
    funext i
    have e : xor (a i) (b i) = false := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at e ⊢
  · rintro rfl
    funext i
    change xor (a i) (a i) = false
    cases a i <;> rfl

theorem generic {m : Nat} (xs : List (Fin m → Bool)) :
    IsGloballyGeneric xs → SatisfiesArthurMult xs := by
  induction xs with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro h
    apply (cancel a (globalProd xs)).mpr
    exact (h a (by simp)).trans (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))).symm

end OMA.Aux_mo_355552

open OMA.Aux_mo_355552

theorem OMA.solution : type_of% @OMA.S_mo_355552.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m
    refine ⟨fun a => (cancel a a).mpr rfl, ?_, ?_, generic⟩
    · intro a b
      funext i
      unfold charMul
      cases a i <;> cases b i <;> rfl
    · intro a b c
      funext i
      unfold charMul
      cases a i <;> cases b i <;> cases c i <;> rfl
  · intro m n hm hn
    let a : Fin m → Bool := fun _ => true
    let xs := a :: List.replicate (n - 2) (charOne m)
    refine ⟨globalProd xs :: xs, ?_, (cancel _ _).mpr rfl, ?_⟩
    · simp only [xs, List.length_cons, List.length_replicate]
      omega
    · intro h
      have e := h a (by simp [xs])
      have bad : true = false := congrFun e ⟨0, hm⟩
      contradiction
  · intro xs a _
    funext i
    exact Fin.elim0 i
  · intro m xs hl h
    cases xs with
    | nil => simp [IsGloballyGeneric]
    | cons a xs =>
      cases xs with
      | nil =>
        have e := (cancel a (charOne m)).mp h
        simp [IsGloballyGeneric, e]
      | cons b ys => simp at hl
  · intro m xs
    exact ⟨(cancel _ _).mpr rfl, fun a h => (cancel a (globalProd xs)).mp h⟩
