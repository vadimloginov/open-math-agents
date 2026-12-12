import OMAStatements.S_mo_292291
import Mathlib

-- Problem: mo-292291
-- Upstream: https://mathoverflow.net/questions/292291
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_292291

namespace OMA.Aux_mo_292291

variable {X P : Type} [AddCommGroup P] {d : P → Int}
  {i : X → PicOne d} {j : PicOne d → X}

lemma inj (h : IsAbelJacobiIso d i j) {x y : X}
    (he : (i x).1 = (i y).1) : x = y :=
  (Function.LeftInverse.injective h.1) (Subtype.ext he)

lemma coord (h : IsAbelJacobiIso d i j) (hd : IsGradedPic d)
    (x : X) (g : PicZero d) :
    (i (picAction hd i j x g)).1 = (i x).1 + g.1 := by
  unfold picAction
  erw [h.2]

def diff (hd : IsGradedPic d) (k : X → PicOne d) (x y : X) : PicZero d :=
  ⟨(k y).1 - (k x).1, by
    have H := hd ((k y).1 - (k x).1) (k x).1
    rw [sub_add_cancel, (k y).2, (k x).2] at H
    omega⟩

end OMA.Aux_mo_292291

open OMA.Aux_mo_292291

theorem OMA.solution : type_of% @OMA.S_mo_292291.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X P inst d hd i j h
    have left (x : X) (g : PicZero d) :
        diff hd i x (picAction hd i j x g) = g := by
      apply Subtype.ext
      simp only [diff, coord h]
      abel
    have right (x y : X) : picAction hd i j x (diff hd i x y) = y := by
      apply inj h
      rw [coord h]
      simp only [diff]
      abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      apply inj h
      rw [coord h]
      simp only [picZeroZero, add_zero]
    · intro x g k
      apply inj h
      simp only [coord h, add_assoc]
      rfl
    · refine ⟨fun p => (p.1, diff hd i p.1 p.2), fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
      · rintro ⟨x, g⟩
        exact Prod.ext rfl (left x g)
      · rintro ⟨x, y⟩
        exact Prod.ext rfl (right x y)
    · intro x y
      refine ⟨diff hd i x y, right x y, ?_⟩
      intro g hg
      rw [← hg, left]
    · intro act ha
      funext x g
      apply inj h
      rw [ha, coord h]
  · intro X Y P Q instP instQ d D hd hD i j k l f F h H hadd hc hf x g
    let u : PicZero D := ⟨F g.1, (hc g.1).trans g.2⟩
    have he : f (picAction hd i j x g) = picAction hD k l (f x) u := by
      apply inj H
      erw [hf, coord h, hadd, coord H, hf]
    exact ⟨he, Prod.ext rfl he⟩
  · intro X P inst d hd i j h e
    let op := fun x y => picAction hd i j x (diff hd i e y)
    refine ⟨diff hd i e, op, fun _ => rfl, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      apply Subtype.ext
      simp only [diff, coord h]
      abel
    · intro y
      apply inj h
      rw [coord h]
      simp only [diff]
      abel
    · intro y
      apply inj h
      simp only [op, coord h]
      simp only [diff]
      abel
    · intro x y
      apply inj h
      simp only [op, coord h]
      simp only [diff]
      abel
    · intro x y z
      apply inj h
      simp only [op, coord h]
      simp only [diff]
      erw [coord h]
      dsimp only
      abel
    · intro y
      refine ⟨picAction hd i j e (diff hd i y e), ?_⟩
      apply inj h
      simp only [op, coord h]
      simp only [diff]
      erw [coord h]
      dsimp only
      abel
    · intro g k
      apply inj h
      simp only [op, coord h]
      simp only [diff, picZeroAdd, coord h]
      abel
