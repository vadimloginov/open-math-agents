import OMAStatements.S_mo_351067
import Mathlib

-- Problem: mo-351067
-- Upstream: https://mathoverflow.net/questions/351067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_351067
namespace OMA.Aux_mo_351067

def put (i : Nat) (b : Bool) : BraidWord → BraidWord
  | [] => [(i,b)]
  | (j,c) :: t => if i = j ∧ b = !c then t else (i,b) :: (j,c) :: t

lemma red (i : Nat) (b : Bool) (w : BraidWord) :
    freeRed ((i,b) :: w) = put i b (freeRed w) := by
  rw [freeRed]
  cases freeRed w with
  | nil => rfl
  | cons a t => cases a; rfl

inductive Good : BraidWord → Prop where
  | nil : Good []
  | cons {i : Nat} {b : Bool} {w : BraidWord} :
      put i b w = (i,b) :: w → Good w → Good ((i,b) :: w)

lemma good (w : BraidWord) : Good (freeRed w) := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [red]
    generalize freeRed w = v at *
    cases ih with
    | nil => exact .cons rfl .nil
    | @cons j c t h ht =>
      by_cases e : i = j ∧ b = !c
      · simpa only [put, if_pos e] using ht
      · have he : put i b ((j,c) :: t) = (i,b) :: (j,c) :: t := by
          rw [put, if_neg e]
        rw [he]
        exact .cons he (.cons h ht)

lemma cancel (i : Nat) (b : Bool) (w : BraidWord) :
    freeRed ((i,b) :: (i,!b) :: w) = freeRed w := by
  rw [red, red]
  have h := good w
  generalize freeRed w = v at *
  cases h with
  | nil => simp [put]
  | @cons j c t he _ =>
    by_cases e : i = j ∧ (!b) = !c
    · rw [put, if_pos e]
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact he
    · rw [put, if_neg e]
      simp [put]

lemma prefixRed (u v w : BraidWord) (h : freeRed v = freeRed w) :
    freeRed (u ++ v) = freeRed (u ++ w) := by
  induction u with
  | nil => exact h
  | cons a u ih => cases a; simp only [List.cons_append, red, ih]

lemma join {k l : Nat} {u v w : BraidWord} (p : R2Path k u v) (q : R2Path l v w) :
    R2Path (l + k) u w := by
  induction p with
  | nil => exact q
  | cons s _ ih => exact .cons s (ih q)

lemma rev {k : Nat} {u v : BraidWord} (p : R2Path k u v) : R2Path k v u := by
  induction p with
  | nil => exact .nil _
  | @cons k x y z s _ ih =>
    have t : R2Step y x := by
      cases s
      · exact .del _ _ _ _
      · exact .add _ _ _ _
    rw [Nat.add_comm k 1]
    exact join ih (.cons t (.nil _))

lemma liftPath (a : BraidLetter) {k : Nat} {u v : BraidWord} (p : R2Path k u v) :
    R2Path k (a :: u) (a :: v) := by
  induction p with
  | nil => exact .nil _
  | cons s _ ih =>
    refine .cons ?_ ih
    cases s with
    | add u v i b => exact .add (a :: u) v i b
    | del u v i b => exact .del (a :: u) v i b

lemma reduce (w : BraidWord) :
    ∃ k, R2Path k w (freeRed w) ∧ 2*k + (freeRed w).length = w.length := by
  induction w with
  | nil => exact ⟨0, .nil _, rfl⟩
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    obtain ⟨k,p,h⟩ := ih
    rw [red]
    by_cases e : put i b (freeRed w) = (i,b) :: freeRed w
    · rw [e]
      exact ⟨k, liftPath _ p, by simp only [List.length_cons]; omega⟩
    generalize freeRed w = v at *
    cases v with
    | nil => exact (e rfl).elim
    | cons a t =>
      obtain ⟨j,c⟩ := a
      rw [put] at e ⊢
      split
      next eq =>
        obtain ⟨rfl,rfl⟩ := eq
        refine ⟨1+k, join (liftPath _ p) (.cons ?_ (.nil _)), ?_⟩
        · simpa using R2Step.del [] t i (!c)
        · simp only [List.length_cons] at *
          omega
      next hn => exact (e (if_neg hn)).elim

lemma bounds {k : Nat} {u v : BraidWord} (p : R2Path k u v) :
    freeRed u = freeRed v ∧ Int.natAbs ((v.length : Int) - u.length) ≤ 2*k := by
  induction p with
  | nil => simp
  | cons s _ ih =>
    cases s with
    | add u v i b =>
      refine ⟨(prefixRed u _ _ (cancel i b v)).symm.trans ih.1, ?_⟩
      simp only [List.length_append, List.length_cons] at *
      omega
    | del u v i b =>
      refine ⟨(prefixRed u _ _ (cancel i b v)).trans ih.1, ?_⟩
      simp only [List.length_append, List.length_cons] at *
      omega

lemma wr (u v : BraidWord) :
    braidWrithe (u ++ v) = braidWrithe u + braidWrithe v := by
  induction u with
  | nil => simp [braidWrithe]
  | cons a u ih =>
    obtain ⟨i,b⟩ := a
    cases b <;> simp [braidWrithe, ih] <;> omega

lemma third {u v : BraidWord} (s : R3Step u v) :
    u.length = v.length ∧ braidWrithe u = braidWrithe v ∧ (IsPositive u ↔ IsPositive v) := by
  cases s with
  | braid u v i b =>
    cases b <;> simp [wr, braidWrithe, IsPositive, or_imp, forall_and]
  | comm u v i j b c _ =>
    cases b <;> cases c <;> simp [wr, braidWrithe, IsPositive, or_imp, forall_and]

end OMA.Aux_mo_351067
open OMA.Aux_mo_351067

theorem OMA.solution : type_of% @OMA.S_mo_351067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ms x y p
    induction p with
    | nil => simp [countR1, countR2]
    | cons s _ ih =>
      cases s <;> simp only [DiagState.writhe, DiagState.crossings, countR1, countR2] at * <;>
        omega
  · intro ms x y p
    induction p with
    | nil => simp [countLinkR2]
    | cons s _ ih =>
      cases s <;> simp only [LinkState.twiceLk, LinkState.mixed, countLinkR2] at * <;>
        omega
  · intro u v
    refine ⟨?_, fun _ p => bounds p⟩
    intro e
    obtain ⟨k,p,h⟩ := reduce u
    obtain ⟨l,q,g⟩ := reduce v
    rw [e] at p h ⊢
    exact ⟨l+k, join p (rev q), by omega⟩
  · intro u v p
    induction p with
    | nil => simp
    | cons s _ ih =>
      obtain ⟨a,b,c⟩ := third s
      exact ⟨a.trans ih.1, b.trans ih.2.1, c.trans ih.2.2⟩
