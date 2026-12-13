import OMAStatements.S_mo_485136
import Mathlib

-- Problem: mo-485136
-- Upstream: https://mathoverflow.net/questions/485136
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_485136
namespace OMA.Aux_mo_485136

def D (u v : Vec2) := u.x * v.y - u.y * v.x

def propSet : Setoid Vec2 where
  r := vec2Rel
  iseqv := by
    refine ⟨fun u => by unfold vec2Rel; ring, ?_, ?_⟩
    · intro u v h
      unfold vec2Rel at *
      linear_combination -h
    · intro u v w h g
      unfold vec2Rel at *
      rcases v.nz with e | e
      · apply mul_left_cancel₀ e
        linear_combination u.x * g + w.x * h
      · apply mul_left_cancel₀ e
        linear_combination u.y * g + w.y * h

lemma eqRel {u v : Vec2} (h : mkP1 u = mkP1 v) : vec2Rel u v :=
  @Quotient.exact _ propSet u v h

lemma dn {u v : Vec2} (h : mkP1 u ≠ mkP1 v) : D u v ≠ 0 :=
  fun e => h (Quot.sound (sub_eq_zero.mp e))

lemma refs : pZero ≠ pInf ∧ pZero ≠ pOne ∧ pInf ≠ pOne := by
  unfold pZero pInf pOne
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e := eqRel h <;> norm_num [vec2Rel] at e

lemma triple (p q r : P1) (h : p ≠ q) (g : p ≠ r) (f : q ≠ r) :
    ∃ A : GL2Int, gl2Act A p = pZero ∧ gl2Act A q = pInf ∧ gl2Act A r = pOne := by
  induction p using Quot.inductionOn with | _ u =>
  induction q using Quot.inductionOn with | _ v =>
  induction r using Quot.inductionOn with | _ w =>
  refine ⟨⟨D u w * v.y, -(D u w * v.x), D v w * u.y, -(D v w * u.x), ?_⟩, ?_, ?_, ?_⟩
  · convert mul_ne_zero (mul_ne_zero (dn g) (dn f)) (dn (Ne.symm h)) using 1
    unfold D
    ring
  all_goals apply Quot.sound; dsimp [vec2Rel, gl2Vec, D]; ring

lemma rigid (A : GL2Int) (h : gl2Act A pZero = pZero)
    (g : gl2Act A pInf = pInf) (f : gl2Act A pOne = pOne) (x : P1) :
    gl2Act A x = x := by
  have a := eqRel (u := gl2Vec A ⟨1,0,by decide⟩) (v := ⟨1,0,by decide⟩) h
  have b := eqRel (u := gl2Vec A ⟨0,1,by decide⟩) (v := ⟨0,1,by decide⟩) g
  have c := eqRel (u := gl2Vec A ⟨1,1,by decide⟩) (v := ⟨1,1,by decide⟩) f
  simp [vec2Rel, gl2Vec] at a b c
  induction x using Quot.inductionOn with | _ u =>
  apply Quot.sound
  simp [vec2Rel, gl2Vec, ← a, b] at c ⊢
  rw [c]
  ring

def adj (A : GL2Int) : GL2Int :=
  ⟨A.d, -A.b, -A.c, A.a, by convert A.det_nz using 1; ring⟩

lemma cancel (A : GL2Int) (x : P1) : gl2Act (adj A) (gl2Act A x) = x := by
  induction x using Quot.inductionOn with | _ u =>
  apply Quot.sound
  dsimp [vec2Rel, gl2Vec, adj]
  ring

lemma move (p q s t : P1) (h : p ≠ q) (g : s ≠ t) :
    ∃ A : GL2Int, gl2Act A p = s ∧ gl2Act A q = t := by
  induction p using Quot.inductionOn with | _ u =>
  induction q using Quot.inductionOn with | _ v =>
  induction s using Quot.inductionOn with | _ w =>
  induction t using Quot.inductionOn with | _ z =>
  refine ⟨⟨w.x*v.y-z.x*u.y, z.x*u.x-w.x*v.x,
    w.y*v.y-z.y*u.y, z.y*u.x-w.y*v.x, ?_⟩, ?_, ?_⟩
  · convert mul_ne_zero (dn h) (dn g) using 1
    unfold D
    ring
  all_goals apply Quot.sound; dsimp [vec2Rel, gl2Vec]; ring

lemma invariant (n : Nat) (A : GL2Int) (cfg : QuotConfig n) :
    (∀ p : P1, mult (fun i => gl2Act A (cfg i)) (gl2Act A p) = mult cfg p) ∧
    (IsQuotStrictlySemistable (fun i => gl2Act A (cfg i)) ↔ IsQuotStrictlySemistable cfg) := by
  have inj := Function.LeftInverse.injective (cancel A)
  have sur : Function.Surjective (gl2Act A) := by
    intro x
    refine ⟨gl2Act (adj A) x, ?_⟩
    simpa [adj] using cancel (adj A) x
  have e : ∀ p : P1, mult (fun i => gl2Act A (cfg i)) (gl2Act A p) = mult cfg p := by
    intro p
    unfold mult
    congr 1
    funext i
    exact decide_eq_decide.mpr inj.eq_iff
  refine ⟨e, ?_⟩
  unfold IsQuotStrictlySemistable IsQuotSemistable IsQuotStable
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun p => by rw [← e]; exact h _, fun f => g (sur.forall.mpr fun p => by rw [e]; exact f _)⟩
  · rintro ⟨h,g⟩
    exact ⟨sur.forall.mpr fun p => by rw [e]; exact h _, fun f => g fun p => by rw [← e]; exact f _⟩

lemma compl {n : Nat} (S : Fin n → Bool) :
    cardBool (fun i => !(S i)) + cardBool S = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [cardBool]
    split_ifs <;> first | omega | simp_all

lemma emptyCount (n : Nat) : cardBool (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cardBool]; exact ih

lemma balanced {m : Nat} {S : Fin (2*m) → Bool} {cfg : QuotConfig (2*m)}
    (h : IsPolystableBalanced cfg S) : IsQuotStrictlySemistable cfg := by
  obtain ⟨hs,p,q,hpq,hc⟩ := h
  have ep : mult cfg p = m := by
    simpa [mult, hc, Ne.symm hpq] using hs
  refine ⟨?_, fun f => by have := f p; omega⟩
  intro x
  by_cases a : p = x
  · subst x; omega
  by_cases b : q = x
  · subst x
    have e : mult cfg q = cardBool (fun i => !(S i)) := by
      unfold mult
      congr 1
      funext i
      rw [hc]
      cases S i <;> simp [hpq]
    have := compl S
    omega
  · have e : mult cfg x = 0 := by
      rw [← emptyCount (2*m)]
      unfold mult
      congr 1
      funext i
      rw [hc]
      cases S i <;> simp [a,b]
    omega

lemma chooseEq (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]

open Finset

lemma splitSum (m k : Nat) :
    2 * (sssSplitCountAux m k : ℤ) =
    (∑ i ∈ range (k+1), ((2*m).choose i : ℤ)) +
    (-1 : ℤ)^m * ∑ i ∈ range (k+1), (-1 : ℤ)^i * (2*m).choose i := by
  have sign (i : Nat) : (-1 : ℤ)^i = if i % 2 = 0 then 1 else -1 := by
    rw [← Nat.mod_add_div i 2, pow_add, pow_mul]
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;> simp [h]
  induction k with
  | zero =>
    simp [sssSplitCountAux, binom, sign m]
    split <;> norm_num
  | succ k ih =>
    rw [sssSplitCountAux, chooseEq, Nat.cast_add, mul_add, ih,
      sum_range_succ _ (k+1), sum_range_succ _ (k+1), sign m, sign (k+1)]
    split_ifs <;> omega

lemma count (m : Nat) (hm : 1 ≤ m) :
    sssSplitCount m = 2 ^ (2*m-1) ∧ sssSplitCount m / 2 = 2 ^ (2*m-2) := by
  have h := splitSum m (2*m)
  rw [Int.alternating_sum_range_choose_of_ne (by omega), mul_zero, add_zero,
    ← Nat.cast_sum, Nat.sum_range_choose] at h
  have e : 2 * sssSplitCount m = 2 ^ (2*m) := by exact_mod_cast h
  rw [show 2*m = (2*m-2)+1+1 by omega, pow_succ, pow_succ] at e
  rw [show 2*m-1 = (2*m-2)+1 by omega, pow_succ]
  omega

lemma six : ∃ cfg : QuotConfig 6, IsQuotStrictlySemistable cfg := by
  let S : Fin (2*3) → Bool := fun i => decide (i.val < 3)
  exact ⟨fun i => if S i then pZero else pInf,
    balanced (m := 3) (S := S) ⟨by decide, pZero, pInf, refs.1, fun _ => rfl⟩⟩

end OMA.Aux_mo_485136

open OMA.Aux_mo_485136

theorem OMA.solution : type_of% @OMA.S_mo_485136.main := by
  refine ⟨?_, ?_, ?_, ⟨six, by decide, by decide⟩,
    ⟨refs, triple, rigid, invariant⟩, ?_, ?_, by decide, count, by decide⟩
  · intro m
    constructor
    · intro r k
      unfold IsStrictlySemistablePair
      omega
    · intro cfg h p
      specialize h p
      omega
  · intro m _
    constructor
    · intro r k
      unfold IsStrictlySemistablePair
      omega
    · intro cfg
      constructor
      · rintro ⟨h,g⟩
        unfold IsQuotStable at g
        push Not at g
        obtain ⟨p,hp⟩ := g
        exact ⟨h,p,by have := h p; omega⟩
      · rintro ⟨h,p,hp⟩
        exact ⟨h,fun g => by have := g p; omega⟩
  · intro m r k hm h
    unfold IsStrictlySemistablePair at h
    unfold stratumCodim stratumDim homDim
    omega
  · intro m S c d _ h g
    refine ⟨balanced h, ?_⟩
    obtain ⟨_,p,q,hpq,hc⟩ := h
    obtain ⟨_,s,t,hst,hd⟩ := g
    obtain ⟨A,a,b⟩ := move p q s t hpq hst
    refine ⟨A, fun i => ?_⟩
    rw [hc, hd]
    split <;> assumption
  · intro n hn
    unfold moduliDim
    omega
