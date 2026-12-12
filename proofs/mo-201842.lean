import OMAStatements.S_mo_201842
import Mathlib

-- Problem: mo-201842
-- Upstream: https://mathoverflow.net/questions/201842
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_201842
open OMA.S_mo_201842

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {f : A → B} {g : B → C}

lemma zeroMap (h : IsAddHom f) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [add_zero, ← h, zero_add]

lemma inj (h : IsAddHom g) (ex : IsExactAt f g) (z : ∀ a, f a = 0) :
    ∀ x y, g x = g y → x = y := by
  let G : B →+ C := ⟨⟨g, zeroMap h⟩, h⟩
  intro x y he
  change G x = G y at he
  have hz : G (x - y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨a, ha⟩ := (ex _).mp hz
  exact sub_eq_zero.mp (ha.symm.trans (z a))

lemma onto (ex : IsExactAt f g) (z : IsSubsingletonGroup C) :
    ∀ b, ∃ a, f a = b := fun b => (ex b).mp (z _)

lemma composeIso (hf : IsGroupIso f) (hg : IsGroupIso g) :
    IsGroupIso (fun x => g (f x)) := by
  refine ⟨fun x y => by dsimp only; rw [hf.1, hg.1], fun x y h => hf.2.1 _ _ (hg.2.1 _ _ h), ?_⟩
  intro b
  obtain ⟨y, rfl⟩ := hg.2.2 b
  obtain ⟨x, rfl⟩ := hf.2.2 y
  exact ⟨x, rfl⟩

end OMA.Aux_mo_201842

open OMA.S_mo_201842 OMA.Aux_mo_201842

theorem OMA.solution : type_of% @OMA.S_mo_201842.main := by
  intro c H E hH hE α β δ hc les fib base sur
  obtain ⟨ha, hb, hd, ia, ab, bd, da⟩ := les
  obtain ⟨e0, emid, etop⟩ := fib
  have pos (m : ℤ) (hm : 1 ≤ m) : IsGroupIso (α m 0) :=
    ⟨ha _ _, ia _, onto (ab _ _) (e0 m hm)⟩
  have neg (m : ℤ) (hm : m ≤ 0) : IsShortExact (α m 0) (β m 0) :=
    ⟨ha _ _, hb _ _, ia _, ab _ _, fun e => sur m e hm⟩
  have van (k : ℤ) (i : ℕ) (hi : 1 ≤ i) :
      k < (c : ℤ) ∨ i ≠ c - 1 → IsSubsingletonGroup (H k i) := by
    refine Int.induction_on k (fun _ => base i hi) ?_ ?_
    · intro n ih hk
      have ez : IsSubsingletonGroup (E (↑n + 1) i) := by
        by_cases he : i = c - 1
        · subst i
          exact etop _ (by omega)
        exact emid _ _ hi he
      have prev : IsSubsingletonGroup (H (↑n + 1 - 1) i) := by
        rw [add_sub_cancel_right]
        exact ih (by omega)
      intro x
      obtain ⟨y, rfl⟩ := onto (ab _ _) ez x
      rw [prev y, zeroMap (ha _ _)]
    · intro n ih _
      have prev := ih (by omega)
      cases i with
      | zero => omega
      | succ j =>
        intro x
        obtain ⟨y, rfl⟩ := (da (-↑n) j x).mp (prev _)
        apply (bd _ _ y).mpr
        by_cases hj : j = 0
        · subst j
          exact sur _ _ (by omega)
        have ez : IsSubsingletonGroup (E (-↑n) j) := by
          by_cases he : j = c - 1
          · subst j
            exact etop _ (by omega)
          exact emid _ _ (by omega) he
        exact ⟨0, (zeroMap (hb _ _)).trans (ez y).symm⟩
  have step (m : ℤ) (hm : (c : ℤ) ≤ m) :
      IsShortExact (α m (c - 1)) (β m (c - 1)) := by
    refine ⟨ha _ _, hb _ _, ?_, ab _ _, onto (bd _ _) (van _ _ (by omega) (by omega))⟩
    rw [show c - 1 = c - 2 + 1 by omega]
    apply inj (ha _ _) (da _ _)
    have ez : IsSubsingletonGroup (E m (c - 2)) := by
      by_cases h : c - 2 = 0
      · rw [h]
        exact e0 _ (by omega)
      exact emid _ _ (by omega) (by omega)
    intro x
    rw [ez x, zeroMap (hd _ _)]
  refine ⟨?_, fun k i hk hi => van k i hi (by omega),
    fun k i hi he => van k i hi (.inr he),
    ⟨pos _ le_rfl, fun i hi => van _ i hi (by omega), neg _ le_rfl,
      fun i hi => van _ i hi (by omega), neg⟩, step,
    hb _ _, inj (hb _ _) (ab _ _) ?_, (step _ le_rfl).2.2.2.2⟩
  · intro n
    induction n with
    | zero => exact ⟨id, fun _ _ => rfl, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
    | succ n ih =>
      have prev : ∃ f : H 0 0 → H (↑(n + 1 : ℕ) - 1) 0, IsGroupIso f := by
        rw [show (↑(n + 1 : ℕ) : ℤ) - 1 = ↑n by omega]
        exact ih
      obtain ⟨f, hf⟩ := prev
      exact ⟨_, composeIso hf (pos _ (by omega))⟩
  · intro x
    rw [van (↑c - 1) (c - 1) (by omega) (by omega) x, zeroMap (ha _ _)]
