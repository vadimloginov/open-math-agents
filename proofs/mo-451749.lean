import OMAStatements.S_mo_451749
import Mathlib

-- Problem: mo-451749
-- Upstream: https://mathoverflow.net/questions/451749
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_451749

namespace OMA.Aux_mo_451749

lemma step (a b : ℤ) :
    pendantLine.Adj (some a) (some b) ↔ a + 1 = b ∨ b + 1 = a := by
  simp [pendantLine]

lemma reach (v : Option ℤ) : pendantLine.Reachable (some 0) v := by
  cases v with
  | none => exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | some a =>
    induction a using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i ih => exact ih.trans ((step _ _).mpr (Or.inl (by omega))).reachable
    | pred i ih => exact ih.trans ((step _ _).mpr (Or.inr (by omega))).reachable

def shift (c : ℤ) : SimpleGraph.Hom lineGraph pendantLine where
  toFun x := some (x + c)
  map_rel' := by
    intro x y h
    change x + 1 = y ∨ y + 1 = x at h
    exact (step (x + c) (y + c)).mpr (by omega)

lemma back (c : ℤ) (r : ℕ) (a : ℤ) (v : Option ℤ) (ha : (r : ℤ) < a)
    (h : v ∈ ball pendantLine (some a) r) :
    ∃ b : ℤ, v = some b ∧ b - c ∈ ball lineGraph (a - c) r := by
  induction r generalizing a with
  | zero =>
    obtain ⟨p, hp⟩ := h
    cases p with
    | nil => exact ⟨a, rfl, .nil, le_rfl⟩
    | cons => simp at hp
  | succ r ih =>
    obtain ⟨p, hp⟩ := h
    cases p with
    | nil => exact ⟨a, rfl, .nil, Nat.zero_le _⟩
    | cons hadj p =>
      rw [SimpleGraph.Walk.length_cons] at hp
      rename_i u
      obtain ⟨d, hd, he⟩ : ∃ d : ℤ, u = some d ∧ (a + 1 = d ∨ d + 1 = a) := by
        rcases hadj with ⟨x, y, hx, hy, hxy⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
        · exact ⟨y, hy, by rw [Option.some.inj hx]; exact hxy⟩
        · cases hx
        · have := Option.some.inj hx
          omega
      subst_vars
      obtain ⟨b, hb, q, hq⟩ := ih d (by omega) ⟨p, by omega⟩
      have e : lineGraph.Adj (a - c) (d - c) := by
        change a - c + 1 = d - c ∨ d - c + 1 = a - c
        omega
      exact ⟨b, hb, .cons e q, by rw [SimpleGraph.Walk.length_cons]; omega⟩

end OMA.Aux_mo_451749

open OMA.Aux_mo_451749

theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  refine ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | none =>
      apply (Set.finite_singleton (some (0 : ℤ))).subset
      intro w h
      simpa [SimpleGraph.mem_neighborSet, pendantLine] using h
    | some a =>
      apply (show ({none, some (a - 1), some (a + 1)} : Set (Option ℤ)).Finite by simp).subset
      intro w h
      cases w with
      | none => simp
      | some b =>
        have hab := (step a b).mp h
        simp
        omega
  · intro r
    let c : ℤ := r + 1
    refine ⟨some c, ?_⟩
    let f : ball lineGraph 0 r → ball pendantLine (some c) r := fun x =>
      ⟨some (x.val + c), by
        obtain ⟨p, hp⟩ := x.property
        have h : (shift c) 0 = some c := by change some (0 + c) = _; simp
        rw [← h]
        exact ⟨p.map (shift c), le_trans (SimpleGraph.Walk.length_map (shift c) p).le hp⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · intro x y h
        exact Subtype.ext (add_right_cancel (Option.some.inj (congrArg Subtype.val h)))
      · intro y
        obtain ⟨b, hb, hm⟩ := back c r c y.val (by dsimp [c]; omega) y.property
        rw [sub_self] at hm
        refine ⟨⟨b - c, hm⟩, Subtype.ext ?_⟩
        change some (b - c + c) = y.val
        rw [sub_add_cancel, hb]
    let e := Equiv.ofBijective f bij
    refine ⟨e.symm, ?_, ?_⟩
    · let z : ball lineGraph 0 r := ⟨0, .nil, Nat.zero_le _⟩
      suffices e.symm ⟨some c, .nil, Nat.zero_le r⟩ = z from congrArg Subtype.val this
      apply e.symm_apply_eq.mpr
      apply Subtype.ext
      change some c = some (0 + c)
      simp
    · intro x y
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply, e.symm_apply_apply]
      change pendantLine.Adj (some (a.val + c)) (some (b.val + c)) ↔
        a.val + 1 = b.val ∨ b.val + 1 = a.val
      rw [step]
      omega
  · rintro v ⟨e, root, adj⟩
    let B := ball pendantLine (some 0) 1
    let o : B := ⟨some 0, .nil, Nat.zero_le _⟩
    let x : B := ⟨none, .cons (Or.inr (Or.inr ⟨rfl, rfl⟩)) .nil, le_rfl⟩
    let y : B := ⟨some 1, .cons ((step _ _).mpr (by decide)) .nil, le_rfl⟩
    let z : B := ⟨some (-1), .cons ((step _ _).mpr (by decide)) .nil, le_rfl⟩
    have near (w : B) (h : pendantLine.Adj (some 0) w.val) :
        v + 1 = (e w).val ∨ (e w).val + 1 = v := by
      have hw := (adj o w).mp h
      change (e o).val = v at root
      rw [root] at hw
      exact hw
    have hx := near x (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hy := near y ((step 0 1).mpr (by decide))
    have hz := near z ((step 0 (-1)).mpr (by decide))
    have sep (a b : B) (h : a.val ≠ b.val) : (e a).val ≠ (e b).val :=
      fun he => h (congrArg Subtype.val (e.injective (Subtype.ext he)))
    have hxy := sep x y (by decide)
    have hxz := sep x z (by decide)
    have hyz := sep y z (by decide)
    omega
