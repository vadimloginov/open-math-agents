import OMAStatements.S_mo_311019
import Mathlib

-- Problem: mo-311019
-- Upstream: https://mathoverflow.net/questions/311019
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_311019
open OMA.S_mo_311019

theorem dist (P : ForcingPoset) (hc : IsCountablyClosed P) :
    IsCountablyDistributive P := by
  intro D hD p
  let step := fun n x => ((hD n).1 x).choose
  have hs := fun n x => ((hD n).1 x).choose_spec.1
  have hd := fun n x => ((hD n).1 x).choose_spec.2
  let f : Nat → P.P := Nat.rec p step
  obtain ⟨q, hq⟩ := hc f (fun n => hs n (f n))
  exact ⟨q, hq 0, fun n => (hD n).2 (hq (n+1)) (hd n (f n))⟩

theorem finiteMeet (P : ForcingPoset) (k : Nat) (D : Fin k → P.P → Prop)
    (h : ∀ i, IsDenseOpen P (D i)) : IsDense P (fun p => ∀ i, D i p) := by
  induction k with
  | zero => exact fun p => ⟨p, P.le_refl p, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro p
    obtain ⟨q, hq, dq⟩ := ih (fun i => D i.succ) (fun i => h i.succ) p
    obtain ⟨r, hr, dr⟩ := (h 0).1 q
    exact ⟨r, P.le_trans hr hq, Fin.cases dr (fun i => (h i.succ).2 hr (dq i))⟩

theorem fails : ¬ IsCountablyDistributive (colPoset (Nat → Bool)) := by
  intro hd
  let D := fun (n : Nat) (p : List (Nat → Bool)) => n < p.length
  have h : ∀ n, IsDenseOpen (colPoset (Nat → Bool)) (D n) := by
    intro n
    constructor
    · intro (p : List (Nat → Bool))
      let r := List.replicate (n+1) (fun _ : Nat => false)
      exact ⟨p ++ r, ⟨r, rfl⟩, by unfold D; rw [List.length_append, List.length_replicate]; omega⟩
    · rintro (p : List (Nat → Bool)) q ⟨r, rfl⟩ hp
      exact Nat.lt_of_lt_of_le hp (by rw [List.length_append]; exact Nat.le_add_right _ _)
  obtain ⟨q, _, hq⟩ := hd D h []
  exact Nat.lt_irrefl q.length (hq q.length)

end OMA.Aux_mo_311019

open OMA.S_mo_311019 OMA.Aux_mo_311019 in
theorem OMA.solution : type_of% @OMA.S_mo_311019.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, fails, fun hc => fails (dist _ hc)⟩
  · intro P Q π
    constructor
    · intro H h
      have mem (p) (hp : H p) : projFilter π H (π.proj p) :=
        ⟨p, hp, Q.le_refl _⟩
      refine ⟨⟨⟨⟨P.top, h.1.1, Q.le_top _⟩, ?_, ?_⟩, ?_⟩, ?_⟩
      · rintro x y ⟨p, hp, hx⟩ hy
        exact ⟨p, hp, Q.le_trans hx hy⟩
      · rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
        obtain ⟨r, hr, a, b⟩ := h.1.2.2 hp hq
        exact ⟨_, mem r hr, Q.le_trans (π.mono a) hx, Q.le_trans (π.mono b) hy⟩
      · rintro x D ⟨p, hp, hx⟩ hd
        obtain ⟨r, hr, y, dy, ry⟩ := h.2 p
          (fun r => ∃ y, D y ∧ Q.le (π.proj r) y) hp (by
            intro q hq
            obtain ⟨y, hy, dy⟩ := hd _ (Q.le_trans (π.mono hq) hx)
            obtain ⟨r, a, b⟩ := π.lift q y hy
            exact ⟨r, a, y, dy, b⟩)
        exact ⟨y, ⟨r, hr, ry⟩, dy⟩
      · intro ht
        refine ⟨h.1.1, fun hp a => h.1.2.1 hp a, ?_⟩
        intro p q hp hq
        obtain ⟨r, hr, a, b⟩ := h.1.2.2 hp hq
        exact ⟨⟨r, mem r hr⟩, hr, a, b⟩
    · intro G hg H hh
      refine ⟨⟨⟨_, hh.1.1⟩, ?_, ?_⟩, ?_⟩
      · rintro p q ⟨gp, hp⟩ a
        exact ⟨hg.1.2.1 gp (π.mono a), hh.1.2.1 hp a⟩
      · rintro p q ⟨gp, hp⟩ ⟨gq, hq⟩
        obtain ⟨r, hr, a, b⟩ := hh.1.2.2 hp hq
        exact ⟨r.val, ⟨r.property, hr⟩, a, b⟩
      · rintro p D ⟨gp, hp⟩ hd
        obtain ⟨q, hq, dq⟩ := hh.2 _ (fun x => D x.val) hp (by
          intro x hx
          obtain ⟨_, gr, r, a, dr, e⟩ := hg.2 _ (fun y =>
            ∃ r, P.le r x.val ∧ D r ∧ π.proj r = y) x.property (by
              intro y hy
              obtain ⟨s, b, c⟩ := π.lift x.val y hy
              obtain ⟨r, d, dr⟩ := hd s (P.le_trans b hx)
              exact ⟨_, Q.le_trans (π.mono d) c, r, P.le_trans d b, dr, rfl⟩)
          exact ⟨⟨r, e.symm ▸ gr⟩, a, dr⟩)
        exact ⟨q.val, ⟨q.property, hq⟩, dq⟩
  · intro a b hab Q
    refine ⟨⟨fun p i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hab⟩,
      fun h i => h _, rfl, ?_⟩, fun _ _ => rfl⟩
    intro p q h
    let r : ∀ i : Fin b, (Q i).P := fun i =>
      if hi : i.val < a then q ⟨i.val, hi⟩ else p i
    refine ⟨r, ?_, ?_⟩
    · intro i
      unfold r
      split
      · next hi => exact h ⟨i.val, hi⟩
      · exact (Q i).le_refl _
    · intro i
      dsimp [r]
      split
      · exact (Q _).le_refl _
      · next hn => exact False.elim (hn i.isLt)
  · intro P k I τ ht p
    obtain ⟨q, a, h⟩ := finiteMeet P k _ (fun i => (ht i).1) p
    exact ⟨q, a, ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩⟩
  · intro P hc
    refine ⟨dist P hc, ?_⟩
    intro I τ ht p
    obtain ⟨q, a, h⟩ := dist P hc _ (fun i => (ht i).1) p
    exact ⟨q, a, ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩⟩
  · intro g
    constructor
    · intro (p : List (Nat → Bool))
      let x := fun n => !(g n n)
      refine ⟨p ++ [x], ⟨[x], rfl⟩, p.length, x, by rw [List.getElem?_append_right (Nat.le_refl _) , Nat.sub_self]; rfl, ?_⟩
      intro m e
      have he := congrFun e m
      dsimp [x] at he
      cases h : g m m <;> simp [h] at he
    · rintro (p : List (Nat → Bool)) q ⟨r, rfl⟩ ⟨k, x, hk, hx⟩
      exact ⟨k, x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).choose, hk], hx⟩
