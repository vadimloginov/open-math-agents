import OMAStatements.S_mo_340179_growth
import Mathlib

-- ID: mo-340179-growth
-- UTC: 2026-12-23T00:03:22Z
-- Source: 2fda0b3d2742fe22b779daae02a3a1615465b380
-- Model: GPT-6
-- The two positive-tolerance growth bounds remain open in this file.
open OMA.S_mo_340179_growth.Helfgott Finset

theorem OMA.partial_1 (n : ℕ) (hn : 3 ≤ n) : N 0 n = 2 ∧ C 0 n = 0 := by
  obtain _ | n := n
  · omega
  classical
  let r : Equiv.Perm (Fin (n+1)) := Fin.revPerm
  have rv (x : Fin (n+1)) : (r x).val = n + 1 - 1 - x.val := by simp [r, Fin.val_rev]
  have cl (p : Equiv.Perm (Fin (n+1))) (hp : Admissible 0 p) : p = 1 ∨ p = r := by
    have step (i j : Fin (n+1)) (h : j.val = i.val + 1) :
        (p j).val ≤ (p i).val + 1 ∧ (p i).val ≤ (p j).val + 1 := by
      have ne : p i ≠ p j := p.injective.ne (by omega)
      have a := hp {i,j}
      rw [image_insert, image_singleton] at a
      by_contra! bad
      have b : (p i).val ≠ (p j).val + 1 := by omega
      have c : (p j).val ≠ (p i).val + 1 := by omega
      have d : i.val ≠ i.val + 1 + 1 := by omega
      simp [runs, filter_singleton, filter_insert, h, b, c, d, ne] at a
    have dist (i j : Fin (n+1)) (h : i.val ≤ j.val) :
        (p j).val + i.val ≤ (p i).val + j.val ∧
        (p i).val + i.val ≤ (p j).val + j.val := by
      induction j using Fin.induction with
      | zero =>
        rw [Fin.val_zero] at h
        have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
        simp [this]
      | succ j ih =>
        have js : j.succ.val = j.castSucc.val + 1 := rfl
        by_cases e : i = j.succ
        · simp [e]
        have := ih (by omega)
        have := step j.castSucc j.succ rfl
        omega
    let a : Fin (n+1) := ⟨0, by omega⟩
    let b : Fin (n+1) := ⟨n+1-1, by omega⟩
    obtain ⟨x,hx⟩ := p.surjective a
    obtain ⟨y,hy⟩ := p.surjective b
    have ha : (p x).val = 0 := by rw [hx]
    have hb : (p y).val = n+1-1 := by rw [hy]
    rcases le_total x.val y.val with e|e
    · have := dist x y e
      left
      ext z
      have := dist x z (by omega)
      have := dist z y (by omega)
      change (p z).val = z.val
      omega
    · have := dist y x e
      right
      ext z
      have := dist y z (by omega)
      have := dist z x (by omega)
      rw [rv]
      omega
  have hr : Admissible 0 r := by
    intro S
    let edges (T : Finset (Fin (n+1))) := T.filter fun i => ∃ j ∈ T, j.val = i.val + 1
    have count (T : Finset (Fin (n+1))) : runs T + (edges T).card = T.card := by
      simpa [runs, edges] using
        (card_filter_add_card_filter_not (s := T) (fun i => ∀ j ∈ T, j.val ≠ i.val + 1))
    have mem (T : Finset (Fin (n+1))) (x : Fin (n+1)) :
        x ∈ edges T ↔ x ∈ T ∧ ∃ y ∈ T, y.val = x.val + 1 := mem_filter
    have eq : (edges S).card = (edges (S.image r)).card := by
      have ex (i) (hi : i ∈ edges S) := ((mem S i).mp hi).2
      choose f hf he using ex
      apply card_bij (fun i h => r (f i h))
      · intro i hi
        refine (mem _ _).mpr ⟨mem_image_of_mem _ (hf i hi), r i,
          mem_image_of_mem _ ((mem _ _).mp hi).1, ?_⟩
        rw [rv, rv]
        have := he i hi
        omega
      · intro i hi j hj h
        have := r.injective h
        have := he i hi
        have := he j hj
        omega
      · intro x hx
        obtain ⟨hx,y,hy,h⟩ := (mem _ _).mp hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        rw [rv, rv] at h
        have hi' := (mem S i).mpr ⟨hi,j,hj,by omega⟩
        refine ⟨i,hi',congrArg r ?_⟩
        have := he i hi'
        omega
    have := count S
    have c := count (S.image r)
    rw [card_image_of_injective _ r.injective] at c
    omega
  have nr : (1 : Equiv.Perm (Fin (n+1))) ≠ r := by
    intro h
    let i : Fin (n+1) := ⟨0, by omega⟩
    have := rv i
    rw [← h] at this
    change 0 = n + 1 - 1 - 0 at this
    omega
  constructor
  · unfold N
    have eq : (univ.filter fun p : Equiv.Perm (Fin (n+1)) => Admissible 0 p) = {1,r} := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨cl p, ?_⟩
      rintro (rfl|rfl)
      · intro S
        simp
      · exact hr
    rw [eq, card_pair nr]
  · unfold C
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨_,had,hcy⟩ := mem_filter.mp hp
    let i : Fin (n+1) := ⟨0, by omega⟩
    let j : Fin (n+1) := ⟨1, by omega⟩
    obtain ⟨m,hm⟩ := hcy i j
    have orbit (k : ℕ) : (p ^ k) i = i ∨ (p ^ k) i = r i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases cl p had with h|h
        · rw [h, Equiv.Perm.one_apply]
          simp
        · rcases ih with g|g
          · exact Or.inr (by rw [g,h])
          · exact Or.inl (by rw [g,h]; simp [r])
    have := orbit m
    rw [hm] at this
    have := rv i
    have hi : i.val = 0 := rfl
    have hj : j.val = 1 := rfl
    omega
