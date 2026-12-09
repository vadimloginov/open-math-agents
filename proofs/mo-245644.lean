import OMAStatements.S_mo_245644
import Mathlib

-- Problem: mo-245644
-- Upstream: https://mathoverflow.net/questions/245644
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux245644
open OMA.S_mo_245644

universe u
variable {C : Type u} {mem : C → C → Prop} {pair : S mem → S mem → S mem}

def Def (mem : C → C → Prop) (pair : S mem → S mem → S mem) (n : ℕ)
    (R : (Fin (n + 1) → S mem) → Prop) : Prop :=
  ∃ A : C, ∀ x : Fin (n + 1) → S mem, mem (tuple pair n x).val A ↔ R x

theorem Def.congr {n : ℕ} {R R' : (Fin (n + 1) → S mem) → Prop} (h : Def mem pair n R)
    (e : ∀ x, R x ↔ R' x) : Def mem pair n R' := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => (hA x).trans (e x)⟩

theorem Def.neg (ax : FiniteClassAxioms mem pair) {n : ℕ} {R : (Fin (n + 1) → S mem) → Prop}
    (h : Def mem pair n R) : Def mem pair n (fun x => ¬ R x) := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨D, hD⟩ := ax.b3 A
  exact ⟨D, fun x => (hD _).trans (not_congr (hA x))⟩

theorem Def.and (ax : FiniteClassAxioms mem pair) {n : ℕ} {R R' : (Fin (n + 1) → S mem) → Prop}
    (h1 : Def mem pair n R) (h2 : Def mem pair n R') : Def mem pair n (fun x => R x ∧ R' x) := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨D, hD⟩ := ax.b2 A B
  exact ⟨D, fun x => (hD _).trans (and_congr (hA x) (hB x))⟩

theorem tuple_succ (n : ℕ) (x : Fin (n + 2) → S mem) :
    tuple pair (n + 1) x
      = orderedPair pair (tuple pair n (x ∘ Fin.castSucc)) (x (Fin.last (n + 1))) := rfl

theorem tuple_snoc (n : ℕ) (x : Fin (n + 1) → S mem) (y : S mem) :
    tuple pair (n + 1) (Fin.snoc (α := fun _ => S mem) x y)
      = orderedPair pair (tuple pair n x) y := by
  rw [tuple_succ]
  have : ((Fin.snoc (α := fun _ => S mem) x y) ∘ Fin.castSucc) = x := by
    funext i
    simp
  rw [this, Fin.snoc_last]

theorem Def.ex (ax : FiniteClassAxioms mem pair) {n : ℕ} {R : (Fin (n + 2) → S mem) → Prop}
    (h : Def mem pair (n + 1) R) :
    Def mem pair n (fun x => ∃ y, R (Fin.snoc (α := fun _ => S mem) x y)) := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨D, hD⟩ := ax.b4 A
  refine ⟨D, fun x => (hD _).trans (exists_congr fun y => ?_)⟩
  rw [← tuple_snoc]
  exact hA _

theorem Def.const (ax : FiniteClassAxioms mem pair) (n : ℕ) (P : Prop) :
    Def mem pair n (fun _ => P) := by
  obtain ⟨A, hA⟩ := ax.b1
  obtain ⟨B, hB⟩ := ax.b3 A
  obtain ⟨E, hE⟩ := ax.b2 A B
  obtain ⟨V, hV⟩ := ax.b3 E
  by_cases hP : P
  · refine ⟨V, fun x => ?_⟩
    have h1 := hV (tuple pair n x)
    have h2 := hE (tuple pair n x)
    have h3 := hB (tuple pair n x)
    tauto
  · refine ⟨E, fun x => ?_⟩
    have h2 := hE (tuple pair n x)
    have h3 := hB (tuple pair n x)
    tauto

theorem conv (ax : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x y : S mem,
      mem (orderedPair pair x y).val D ↔ mem (orderedPair pair y x).val A := by
  obtain ⟨D1, h1⟩ := ax.b5 A
  obtain ⟨D2, h2⟩ := ax.b7 D1
  obtain ⟨D3, h3⟩ := ax.b6 D2
  obtain ⟨D4, h4⟩ := ax.b4 D3
  refine ⟨D4, fun x y => ?_⟩
  rw [h4]
  constructor
  · rintro ⟨z, hz⟩
    rw [h3, h2, h1] at hz
    exact hz
  · intro h
    refine ⟨x, ?_⟩
    rw [h3, h2, h1]
    exact h

theorem snd (ax : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x y : S mem, mem (orderedPair pair x y).val D ↔ mem y.val A := by
  obtain ⟨D1, h1⟩ := ax.b5 A
  obtain ⟨D, h⟩ := conv ax D1
  exact ⟨D, fun x y => (h x y).trans (h1 y x)⟩

theorem L1 (ax : FiniteClassAxioms mem pair) (A : C) :
    ∀ (n : ℕ) (i : Fin (n + 1)), Def mem pair n (fun x => mem (x i).val A)
  | 0, i => ⟨A, fun x => by rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.isLt)]; exact Iff.rfl⟩
  | n + 1, i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · obtain ⟨D0, h0⟩ := L1 ax A n i'
      obtain ⟨D, hD⟩ := ax.b5 D0
      exact ⟨D, fun x => by rw [tuple_succ]; exact (hD _ _).trans (h0 (x ∘ Fin.castSucc))⟩
    · obtain ⟨D, hD⟩ := snd ax A
      exact ⟨D, fun x => by rw [tuple_succ]; exact hD _ _⟩

theorem L3 (ax : FiniteClassAxioms mem pair) :
    ∀ (n : ℕ) (i : Fin (n + 1)) (A : C), ∃ D : C, ∀ (x : Fin (n + 1) → S mem) (y : S mem),
      mem (orderedPair pair (tuple pair n x) y).val D ↔ mem (orderedPair pair (x i) y).val A
  | 0, i, A => ⟨A, fun x y => by rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.isLt)]; exact Iff.rfl⟩
  | n + 1, i, A => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · obtain ⟨D0, h0⟩ := L3 ax n i' A
      obtain ⟨D1, h1⟩ := ax.b5 D0
      obtain ⟨D, hD⟩ := ax.b7 D1
      exact ⟨D, fun x y => by
        rw [tuple_succ]
        exact ((hD _ _ _).trans (h1 _ _)).trans (h0 (x ∘ Fin.castSucc) y)⟩
    · obtain ⟨D1, h1⟩ := ax.b5 A
      obtain ⟨D, hD⟩ := ax.b6 D1
      exact ⟨D, fun x y => by
        rw [tuple_succ]
        exact (hD _ _ _).trans (h1 _ _)⟩

theorem L2 (ax : FiniteClassAxioms mem pair) :
    ∀ (n : ℕ) (i j : Fin (n + 1)) (A : C), i ≠ j →
      Def mem pair n (fun x => mem (orderedPair pair (x i) (x j)).val A)
  | 0, i, j, A, h => absurd (Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)) h
  | n + 1, i, j, A, h => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · obtain ⟨D0, h0⟩ := L2 ax n i' j' A (fun e => h (by rw [e]))
        obtain ⟨D, hD⟩ := ax.b5 D0
        exact ⟨D, fun x => by
          rw [tuple_succ]
          exact (hD _ _).trans (h0 (x ∘ Fin.castSucc))⟩
      · obtain ⟨D, hD⟩ := L3 ax n i' A
        exact ⟨D, fun x => by
          rw [tuple_succ]
          exact hD (x ∘ Fin.castSucc) _⟩
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · obtain ⟨A', hA'⟩ := conv ax A
        obtain ⟨D, hD⟩ := L3 ax n j' A'
        exact ⟨D, fun x => by
          rw [tuple_succ]
          exact (hD (x ∘ Fin.castSucc) _).trans (hA' _ _)⟩
      · exact absurd rfl h

theorem memD (ax : FiniteClassAxioms mem pair) (n : ℕ) (i j : Fin (n + 1)) (h : i ≠ j) :
    Def mem pair n (fun x => mem (x i).val (x j).val) := by
  obtain ⟨E, hE⟩ := ax.b1
  exact (L2 ax n i j E h).congr (fun x => hE _ _)

theorem eqD (ax : FiniteClassAxioms mem pair) (n : ℕ) (i j : Fin (n + 1)) :
    Def mem pair n (fun x => x i = x j) := by
  have hm1 := memD ax (n + 1) (Fin.last (n + 1)) (Fin.castSucc i) (Fin.castSucc_lt_last i).ne'
  have hm2 := memD ax (n + 1) (Fin.last (n + 1)) (Fin.castSucc j) (Fin.castSucc_lt_last j).ne'
  have h3 := ((hm1.and ax (hm2.neg ax)).neg ax).and ax ((hm2.and ax (hm1.neg ax)).neg ax)
  have h4 := ((h3.neg ax).ex ax).neg ax
  refine h4.congr fun x => ?_
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · intro hh
    apply Subtype.ext
    apply ax.extensionality
    intro z
    by_contra hz
    exact hh ⟨z, by tauto⟩
  · rintro e ⟨y, hy⟩
    rw [e] at hy
    tauto

theorem memD' (ax : FiniteClassAxioms mem pair) (n : ℕ) (i j : Fin (n + 1)) :
    Def mem pair n (fun x => mem (x i).val (x j).val) := by
  by_cases h : i = j
  · subst h
    have e := eqD ax (n + 1) (Fin.last (n + 1)) (Fin.castSucc i)
    have m := memD ax (n + 1) (Fin.last (n + 1)) (Fin.castSucc i) (Fin.castSucc_lt_last i).ne'
    refine ((e.and ax m).ex ax).congr fun x => ?_
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨y, rfl, hy⟩
      exact hy
    · intro h
      exact ⟨x i, rfl, h⟩
  · exact memD ax n i j h

theorem paramMem (ax : FiniteClassAxioms mem pair) (n : ℕ) (i : Fin (n + 1)) (c : C) :
    Def mem pair n (fun x => mem c (x i).val) := by
  by_cases hs : IsSet mem c
  · have a := L1 ax (pair ⟨c, hs⟩ ⟨c, hs⟩).val (n + 1) (Fin.last (n + 1))
    have m := memD ax (n + 1) (Fin.last (n + 1)) (Fin.castSucc i) (Fin.castSucc_lt_last i).ne'
    refine ((a.and ax m).ex ax).congr fun x => ?_
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨y, hy, hm⟩
      rw [ax.pairing] at hy
      have : y = ⟨c, hs⟩ := by tauto
      rw [this] at hm
      exact hm
    · intro h
      exact ⟨⟨c, hs⟩, (ax.pairing _ _ _).mpr (Or.inl rfl), h⟩
  · refine (Def.const ax n False).congr fun x => ?_
    constructor
    · exact False.elim
    · intro h
      exact hs ⟨_, h⟩

theorem eqParam (ax : FiniteClassAxioms mem pair) (n : ℕ) (i : Fin (n + 1)) (c : C) :
    Def mem pair n (fun x => (x i).val = c) := by
  by_cases hs : IsSet mem c
  · refine (L1 ax (pair ⟨c, hs⟩ ⟨c, hs⟩).val n i).congr fun x => ?_
    rw [ax.pairing]
    constructor
    · rintro (h | h) <;> exact congrArg Subtype.val h
    · intro h
      exact Or.inl (Subtype.ext h)
  · refine (Def.const ax n False).congr fun x => ?_
    constructor
    · exact False.elim
    · intro h
      exact hs (h ▸ (x i).property)

end OMA.Aux245644

open OMA.S_mo_245644 OMA.Aux245644 in
theorem OMA.solution : type_of% @OMA.S_mo_245644.main := by
  intro C mem pair ax n m p φ
  induction φ with
  | member a b =>
    rcases a with i | i <;> rcases b with j | j
    · exact memD' ax _ i j
    · exact L1 ax (p j) _ i
    · exact paramMem ax _ j (p i)
    · exact Def.const ax _ (mem (p i) (p j))
  | equal a b =>
    rcases a with i | i <;> rcases b with j | j
    · exact (eqD ax _ i j).congr fun x => Subtype.ext_iff
    · exact eqParam ax _ i (p j)
    · exact (eqParam ax _ j (p i)).congr fun x => eq_comm
    · exact Def.const ax _ (p i = p j)
  | neg q ih => exact Def.neg ax ih
  | conj q r ih1 ih2 => exact Def.and ax ih1 ih2
  | existsSet q ih => exact Def.ex ax ih
