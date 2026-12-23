import OMAStatements.S_mo_306570
import Mathlib
-- ID: mo-306570
-- UTC: 2026-12-23T02:56:24Z
-- SHA: a54c3b78bfa67e1a327e6cce27b28a50dbb20e0f
-- Model: GPT-6

open OMA.S_mo_306570

-- A fixed oracle computes only countably many partial functions.
theorem OMA.partial_1 (g : ℕ →. ℕ) :
    Set.Countable {f | TuringReducible f g} := by
  let F := ℕ →. ℕ
  let pair : F × F → F := fun (f,h) n => Nat.pair <$> f n <*> h n
  let comp : F × F → F := fun (f,h) n => h n >>= f
  let prec : F × F → F := fun (f,h) p =>
    let (a,n) := Nat.unpair p
    n.rec (f a) fun y IH => do
      let i ← IH
      h (Nat.pair a (Nat.pair y i))
  let search : F → F := fun f a =>
    Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)
  let base : Set F := {g, fun _ => 0, fun n => Part.some (n+1),
    fun n => Part.some (Nat.unpair n).1, fun n => Part.some (Nat.unpair n).2}
  let step := fun s : Set F =>
    s ∪ pair '' (s ×ˢ s) ∪ comp '' (s ×ˢ s) ∪ prec '' (s ×ˢ s) ∪ search '' s
  let L : ℕ → Set F := fun n => Nat.rec base (fun _ s => step s) n
  have mono : Monotone L := monotone_nat_of_le_succ (by
    intro n x hx
    exact Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have ct (n : ℕ) : (L n).Countable := by
    induction n with
    | zero => exact ((((Set.countable_singleton _).insert _).insert _).insert _).insert _
    | succ n ih =>
      have c := ih.prod ih
      exact (((ih.union (c.image pair)).union (c.image comp)).union (c.image prec)).union
        (ih.image search)
  refine (Set.countable_iUnion ct).mono ?_
  intro f hf
  apply Set.mem_iUnion.mpr
  have aux {a b : F} (ha : ∃ n, a ∈ L n) (hb : ∃ n, b ∈ L n) :
      ∃ n, (a,b) ∈ L n ×ˢ L n := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨max i j, mono (le_max_left _ _) hi, mono (le_max_right _ _) hj⟩
  replace hf := RecursiveIn.iff_nat.mp hf
  induction hf with
  | zero => exact ⟨0, Or.inr (Or.inl rfl)⟩
  | succ => exact ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩
  | left => exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | right => exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  | oracle u hu => obtain rfl : u = g := hu; exact ⟨0, Set.mem_insert _ _⟩
  | pair _ _ i j =>
    obtain ⟨n,h⟩ := aux i j
    exact ⟨n+1, Or.inl (Or.inl (Or.inl (Or.inr ⟨_,h,rfl⟩)))⟩
  | comp _ _ i j =>
    obtain ⟨n,h⟩ := aux i j
    exact ⟨n+1, Or.inl (Or.inl (Or.inr ⟨_,h,rfl⟩))⟩
  | prec _ _ i j =>
    obtain ⟨n,h⟩ := aux i j
    exact ⟨n+1, Or.inl (Or.inr ⟨_,h,rfl⟩)⟩
  | rfind _ i =>
    obtain ⟨n,h⟩ := i
    exact ⟨n+1, Or.inr ⟨_,h,rfl⟩⟩

-- Any countable collection of degrees lies in some nonzero cocone.
theorem OMA.partial_2 (s : Set SetDegree) (hs : s.Countable) :
    ∃ d : SetDegree, d ≠ zero ∧ ∀ x ∈ s, ¬ d ≤ x := by
  let D := fun A => (⟨degOf A, A, rfl⟩ : SetDegree)
  have inj : Function.Injective charFn := by
    intro A B eq
    ext n
    have e := congrFun eq n
    by_cases a : n ∈ A <;> by_cases b : n ∈ B <;> simp_all [charFn]
  have low (x : SetDegree) : Set.Countable {A | D A ≤ x} := by
    obtain ⟨_,B,rfl⟩ := x
    exact (OMA.partial_1 (charFn B)).preimage inj
  have ct := (hs.insert zero).biUnion (t := fun x _ => {A | D A ≤ x}) (fun x _ => low x)
  by_contra! h
  have all : Set.Countable (Set.univ : Set (Set ℕ)) := by
    refine ct.mono ?_
    intro A _
    by_cases e : D A = zero
    · exact Set.mem_biUnion (Set.mem_insert _ _) e.le
    obtain ⟨x,hx,hax⟩ := h (D A) e
    exact Set.mem_biUnion (Set.mem_insert_of_mem _ hx) hax
  obtain ⟨u,hu⟩ := Set.countable_univ_iff.mp all
  exact Function.cantor_injective u hu
-- To finish this approach one would need a countable lower set whose
-- order type cannot occur as a lower set in a particular nonzero cocone.
theorem OMA.partial_3
    (same : ∀ d e : SetDegree, d ≠ zero → e ≠ zero → Nonempty (Cocone d ≃o Cocone e))
    (d : SetDegree) (hd : d ≠ zero) (s : Set SetDegree)
    (hs : s.Countable) (hl : IsLowerSet s) :
    ∃ j : s ↪o SetDegree, IsLowerSet (Set.range j) ∧ ∀ x, ¬ d ≤ j x := by
  obtain ⟨e,he,h⟩ := OMA.partial_2 s hs
  obtain ⟨iso⟩ := same e d he hd
  let i : s → Cocone e := fun x => ⟨x.val, h x.val x.property⟩
  let j : s ↪o SetDegree := {
    toFun := fun x => (iso (i x)).val
    inj' := by
      intro x y eq
      exact Subtype.ext (congrArg (fun z : Cocone e => z.val) (iso.injective (Subtype.ext eq)))
    map_rel_iff' := by
      intro x y
      change iso (i x) ≤ iso (i y) ↔ x ≤ y
      exact iso.le_iff_le }
  refine ⟨j, ?_, fun x => (iso (i x)).property⟩
  rintro a b hab ⟨x,rfl⟩
  have nb : ¬ d ≤ b := fun hb => (iso (i x)).property (hb.trans hab)
  let y : Cocone d := ⟨b, nb⟩
  have hy : iso.symm y ≤ i x := iso.symm_apply_le.mpr hab
  have mem : (iso.symm y).val ∈ s := hl (show (iso.symm y).val ≤ x.val from hy) x.property
  refine ⟨⟨_,mem⟩, ?_⟩
  exact congrArg Subtype.val (iso.apply_symm_apply y)
