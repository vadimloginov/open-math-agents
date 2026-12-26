import OMAStatements.S_mo_154544
import Mathlib

-- ID: mo-154544
-- UTC: 2026-12-26T17:21:25Z
-- SHA: 110fdc13a451cf31f9803b581f046768d070b4ba
-- Model: GPT-6
-- Conditional counterexample. The missing assumption is a CH-style
-- enumeration of strategies and sets with countable initial segments.
open Set Filter OMA.S_mo_154544

set_option maxHeartbeats 4000000 in
theorem OMA.partial_1 (I : Type) [LinearOrder I] [WellFoundedLT I]
    (cnt : ∀ i : I, Countable (Iio i))
    (σ : I → ZeroStrategy) (D : I → Set ℕ)
    (enum : ∀ s d, ∃ i, σ i = s ∧ D i = d) :
    ¬ (type_of% @OMA.S_mo_154544.main) := by
  classical
  let c := fun x : ℕ => x.unpair.1
  let small := fun d : Set ℕ => ∀ n : ℕ, ∃ M : ℕ, ∀ x ∈ d, c x = n → x ≤ M
  let bad := fun i => if small (D i) then D i else ∅
  have hb (i : I) : small (bad i) := by
    unfold bad
    split
    · assumption
    · intro n
      exact ⟨0, by simp⟩
  let rich := fun A : Set ℕ => ∀ n M : ℕ, ∃ x ∈ A, c x = n ∧ M ≤ x
  let meet := fun (f : I → Set ℕ) (P : Set I) => {x | ∀ j ∈ P, x ∈ f j}
  let compatible := fun (i : I) (f : I → Set ℕ) (A : Set ℕ) =>
    ∀ P : Set I, P.Finite → P ⊆ Iio i → rich (A ∩ meet f P)
  let legal := fun (s : ZeroStrategy) (k : ℕ → ℕ) =>
    ∀ j : ℕ, k (j+1) ∈ zeroMoves s k (j+1)
  let good := fun (i : I) (f : I → Set ℕ) (X : Set ℕ) =>
    compatible i f X ∧ Disjoint X (bad i) ∧
    ((∀ j h, compatible i f (σ i j h)) → ∃ k, legal (σ i) k ∧ range k = X)
  have step (i : I) (f : I → Set ℕ) (hf : compatible i f univ) :
      ∃ X, good i f X := by
    let := cnt i
    obtain ⟨e, he⟩ := Countable.exists_injective_nat (Iio i)
    let P := fun t => Subtype.val '' (e ⁻¹' {r | r ≤ t})
    have fp (t : ℕ) : (P t).Finite :=
      ((finite_le_nat t).preimage he.injOn).image _
    have sp (t : ℕ) : P t ⊆ Iio i := by
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    let A := fun (t : ℕ) (p : ∀ m : ℕ, m < t → ℕ) =>
      match t with
      | 0 => (univ : Set ℕ)
      | j+1 => σ i j (fun l => p l l.isLt)
    let B := fun t p => if compatible i f (A t p) then A t p else univ
    have pick (t : ℕ) (p : ∀ m : ℕ, m < t → ℕ) :
        ∃ x ∈ B t p ∩ meet f (P t), c x = c t ∧ t ≤ x ∧ x ∉ bad i := by
      have hB : compatible i f (B t p) := by unfold B; split <;> assumption
      obtain ⟨m, hm⟩ := hb i (c t)
      obtain ⟨x, hx, hc, hl⟩ := hB _ (fp t) (sp t) (c t) (t+m+1)
      exact ⟨x, hx, hc, by omega, fun h => by have := hm x h hc; omega⟩
    choose g hg using pick
    let k := fun t => Nat.strongRecOn (motive := fun _ => ℕ) t g
    have hk (t : ℕ) :
        k t ∈ B t (fun m _ => k m) ∩ meet f (P t) ∧
        c (k t) = c t ∧ t ≤ k t ∧ k t ∉ bad i := by
      have ht : k t = g t (fun m _ => k m) := Nat.strongRecOn_eq g t
      rw [ht]
      exact hg _ _
    refine ⟨range k, ?_, ?_, ?_⟩
    · intro Q hQ sub n M
      obtain ⟨L, hL⟩ := ((hQ.preimage (f := @Subtype.val I (· ∈ Iio i))
        Subtype.val_injective.injOn).image e).bddAbove
      let t := Nat.pair n (M+L)
      have ht : M+L ≤ t := Nat.right_le_pair _ _
      refine ⟨k t, ⟨mem_range_self _, ?_⟩, (hk t).2.1.trans ?_, by
        have := (hk t).2.2.1; omega⟩
      · intro j hj
        let a : Iio i := ⟨j, sub hj⟩
        exact (hk t).1.2 j ⟨a, show e a ≤ t from
          le_trans (hL ⟨a, hj, rfl⟩) (by omega), rfl⟩
      · simp [c, t]
    · apply Set.disjoint_left.mpr
      rintro _ ⟨t, rfl⟩
      exact (hk t).2.2.2
    · intro h
      refine ⟨k, ?_, rfl⟩
      intro j
      have h1 := (hk (j+1)).1.1
      unfold B at h1
      rw [if_pos (show compatible i f (A (j+1) (fun m _ => k m)) from h j _)] at h1
      exact h1
  let extend := fun (i : I) (u : ∀ j, j < i → Set ℕ) (j : I) =>
    if h : j < i then u j h else ∅
  let nextSet := fun (i : I) (u : ∀ j, j < i → Set ℕ) =>
    if h : compatible i (extend i u) univ then (step i _ h).choose else ∅
  let f : I → Set ℕ := wellFounded_lt.fix nextSet
  have centered (P : Set I) (hp : P.Finite)
      (hs : ∀ j ∈ P, good j f (f j)) : rich (meet f P) := by
    rcases P.eq_empty_or_nonempty with rfl | hn
    · intro n M
      exact ⟨Nat.pair n M, by simp [meet], by simp [c], Nat.right_le_pair _ _⟩
    obtain ⟨j, hj, hjm⟩ := hp.exists_maximalFor id P hn
    have sub : P \ {j} ⊆ Iio j := by
      intro a ha
      exact lt_of_not_ge fun h => ha.2 (le_antisymm (hjm ha.1 h) h)
    intro n M
    obtain ⟨x, ⟨hx, hx'⟩, hc, hm⟩ := (hs j hj).1 _ (hp.sdiff) sub n M
    refine ⟨x, ?_, hc, hm⟩
    intro a ha
    by_cases h : a = j
    · rwa [h]
    exact hx' a ⟨ha,h⟩
  have allgood (i : I) : good i f (f i) := by
    refine (wellFounded_lt (α := I)).induction (C := fun j => good j f (f j)) i ?_
    intro i ih
    ·
      let u := fun (j : I) (_ : j < i) => f j
      have eq (A : Set ℕ) : compatible i (extend i u) A ↔ compatible i f A := by
        have me (P : Set I) (h : P ⊆ Iio i) : meet (extend i u) P = meet f P := by
          ext x
          change (∀ j ∈ P, x ∈ extend i u j) ↔ ∀ j ∈ P, x ∈ f j
          exact forall_congr' fun j => forall_congr' fun hj => by
            simp [extend, show j < i from h hj, u]
        constructor <;> intro H P hp sub <;> simpa only [me P sub] using H P hp sub
      have h : compatible i (extend i u) univ := by
        apply (eq _).mpr
        intro P hp sub
        rw [univ_inter]
        exact centered P hp fun j hj => ih j (sub hj)
      have hi : f i = nextSet i u := WellFounded.fix_eq wellFounded_lt nextSet i
      rw [hi]
      unfold nextSet
      rw [dif_pos h]
      obtain ⟨hx, hd, hl⟩ := (step i _ h).choose_spec
      exact ⟨(eq _).mp hx, hd, fun H => hl fun j a => (eq _).mpr (H j a)⟩
  let F : Filter ℕ := {
    sets := {A | ∃ P : Set I, P.Finite ∧ meet f P ⊆ A}
    univ_sets := ⟨∅, finite_empty, subset_univ _⟩
    sets_of_superset := by
      rintro A B ⟨P,hP,h⟩ sub
      exact ⟨P,hP,h.trans sub⟩
    inter_sets := by
      rintro A B ⟨P,hP,h⟩ ⟨Q,hQ,k⟩
      exact ⟨P ∪ Q,hP.union hQ, fun x hx =>
        ⟨h fun j hj => hx j (.inl hj), k fun j hj => hx j (.inr hj)⟩⟩ }
  have avoid (d : Set ℕ) (hd : small d) : univ \ d ∈ F := by
    obtain ⟨i, _, hi⟩ := enum (fun _ _ => univ) d
    have he : bad i = d := by simp [bad, hi, hd]
    refine ⟨{i}, finite_singleton _, fun x hx => ⟨mem_univ _, ?_⟩⟩
    rw [← he]
    exact Set.disjoint_left.mp (allgood i).2.1 (hx i (mem_singleton _))
  have hr : IsRamseyFilter F := by
    constructor
    · intro A hA
      obtain ⟨M, hM⟩ := (mem_cofinite.mp hA).bddAbove
      have ha := avoid Aᶜ fun n => ⟨M, fun x hx _ => hM hx⟩
      simpa using ha
    · rintro s ⟨hs, hw⟩
      obtain ⟨i, rfl, _⟩ := enum s ∅
      have h (j : ℕ) (a : Fin (j+1) → ℕ) : compatible i f (σ i j a) := by
        let k := fun t => if ht : t < j+1 then a ⟨t, ht⟩ else 0
        have ha : zeroMoves (σ i) k (j+1) = σ i j a := by
          simp only [zeroMoves, k, Fin.isLt, dif_pos, Fin.eta]
        have hm := (hs j k).1
        rw [ha] at hm
        obtain ⟨Q,hQ,hsub⟩ := hm
        intro P hP _ n M
        obtain ⟨x,hx,hc,hl⟩ := centered (Q ∪ P) (hQ.union hP) (fun j _ => allgood j) n M
        exact ⟨x, ⟨hsub fun j hj => hx j (.inl hj), fun j hj => hx j (.inr hj)⟩, hc, hl⟩
      obtain ⟨k,hk,he⟩ := (allgood i).2.2 h
      apply hw k hk
      rw [he]
      exact ⟨{i}, finite_singleton _, fun x hx => hx i (mem_singleton _)⟩
  intro H
  let S := fun n : ℕ => {x : ℕ | n ≤ c x}
  have dec (n : ℕ) : (S (n+1) \ S n).Finite :=
    finite_empty.subset fun x hx => (hx.2 (le_trans (Nat.le_succ n) hx.1)).elim
  have pos (n : ℕ) : univ \ S n ∉ F := by
    rintro ⟨P,hp,sub⟩
    obtain ⟨x,hx,hc,_⟩ := centered P hp (fun j _ => allgood j) n 0
    exact (sub hx).2 hc.ge
  obtain ⟨T,ht,hT⟩ := H F hr S dec pos
  apply hT
  apply avoid
  intro n
  obtain ⟨M,hM⟩ := (ht (n+1)).bddAbove
  refine ⟨M, fun x hx he => hM ⟨hx, ?_⟩⟩
  change ¬ n+1 ≤ c x
  omega

open Cardinal Ordinal

theorem OMA.partial_2 (ch : 𝔠 = ℵ_ (1 : Ordinal.{0})) :
    ¬ (type_of% @OMA.S_mo_154544.main) := by
  classical
  let I := (ℵ_ (1 : Ordinal.{0})).ord.ToType
  have cnt (i : I) : Countable (Iio i) := by
    have h := typein_lt_type (α := (ℵ_ (1 : Ordinal.{0})).ord.ToType) (· < ·) i
    change _ < typeLT (ℵ_ (1 : Ordinal.{0})).ord.ToType at h
    rw [type_toType, lt_ord, card_typein, lt_aleph_one_iff] at h
    exact (le_aleph0_iff_set_countable (s := Iio i)).mp h
  let H := Σ j : ℕ, Fin (j+1) → ℕ
  let C := Option H × ℕ
  let code := fun p : ZeroStrategy × Set ℕ =>
    {x : C | match x.1 with
      | none => x.2 ∈ p.2
      | some ⟨j,a⟩ => x.2 ∈ p.1 j a}
  have inj : Function.Injective code := by
    intro p q eq
    apply Prod.ext
    · funext j a
      ext x
      exact Set.ext_iff.mp eq (some ⟨j,a⟩,x)
    · ext x
      exact Set.ext_iff.mp eq (none,x)
  have size : #(ZeroStrategy × Set ℕ) ≤ #I := by
    refine (mk_le_of_injective inj).trans ?_
    have hC : #C ≤ ℵ₀ := mk_le_aleph0
    unfold I
    rw [mk_set, mk_toType, card_ord, ← ch, ← two_power_aleph0]
    exact power_le_power_left (by simp) hC
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp size
  let decode := Function.invFun e
  apply OMA.partial_1 I cnt (fun i => (decode i).1) (fun i => (decode i).2)
  intro s d
  refine ⟨e (s,d), ?_⟩
  simp [decode, Function.leftInverse_invFun e.injective (s,d)]
