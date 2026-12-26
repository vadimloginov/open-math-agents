import OMAStatements.S_mo_286614
import Mathlib
-- ID: mo-286614
-- UTC: 2026-12-26T15:12:51Z
-- SHA: 319b37280c61838817420be946d090a52873d140
-- Model: GPT-6
-- Downward transfer works for the full infinitary syntax. The missing case
-- is upward transfer beyond the existential fragment. We assume a common
-- universe and language cardinality at most the target cardinal.
open FirstOrder FirstOrder.Language Cardinal OMA.S_mo_286614
universe u

theorem OMA.partial_1 {L : FirstOrder.Language.{u,u}} {M : Type u} [L.Structure M] [Nonempty M]
    {n : ℕ} (ψ : InfFormula L n) :
    ∃ F : ∀ k : ℕ, Set ((Fin k → M) → M), (∀ k, (F k).Countable) ∧
      ∀ (N : Type u) [L.Structure N] (e : N ↪ₑ[L] M),
        (∀ k (f : (Fin k → M) → M), f ∈ F k → ∀ x : Fin k → N,
          ∃ y, e y = f (e ∘ x)) →
        ∀ x : Fin n → N, ψ.realize x ↔ ψ.realize (e ∘ x) := by
  classical
  induction ψ with
  | firstOrder φ =>
    refine ⟨fun _ => ∅, fun _ => Set.countable_empty, ?_⟩
    intro N s e _ x
    simp only [InfFormula.realize]
    simpa only [show e ∘ (Empty.elim : Empty → N) = Empty.elim from Subsingleton.elim _ _]
      using (e.map_boundedFormula φ Empty.elim x).symm
  | neg φ ih =>
    obtain ⟨F, hc, h⟩ := ih
    refine ⟨F, hc, ?_⟩
    intro N s e he x
    exact not_congr (h N e he x)
  | conj φ ih =>
    choose F hc h using ih
    refine ⟨fun k => ⋃ i, F i k, fun k => Set.countable_iUnion (fun i => hc i k), ?_⟩
    intro N s e he x
    simp only [InfFormula.realize]
    exact forall_congr' fun i => h i N e
      (fun k f hf => he k f (Set.mem_iUnion.mpr ⟨i, hf⟩)) x
  | @all n φ ih =>
    obtain ⟨F, hc, h⟩ := ih
    let g (x : Fin n → M) := Classical.epsilon (fun y => ¬ φ.realize (Fin.snoc x y))
    let G : ∀ k : ℕ, (Fin k → M) → M :=
      fun k => if hk : k = n then hk.symm ▸ g else fun _ => Classical.arbitrary M
    have hg : G n = g := by simp [G]
    refine ⟨fun k => insert (G k) (F k), fun k => (hc k).insert _, ?_⟩
    intro N s e he x
    have hi := h N e (fun k f hf => he k f (Set.mem_insert_of_mem _ hf))
    simp only [InfFormula.realize]
    constructor
    · intro hx a
      by_contra ha
      have bad : ¬ φ.realize (Fin.snoc (e ∘ x) (g (e ∘ x))) :=
        Classical.epsilon_spec (p := fun y => ¬ φ.realize (Fin.snoc (e ∘ x) y)) ⟨a, ha⟩
      obtain ⟨y, hy⟩ := he n (G n) (Set.mem_insert _ _) x
      rw [hg] at hy
      have t := (hi _).mp (hx y)
      rw [Fin.comp_snoc, hy] at t
      exact bad t
    · intro hx y
      apply (hi _).mpr
      rw [Fin.comp_snoc]
      exact hx _

theorem OMA.partial_2 {L : FirstOrder.Language.{u,u}} (r : L.Relations 2)
    (ψ : InfFormula L 0) {M : Type u} [L.Structure M]
    (hm : ψ.realize (M := M) Fin.elim0)
    (hw : ¬ WellFounded (orderRelation (M := M) r))
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hl : L.card ≤ κ) (hle : κ ≤ #M) :
    ∃ (N : Type u) (s : L.Structure N),
      let := s
      ψ.realize (M := N) Fin.elim0 ∧ #N = κ ∧ ¬ WellFounded (orderRelation (M := N) r) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hw
  obtain ⟨⟨d, hd⟩⟩ := hw
  let : Nonempty M := ⟨d 0⟩
  obtain ⟨F, hc, h⟩ := OMA.partial_1 (M := M) ψ
  let K : FirstOrder.Language.{u,u} :=
    { Functions := fun n => F n, Relations := fun _ => PEmpty }
  let : K.Structure M :=
    { funMap := fun f => f.val, RelMap := fun r => PEmpty.elim r }
  have hK : K.card ≤ ℵ₀ := by
    let : ∀ n, Countable (F n) := fun n => (hc n).to_subtype
    exact Cardinal.mk_le_aleph0 (α := (Σ n, ↥(F n)) ⊕ (Σ _ : ℕ, PEmpty.{u+1}))
  have hLK : (L.sum K).card ≤ κ := by
    rw [FirstOrder.Language.card_sum, lift_id, lift_id]
    exact Cardinal.add_le_of_le hk hl (hK.trans hk)
  obtain ⟨S, hs, hsize⟩ := (L.sum K).exists_elementarySubstructure_card_eq
    (Set.range d) κ hk (by
      have : Countable (Set.range d) := Set.countable_range d
      simpa using (Cardinal.mk_le_aleph0 (α := Set.range d)).trans hk)
    (by simpa using hLK) (by simpa using hle)
  let i : L →ᴸ L.sum K := LHom.sumInl
  let := i.reduct S
  let e : S ↪ₑ[L] M := {
    toFun := S.subtype
    map_formula' := by
      intro n φ x
      simpa only [LHom.realize_onFormula] using S.subtype.map_formula (i.onFormula φ) x }
  have he : ∀ k (f : (Fin k → M) → M), f ∈ F k → ∀ x : Fin k → S,
      ∃ y, e y = f (e ∘ x) := by
    intro k f hf x
    exact ⟨⟨_, S.toSubstructure.fun_mem (n := k) (Sum.inr ⟨f, hf⟩)
      (e ∘ x) (fun j => (x j).property)⟩, rfl⟩
  refine ⟨S, inferInstance, (h S e he Fin.elim0).mpr ?_, by simpa using hsize, ?_⟩
  · rwa [show e ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → M) from Subsingleton.elim _ _]
  · let c : ℕ → S := fun n => ⟨d n, hs (Set.mem_range_self n)⟩
    rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
    refine ⟨⟨c, fun n => (e.map_rel r ![c (n+1), c n]).mp ?_⟩⟩
    rw [show e ∘ ![c (n+1), c n] = ![d (n+1), d n] by ext j; fin_cases j <;> rfl]
    exact hd n

-- The two components track preservation and reflection. First-order
-- blocks allow arbitrary quantifiers. Outside them a universal quantifier
-- is allowed only in negative position for upward transfer.
theorem OMA.partial_3 {L : FirstOrder.Language.{u,u}} (r : L.Relations 2)
    (ψ : InfFormula L 0) {M : Type u} [L.Structure M]
    (hm : ψ.realize (M := M) Fin.elim0)
    (ho : IsStrictTotalOrder M (orderRelation r))
    (hw : ¬ WellFounded (orderRelation (M := M) r))
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hl : L.card ≤ κ)
    (hfrag : (InfFormula.rec (motive := fun _ _ => Prop × Prop)
      (fun _ => (True, True)) (fun _ p => (p.2, p.1))
      (fun _ p => (False, p.2)) (fun _ p => (∀ i, (p i).1, ∀ i, (p i).2)) ψ).1) :
    ∃ (N : Type u) (s : L.Structure N),
      letI := s
      ψ.realize (M := N) Fin.elim0 ∧ #N = κ ∧ ¬ WellFounded (orderRelation (M := N) r) := by
  classical
  rcases le_total κ (#M) with hle | hge
  · exact OMA.partial_2 r ψ hm hw κ hk hl hle
  let : Infinite M := by
    refine ⟨fun h => hw ?_⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨N, ⟨e⟩, hN⟩ := L.exists_elementaryEmbedding_card_eq_of_ge M κ
    (by simpa using hl) (by simpa using hge)
  let P {n : ℕ} (φ : InfFormula L n) := InfFormula.rec (motive := fun _ _ => Prop × Prop)
      (fun _ => (True, True)) (fun _ p => (p.2, p.1))
      (fun _ p => (False, p.2)) (fun _ p => (∀ i, (p i).1, ∀ i, (p i).2)) φ
  have transfer {n : ℕ} (φ : InfFormula L n) (x : Fin n → M) :
      ((P φ).1 → φ.realize x → φ.realize (e ∘ x)) ∧
      ((P φ).2 → φ.realize (e ∘ x) → φ.realize x) := by
    induction φ with
    | firstOrder φ =>
      have t := e.map_boundedFormula φ Empty.elim x
      rw [show e ∘ (Empty.elim : Empty → M) = Empty.elim from Subsingleton.elim _ _] at t
      exact ⟨fun _ => t.mpr, fun _ => t.mp⟩
    | neg φ ih =>
      simp only [InfFormula.realize]
      exact ⟨fun h => mt ((ih x).2 h), fun h => mt ((ih x).1 h)⟩
    | conj φ ih =>
      simp only [InfFormula.realize]
      exact ⟨fun h t i => (ih i x).1 (h i) (t i), fun h t i => (ih i x).2 (h i) (t i)⟩
    | all φ ih =>
      simp only [InfFormula.realize]
      refine ⟨fun h => False.elim h, ?_⟩
      intro h t y
      apply (ih (Fin.snoc x y)).2 h
      rw [Fin.comp_snoc]
      exact t _
  refine ⟨N, inferInstance, ?_, hN, ?_⟩
  · have t := (transfer ψ Fin.elim0).1 hfrag hm
    rwa [show e ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → N) from Subsingleton.elim _ _] at t
  · intro hn
    apply hw
    refine (InvImage.wf e hn).mono ?_
    intro a b hab
    have t := (e.map_rel r ![a,b]).mpr hab
    rw [show e ∘ ![a,b] = ![e a,e b] by ext j; fin_cases j <;> rfl] at t
    exact t

