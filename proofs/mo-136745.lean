import OMAStatements.S_mo_136745
import Mathlib

-- Problem: mo-136745
-- Upstream: https://mathoverflow.net/questions/136745
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open FirstOrder FirstOrder.Language Cardinal OMA.S_mo_136745

namespace OMA.Aux_mo_136745
universe u

def E : FirstOrder.Language.{u,u} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩

theorem support {M : Type u} [E.Structure M] (A : Set M)
    (φ : E[[A]].Formula Unit) :
    letI := constantsOn.structure (Subtype.val : A → M)
    ∃ s : Finset A, ∀ v w : Unit → M, (∀ a ∈ s, v () ≠ a.val) →
      (∀ a ∈ s, w () ≠ a.val) → (φ.Realize v ↔ φ.Realize w) := by
  classical
  let := constantsOn.structure (Subtype.val : A → M)
  let ψ : E.Formula (A ⊕ Unit) := BoundedFormula.constantsVarsEquiv φ
  refine ⟨ψ.freeVarFinset.toLeft, ?_⟩
  intro v w hv hw
  let e : M ≃[E] M := ⟨Equiv.swap (w ()) (v ()), fun {_} f => (nomatch f),
    fun {_} r => nomatch r⟩
  let g (x : Unit → M) := Sum.elim (Subtype.val : A → M) x
  have hh (x : Unit → M) : ψ.Realize (g x) ↔ φ.Realize x :=
    BoundedFormula.realize_constantsVarsEquiv (L := E) (φ := φ) (v := x)
  rw [← hh, ← hh, ← StrongHomClass.realize_formula e ψ (v := g w)]
  have he : ∀ a : ψ.freeVarFinset, (e ∘ g w) a = g v a := by
    rintro ⟨a | a, ha⟩
    · exact Equiv.swap_apply_of_ne_of_ne (hw a (by simpa using ha)).symm
        (hv a (by simpa using ha)).symm
    · exact Equiv.swap_apply_left _ _
  exact (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := Subtype.val)
    (v := e ∘ g w) (xs := default) (g v) he).symm.trans
    (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := Subtype.val)
      (v := e ∘ g w) (e ∘ g w) (fun _ => rfl))

theorem transfer {L : FirstOrder.Language.{u,u}} {M : Type u} [L.Structure M] [Nonempty M]
    {N : Type u} [L.Structure N] [Nonempty N] [N ⊨ L.completeTheory M]
    (φ : L.Formula Unit) (v : Unit → N) (h : φ.Realize v) :
    ∃ w : Unit → M, φ.Realize w := by
  have ht := completeTheory.isComplete L M
  have hn : N ⊨ φ.exClosure := by
    rw [Formula.realize_exClosure]
    exact ⟨v ∘ Subtype.val, (BoundedFormula.realize_restrictFreeVar
      (φ := φ) (f := id) v (fun _ => rfl)).mpr h⟩
  have hm := (ht.realize_sentence_iff _ M).mpr ((ht.realize_sentence_iff _ N).mp hn)
  obtain ⟨w, hw⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hm
  let := constantsOn.structure w
  exact ⟨w, (Formula.realize_equivSentence M φ).mp hw⟩

theorem stable {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (T : E.Theory) : StableAt T κ := by
  classical
  intro M A hA
  let := constantsOn.structure (Subtype.val : A → M)
  let D := E[[A]].completeTheory M
  let f : A → D.CompleteType Unit := fun a => D.typeOf (fun _ => (a : M))
  have approx (p : D.CompleteType Unit) (hp : p ∉ Set.range f)
      (φ : E[[A]].Formula Unit) (hφ : Formula.equivSentence φ ∈ p) (s : Finset A) :
      ∃ v : Unit → M, φ.Realize v ∧ ∀ a ∈ s, v () ≠ a.val := by
    obtain ⟨N, v, rfl⟩ := D.exists_modelType_is_realized_in p
    have hn (a : A) : v () ≠ (E.con a : N) := by
      intro he
      apply hp
      refine ⟨a, SetLike.ext fun σ => ?_⟩
      simp only [f, Theory.CompleteType.mem_typeOf]
      let θ := Formula.equivSentence.symm σ
      have imp (τ : E[[A]].Formula Unit) (ht : τ.Realize v) :
          τ.Realize (fun _ => (a : M)) := by
        obtain ⟨w, hw⟩ := transfer (M := M) (τ ⊓ (Term.var ()).equal (E.con a).term) v
          (Formula.realize_inf.mpr ⟨ht, by simpa using he⟩)
        rw [Formula.realize_inf, Formula.realize_equal, Term.realize_var,
          Term.realize_constants] at hw
        have ew : w = fun _ => (a : M) := funext fun _ => hw.2
        exact ew ▸ hw.1
      exact ⟨fun h => by
        by_contra ht
        exact Formula.realize_not.mp (imp θ.not (Formula.realize_not.mpr ht)) h, imp θ⟩
    let ψ : E[[A]].Formula Unit := Formula.iInf fun a : s =>
      ((Term.var ()).equal (E.con a.val).term).not
    obtain ⟨w, hw⟩ := transfer (M := M) (φ ⊓ ψ) v (Formula.realize_inf.mpr
      ⟨Theory.CompleteType.formula_mem_typeOf.mp hφ,
       Formula.realize_iInf.mpr fun a => by simpa using hn a.val⟩)
    rw [Formula.realize_inf] at hw
    refine ⟨w, hw.1, fun a ha => ?_⟩
    simpa using Formula.realize_iInf.mp hw.2 ⟨a, ha⟩
  have sub (p q : D.CompleteType Unit) (hp : p ∉ Set.range f) (hq : q ∉ Set.range f)
      (σ : E[[A]][[Unit]].Sentence) (h : σ ∈ p) : σ ∈ q := by
    obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
    by_contra hn
    obtain ⟨s, hs⟩ := support A φ
    obtain ⟨v, hv, hvs⟩ := approx p hp φ h s
    have hn' : Formula.equivSentence φ.not ∈ q := by
      obtain ⟨N, w, rfl⟩ := D.exists_modelType_is_realized_in q
      exact Theory.CompleteType.formula_mem_typeOf.mpr (Formula.realize_not.mpr
        (fun hw => hn (Theory.CompleteType.formula_mem_typeOf.mpr hw)))
    obtain ⟨w, hw, hws⟩ := approx q hq φ.not hn' s
    exact Formula.realize_not.mp hw ((hs v w hvs hws).mp hv)
  change #(D.CompleteType Unit) ≤ κ
  rw [← mk_univ]
  by_cases hall : ∀ p, p ∈ Set.range f
  · exact (mk_le_mk_of_subset (fun p _ => hall p)).trans (mk_range_le.trans hA)
  push Not at hall
  obtain ⟨p, hp⟩ := hall
  have hsub : Set.univ ⊆ insert p (Set.range f) := by
    intro q _
    by_cases hq : q ∈ Set.range f
    · exact Or.inr hq
    exact Or.inl (SetLike.ext fun σ => ⟨sub q p hq hp σ, sub p q hp hq σ⟩)
  refine (mk_le_mk_of_subset hsub).trans (mk_insert_le.trans ?_)
  exact (add_le_add (mk_range_le.trans hA) (one_le_aleph0.trans hk)).trans
    (add_eq_self hk).le

theorem small {M : Type u} [E.Structure M] {A : Set M} {κ : Cardinal.{u}}
    (hk : ℵ₀ < κ) (ha : #A < κ) (h : GeneratesSkolemHull E A) : #M < κ := by
  obtain ⟨f, _, hf⟩ := h
  let K : FirstOrder.Language.{u,u} :=
    ⟨fun n => E.Formula (Option (Fin n)), fun _ => PEmpty⟩
  let : K.Structure M := ⟨fun {n} => f n, fun {_} r => nomatch r⟩
  let S := Substructure.closure K A
  let R : E.Substructure M := ⟨S, fun {_} r => nomatch r⟩
  have hr : R = ⊤ := hf R (Substructure.subset_closure (L := K))
    (fun _ φ v hv => S.fun_mem φ v hv)
  have he : #M = #S := by
    change #M = #R
    rw [hr]
    exact mk_univ.symm
  have : IsEmpty E.Symbols := ⟨by rintro (⟨_, x⟩ | ⟨_, x⟩) <;> cases x⟩
  have hc : #(Σ n, K.Functions n) ≤ ℵ₀ := by
    change #(Σ n, E.Formula (Option (Fin n))) ≤ ℵ₀
    exact mk_le_aleph0
  rw [he]
  have hb := Substructure.lift_card_closure_le (L := K) (s := A)
  simp only [lift_id] at hb
  exact hb.trans_lt (max_lt hk (add_lt_of_lt hk.le ha (hc.trans_lt hk)))

theorem large {M : Type u} [E.Structure M] [Infinite M] {κ : Cardinal.{u}}
    (h : SaturatedAt E M κ) (hm : #M < κ) : False := by
  let A : Set M := Set.univ
  let := constantsOn.structure (Subtype.val : A → M)
  let L := E[[A]]
  let T := L.completeTheory M
  have hc : L.card ≤ #M := by
    have : IsEmpty E.Symbols := ⟨by rintro (⟨_, x⟩ | ⟨_, x⟩) <;> cases x⟩
    have hzero : E.card = 0 := mk_eq_zero _
    unfold L
    rw [card_withConstants, hzero]
    simp [A]
  obtain ⟨N, ⟨e⟩, hn⟩ := exists_elementaryEmbedding_card_eq_of_ge L M κ
    (by simpa using hc.trans hm.le) (by simpa using hm.le)
  have : Nonempty N := Nonempty.map e inferInstance
  have ht : N ⊨ T := (e.theory_model_iff T).mp inferInstance
  have ns : ¬ Function.Surjective e := fun hs =>
    hm.not_ge (hn ▸ mk_le_of_surjective hs)
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨y, hy⟩ := ns
  have hr : T.typeOf (fun _ : Unit => y) ∈ T.realizedTypes M Unit := by
    rw [show T.realizedTypes M Unit = Set.univ from h A (by simpa [A] using hm)]
    trivial
  obtain ⟨v, hv⟩ := hr
  let a : A := ⟨v (), Set.mem_univ _⟩
  let φ : L.Formula Unit := (Term.var ()).equal (E.con a).term
  have hp : Formula.equivSentence φ ∈ T.typeOf v :=
    Theory.CompleteType.formula_mem_typeOf.mpr (by
      rw [show φ = (Term.var ()).equal (E.con a).term from rfl, Formula.realize_equal,
        Term.realize_var, Term.realize_constants]
      rfl)
  rw [hv, Theory.CompleteType.formula_mem_typeOf] at hp
  unfold φ at hp
  rw [Formula.realize_equal, Term.realize_var, Term.realize_constants] at hp
  exact hy (v ()) ((e.map_constants (E.con a)).trans hp.symm)

end OMA.Aux_mo_136745

open OMA.Aux_mo_136745

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136745.main) := by
  intro h
  let : E.Structure ℕ := ⟨fun {_} f => (nomatch f), fun {_} r => nomatch r⟩
  let T := E.completeTheory ℕ
  have hk := isSingular_aleph_omega0
  obtain ⟨M, γ, a, hs, hg, _, hf⟩ := h E T _ (completeTheory.isComplete E ℕ)
    hk.aleph0_le hk.cof_ord_lt (stable hk.aleph0_le T)
  have hi : E.infiniteTheory ⊆ T := Theory.model_iff_subset_completeTheory.mp
    ((model_infiniteTheory_iff E).mpr (inferInstance : Infinite ℕ))
  have : Infinite M := (model_infiniteTheory_iff E).mp
    (Theory.model_iff_subset_completeTheory.mpr
      (hi.trans (Theory.model_iff_subset_completeTheory.mp M.is_model)))
  exact large hs (small (by simp) (mk_range_le.trans_lt (by rwa [mk_toType])) hf)
