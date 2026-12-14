import OMAStatements.S_mo_144583
import Mathlib

-- Problem: mo-144583
-- Upstream: https://mathoverflow.net/questions/144583
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_144583

open FirstOrder FirstOrder.Language CategoryTheory
open scoped FirstOrder

universe u v w a b c d

def joined (C : Type a) [Category.{b} C] : Prop :=
  Nonempty C ∧ ∀ A B : C, ∃ D : C, Nonempty (A ⟶ D) ∧ Nonempty (B ⟶ D)

lemma transfer {C : Type a} [Category.{b} C] {D : Type c} [Category.{d} D]
    (e : C ≌ D) (h : joined C) : joined D := by
  refine ⟨h.1.map e.functor.obj, fun A B => ?_⟩
  obtain ⟨X, ⟨f⟩, ⟨g⟩⟩ := h.2 (e.inverse.obj A) (e.inverse.obj B)
  exact ⟨e.functor.obj X, ⟨e.counitIso.inv.app A ≫ e.functor.map f⟩,
    ⟨e.counitIso.inv.app B ≫ e.functor.map g⟩⟩

variable {L : FirstOrder.Language.{u,v}} {M N : Type w} [L.Structure M] [L.Structure N] [Nonempty N]

lemma finiteWitness (h : M ≅[L] N) (φ : L.Formula M) (hp : φ.Realize id) :
    ∃ f : M → N, φ.Realize f := by
  classical
  have hm : M ⊨ φ.exClosure := by
    refine (Formula.realize_exClosure φ).2 ⟨fun a => a.val, ?_⟩
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := fun a => a.val) (v' := id) (fun _ => rfl)).2 hp
  obtain ⟨v, hv⟩ := (Formula.realize_exClosure φ).1
    ((elementarilyEquivalent_iff.1 h φ.exClosure).1 hm)
  let f := fun a => if ha : a ∈ φ.freeVarFinset then v ⟨a, ha⟩ else Classical.choice ‹Nonempty N›
  exact ⟨f, (BoundedFormula.realize_restrictFreeVar f (by unfold f; grind)).1 hv⟩

lemma common (h : M ≅[L] N) :
    ∃ (P : Type (max u v w)) (_st : L.Structure P), Nonempty P ∧
      Nonempty (M ↪ₑ[L] P) ∧ Nonempty (N ↪ₑ[L] P) := by
  classical
  let I := Finset (L.Formula M)
  have aux (s : I) : ∃ f : M → N, ∀ φ : L.Formula M, φ ∈ s → (Formula.Realize φ f ↔ Formula.Realize φ id) := by
    let ψ : s → L.Formula M := fun p => if p.val.Realize id then p.val else p.val.not
    have hs : (Formula.iInf ψ).Realize id := by
      apply Formula.realize_iInf.2
      intro p
      unfold ψ
      split <;> simp_all only [Formula.realize_not, not_false_eq_true]
    obtain ⟨f, hf⟩ := finiteWitness h _ hs
    refine ⟨f, fun φ hp => ?_⟩
    have ht := Formula.realize_iInf.1 hf ⟨φ, hp⟩
    by_cases he : φ.Realize id <;> simp [ψ, he] at ht ⊢ <;> exact ht
  choose f hf using aux
  let U := Ultrafilter.of (Filter.atTop : Filter I)
  let A : I → Type w := fun _ => N
  let P := Filter.Product (U : Filter I) A
  refine ⟨P, inferInstance, inferInstance, ⟨⟨fun m => (fun s => f s m : P), ?_⟩⟩,
    ⟨⟨fun n => ((fun _ : I => n : ∀ i, A i) : P), ?_⟩⟩⟩
  · intro n φ x
    refine (Ultraproduct.realize_formula_cast (u := U) (M := A) φ
      (fun i s => f s (x i))).trans ?_
    refine Iff.trans (Filter.eventually_congr ?_) Filter.eventually_const
    refine Filter.Eventually.filter_mono (Ultrafilter.of_le _) (Filter.eventually_atTop.2
      ⟨{φ.relabel x}, fun s hs => ?_⟩)
    simpa only [Formula.realize_relabel, Function.comp_def, id_eq] using
      hf s (φ.relabel x) (hs (Finset.mem_singleton_self _))
  · intro n φ x
    exact (Ultraproduct.realize_formula_cast (u := U) (M := A) φ
      (fun i _ => x i)).trans (Filter.eventually_const (f := (U : Filter I)) (p := φ.Realize x))

lemma lifted {T : L.Theory} (X : Theory.ModelType.{u,v,max u v} T) :
    X ≅[L] (Theory.ModelType.ulift.{u,v,max u v,w} X) :=
  StrongHomClass.elementarilyEquivalent (L := L)
    (Equiv.ulift.{w,max u v}.symm : X ≃ _).inducedStructureEquiv

lemma criterion (T : L.Theory) :
    T.IsComplete ↔ joined (Theory.ModelType.{u,v,max u v w} T) := by
  constructor
  · intro h
    refine ⟨⟨Theory.ModelType.ulift.{u,v,max u v,w} h.1.some⟩, fun X Y => ?_⟩
    obtain ⟨P, st, ne, ⟨f⟩, ⟨g⟩⟩ := common (h.models_elementarily_equivalent X Y)
    let Z := f.elementarilyEquivalent.toModel T
    exact ⟨Z, ⟨f⟩, ⟨g⟩⟩
  · rintro ⟨⟨X⟩, hj⟩
    apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.2
    refine ⟨Theory.Model.isSatisfiable X, fun A B => ?_⟩
    obtain ⟨D, ⟨f⟩, ⟨g⟩⟩ := hj A.ulift B.ulift
    exact ((lifted.{u,v,w} A).trans
      (ElementaryEmbedding.elementarilyEquivalent (L := L) f)).trans
      ((lifted.{u,v,w} B).trans
        (ElementaryEmbedding.elementarilyEquivalent (L := L) g)).symm

end OMA.Aux_mo_144583

open OMA.Aux_mo_144583

theorem OMA.solution : type_of% @OMA.S_mo_144583.main := by
  intro C inst S L T e
  exact (criterion T).trans ⟨transfer e.symm, transfer e⟩
