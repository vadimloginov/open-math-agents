import OMAStatements.S_mo_223486
import Mathlib

-- Problem: mo-223486
-- Upstream: https://mathoverflow.net/questions/223486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open FirstOrder FirstOrder.Language Filter OMA.S_mo_223486
namespace OMA.Aux_mo_223486

lemma compact {D B : Type} (R : D → B → Prop)
    (h : ∀ s : Finset D, ∃ b, ∀ d ∈ s, R d b) :
    ∃ U : Ultrafilter B, ∀ d, ∀ᶠ b in U, R d b := by
  classical
  choose f hf using h
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.map f atTop)
  refine ⟨U, fun d => Filter.Eventually.filter_mono hU ?_⟩
  apply eventually_map.mpr
  exact (eventually_ge_atTop {d}).mono fun s hs => hf s d (hs (by simp))

lemma transfer {I P : Type} (T : I → Type) [∀ i, lang.Structure (T i)]
    [∀ i, Nonempty (T i)] [lang.Structure P]
    (h : ∀ φ : lang.Sentence, (∀ i, T i ⊨ φ) → P ⊨ φ) :
    IntoProduct (L := lang) T P := by
  classical
  let D := {φ : lang.Formula P // φ.Realize id}
  have fin : ∀ s : Finset D, ∃ a : TargetIndex I T P,
      ∀ d ∈ s, d.val.Realize a.2 := by
    intro s
    let ψ := Formula.iInf (fun d : s => d.val.val)
    have hp : ψ.Realize (id : P → P) :=
      Formula.realize_iInf.mpr fun d => d.val.property
    have hc : P ⊨ ψ.exClosure := by
      refine (Formula.realize_exClosure ψ).mpr ⟨fun a => a.val, ?_⟩
      exact (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
        (v := fun a => a.val) (v' := id) (fun _ => rfl)).2 hp
    have ht : ∃ i, T i ⊨ ψ.exClosure := by
      by_contra! hn
      exact (Sentence.realize_not _).mp (h ψ.exClosure.not fun i =>
        (Sentence.realize_not _).mpr (hn i)) hc
    obtain ⟨i, hi⟩ := ht
    obtain ⟨v, hv⟩ := (Formula.realize_exClosure ψ).mp hi
    let w : P → T i := fun p => if hm : p ∈ ψ.freeVarFinset then v ⟨p, hm⟩
      else Classical.choice inferInstance
    have hw : ψ.Realize w :=
      (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id) (v := v)
        w (by intro a; simp [w])).1 hv
    exact ⟨⟨i,w⟩, fun d hd => Formula.realize_iInf.mp hw ⟨d,hd⟩⟩
  obtain ⟨W, hw⟩ := compact (fun (d : D) (a : TargetIndex I T P) =>
    d.val.Realize a.2) fin
  let F := fun a : TargetIndex I T P => T a.1
  let g : P → ∀ a, F a := fun p a => a.2 p
  refine ⟨W, ⟨⟨fun p => (g p : (W : Filter _).Product F), ?_⟩⟩⟩
  intro n φ x
  have pos : ∀ θ : lang.Formula (Fin n), θ.Realize x →
      θ.Realize (fun k => (g (x k) : (W : Filter _).Product F)) := by
    intro θ hx
    apply (Ultraproduct.realize_formula_cast (M := F) (u := W) θ (g ∘ x)).mpr
    exact (hw ⟨θ.relabel x, Formula.realize_relabel.mpr hx⟩).mono fun a ha =>
      Formula.realize_relabel.mp ha
  exact ⟨fun ht => by
    by_contra hn
    exact Formula.realize_not.mp (pos φ.not (Formula.realize_not.mpr hn)) ht, pos φ⟩

end OMA.Aux_mo_223486

open OMA.Aux_mo_223486

theorem OMA.solution : type_of% @OMA.S_mo_223486.main := by
  classical
  intro M J _ E A V _
  constructor
  · intro h
    let D := {φ : lang.Sentence // ∀ X, Expansion E A X ⊨ φ}
    let R := fun (d : D) (j : J) => ∀ X, Level E A V j X ⊨ d.val
    have fin : ∀ s : Finset D, ∃ j, ∀ d ∈ s, R d j := by
      intro s
      obtain ⟨j, hj⟩ := h (Formula.iInf fun d : s => d.val.val)
        (fun X => Formula.realize_iInf.mpr fun d => d.val.property X)
      exact ⟨j, fun d hd X => Formula.realize_iInf.mp (hj X) ⟨d,hd⟩⟩
    obtain ⟨U, hu⟩ := compact R fin
    refine ⟨U, fun X => transfer (Expansion E A) ?_⟩
    intro φ hφ
    apply (Ultraproduct.sentence_realize (M := fun j => Level E A V j (X j))
      (u := U) φ).mpr
    exact (hu ⟨φ,hφ⟩).mono fun j hj => hj (X j)
  · rintro ⟨U, hu⟩ φ hφ
    by_contra! hn
    choose X hx using hn
    obtain ⟨W, ⟨f⟩⟩ := hu X
    have hp := (f.map_sentence φ).mpr
      ((Ultraproduct.sentence_realize (M := fun a : TargetIndex _ (Expansion E A)
        ((U : Filter J).Product (fun j => Level E A V j (X j))) => Expansion E A a.1)
        (u := W) φ).mpr (Eventually.of_forall fun a => hφ a.1))
    obtain ⟨j,hj⟩ := ((Ultraproduct.sentence_realize
      (M := fun j => Level E A V j (X j)) (u := U) φ).mp hp).exists
    exact hx j hj
