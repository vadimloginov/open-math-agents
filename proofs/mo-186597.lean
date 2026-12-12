import OMAStatements.S_mo_186597
import Mathlib

-- Problem: mo-186597
-- Upstream: https://mathoverflow.net/questions/186597
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_186597
namespace OMA.Aux_mo_186597
variable {X : Type}

lemma monoMeet {i : Set X → Set X} (h : ∀ S T, i (S ∩ T) = i S ∩ i T)
    {S T : Set X} (e : S ⊆ T) : i S ⊆ i T := by
  have a := h S T
  rw [Set.inter_eq_self_of_subset_left e] at a
  exact fun x hx => (show x ∈ i S ∩ i T from a ▸ hx).2

lemma form {j : Set X → Set X} (h : IsLTOperator j) (S : Set X) :
    j S = S ∪ j ∅ := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (h.1 S) (monoMeet h.2.2 (Set.empty_subset S)))
  intro x hx
  by_cases e : x ∈ S
  · exact Or.inl e
  right
  have a : x ∈ j S ∩ j Sᶜ := ⟨hx, h.1 _ e⟩
  rwa [← h.2.2, Set.inter_compl_self] at a

def opens (i : {i : Set X → Set X // IsInteriorOp i}) :
    {O : Set (Set X) // IsTopology O} := by
  refine ⟨{U | i.val U = U}, i.property.2.2.1, ?_, ?_⟩
  · intro U V hu hv
    exact (i.property.2.2.2 U V).trans (congrArg₂ (· ∩ ·) hu hv)
  · intro F h
    refine Set.Subset.antisymm (i.property.1 _) ?_
    rintro x ⟨U, hu, hx⟩
    exact monoMeet i.property.2.2.2 (S := U) (T := {z | ∃ V ∈ F, z ∈ V}) (fun y hy => ⟨U, hu, hy⟩)
      (by rwa [show i.val U = U from h U hu])

def inside (O : Set (Set X)) (S : Set X) := {x | ∃ U ∈ O, U ⊆ S ∧ x ∈ U}

lemma isOpenInside {O : Set (Set X)} (h : IsTopology O) (S : Set X) :
    inside O S ∈ O := by
  have a := h.2.2 {U | U ∈ O ∧ U ⊆ S} (fun _ hu => hu.1)
  simpa only [inside, Set.mem_ofPred_eq, and_assoc] using a

lemma insideSub (O : Set (Set X)) (S : Set X) : inside O S ⊆ S := by
  rintro x ⟨_, _, h, hx⟩
  exact h hx

lemma fixed {O : Set (Set X)} {S : Set X} (h : S ∈ O) : inside O S = S :=
  Set.Subset.antisymm (insideSub O S) (fun _ hx => ⟨S, h, Set.Subset.rfl, hx⟩)

def interiorOf (O : {O : Set (Set X) // IsTopology O}) :
    {i : Set X → Set X // IsInteriorOp i} := by
  refine ⟨inside O.val, insideSub _, fun S => fixed (isOpenInside O.property S),
    fixed O.property.1, ?_⟩
  intro S T
  ext x
  constructor
  · rintro ⟨U, hu, hs, hx⟩
    exact ⟨⟨U, hu, fun _ hy => (hs hy).1, hx⟩, ⟨U, hu, fun _ hy => (hs hy).2, hx⟩⟩
  · rintro ⟨⟨U, hu, hs, hx⟩, ⟨V, hv, ht, hy⟩⟩
    exact ⟨U ∩ V, O.property.2.1 U V hu hv, fun _ hz => ⟨hs hz.1, ht hz.2⟩, hx, hy⟩

lemma products {i : Set X → Set X} (h : IsInteriorOp i) (F G : X → Type) (x : X) :
    Nonempty (GermCarrier i h (fun y => F y × G y) x ≃
      GermCarrier i h F x × GermCarrier i h G x) := by
  let f : GermCarrier i h (fun y => F y × G y) x →
      GermCarrier i h F x × GermCarrier i h G x :=
    fun g => (germMap h (fun _ => Prod.fst) x g, germMap h (fun _ => Prod.snd) x g)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    unfold f germMap at e₁ e₂
    dsimp only [Quotient.lift_mk] at e₁ e₂
    obtain ⟨U, hu, hx, hp, hq, ep⟩ := Quotient.exact e₁
    obtain ⟨V, hv, hy, hr, hs, eq⟩ := Quotient.exact e₂
    apply Quotient.sound
    exact ⟨U ∩ V, by rw [h.2.2.2, hu, hv], ⟨hx, hy⟩, fun _ hz => hp hz.1,
      fun _ hz => hq hz.1, fun y hz => Prod.ext (ep y hz.1) (eq y hz.2)⟩
  · rintro ⟨a,b⟩
    refine Quotient.inductionOn₂ a b ?_
    intro p q
    let W := p.1.1 ∩ q.1.1
    have hw : i W = W := by unfold W; rw [h.2.2.2, p.1.2.1, q.1.2.1]
    have hx : x ∈ W := ⟨p.1.2.2, q.1.2.2⟩
    refine ⟨Quotient.mk (germSetoid i h (fun y => F y × G y) x)
      ⟨⟨W, hw, hx⟩, fun y hy => (p.2 y hy.1, q.2 y hy.2)⟩, Prod.ext ?_ ?_⟩
    · exact Quotient.sound ⟨W, hw, hx, fun _ z => z, fun _ z => z.1, fun _ _ => rfl⟩
    · exact Quotient.sound ⟨W, hw, hx, fun _ z => z, fun _ z => z.2, fun _ _ => rfl⟩

end OMA.Aux_mo_186597
open OMA.Aux_mo_186597

theorem OMA.solution : type_of% @OMA.S_mo_186597.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    constructor
    · refine ⟨⟨fun j => j.val ∅, fun B => ⟨fun S => S ∪ B, ?_⟩, ?_, ?_⟩⟩
      · exact ⟨fun _ => Set.subset_union_left, fun S => by ext; simp,
          fun S T => by ext; simp only [Set.mem_union, Set.mem_inter_iff]; tauto⟩
      · intro j
        exact Subtype.ext (funext fun S => (form j.property S).symm)
      · intro B
        exact Set.empty_union B
    · intro j h
      refine ⟨form h, fun S T => ?_⟩
      rw [form h (S ∪ T), form h S, form h T]
      ext
      simp only [Set.mem_union]
      tauto
  · intro X
    refine ⟨⟨opens, interiorOf, ?_, ?_⟩⟩
    · intro i
      apply Subtype.ext
      funext S
      change inside (opens i).val S = i.val S
      refine Set.Subset.antisymm ?_ (fun _ hx =>
        ⟨i.val S, i.property.2.1 S, i.property.1 S, hx⟩)
      rintro x ⟨U, hu, hs, hx⟩
      exact monoMeet i.property.2.2.2 hs (by rwa [show i.val U = U from hu])
    · intro O
      apply Subtype.ext
      ext S
      change inside O.val S = S ↔ S ∈ O.val
      exact ⟨fun e => e ▸ isOpenInside O.property S, fixed⟩
  · intro X a b hab
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro S x hx
      rcases hx with h | ⟨rfl,h⟩
      · exact h x
      · exact h
    · intro S
      ext x
      constructor
      · intro hx
        exact hx.elim (fun h => h x) (fun h => h.1.symm ▸ h.2)
      · intro hx
        exact hx.elim (fun h => Or.inl (fun _ => Or.inl h))
          (fun h => Or.inr ⟨h.1, Or.inr ⟨rfl, h.2⟩⟩)
    · ext
      simp [sierpinskiInt]
    · intro S T
      ext
      simp only [sierpinskiInt, Set.mem_ofPred_eq, Set.mem_inter_iff]
      grind
    · refine ⟨{a}, {a}ᶜ, fun e => ?_⟩
      have hb : b ∈ sierpinskiInt a ({a} ∪ {a}ᶜ) := Or.inl (by simp)
      rw [e] at hb
      simp only [sierpinskiInt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff] at hb
      rcases hb with (h | h) | (h | h)
      · exact hab (h b).symm
      · exact hab h.1.symm
      · exact h a rfl
      · exact hab h.1.symm
    · intro A
      by_cases h : b ∈ A
      · refine ⟨{b}, fun e => ?_⟩
        have hb : b ∈ sierpinskiInt a {b} := e.symm ▸ (show b ∈ ({b} : Set X) ∩ A from ⟨rfl,h⟩)
        rcases hb with g | g
        · exact hab (g a)
        · exact hab g.1.symm
      · refine ⟨Set.univ, fun e => ?_⟩
        have hb : b ∈ sierpinskiInt a Set.univ := Or.inl (fun _ => trivial)
        rw [e] at hb
        exact h hb.2
  · intro X i h
    refine ⟨?_, ?_, products h, ?_⟩
    · intro F x g
      exact Quotient.inductionOn g fun _ => ⟨rfl, rfl, rfl⟩
    · intro x
      refine ⟨⟨fun _ => (), fun _ => Quotient.mk (germSetoid i h (fun _ => Unit) x)
        ⟨⟨Set.univ, h.2.2.1, trivial⟩, fun _ _ => ()⟩, ?_, fun _ => rfl⟩⟩
      intro g
      refine Quotient.inductionOn g fun p => Quotient.sound ?_
      exact ⟨p.1.1, p.1.2.1, p.1.2.2, fun _ _ => trivial, fun _ z => z, fun _ _ => rfl⟩
    · intro S
      ext x
      constructor
      · rintro ⟨g⟩
        refine Quotient.inductionOn g fun p => ?_
        have hs : p.1.1 ⊆ S := fun y hy => (p.2 y hy).down
        exact monoMeet h.2.2.2 hs (by rw [p.1.2.1]; exact p.1.2.2)
      · intro hx
        exact ⟨Quotient.mk (germSetoid i h (fun y => PLift (y ∈ S)) x)
          ⟨⟨i S, h.2.1 S, hx⟩, fun _ hy => ⟨h.1 S hy⟩⟩⟩
