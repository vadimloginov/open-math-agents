import OMAStatements.S_mo_365581
import Mathlib

-- Problem: mo-365581
-- Upstream: https://mathoverflow.net/questions/365581
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry


namespace OMA.Aux_mo_365581
open CategoryTheory.Limits Opposite

lemma shrink (X : Scheme.{0}) (K : Set (X × X)) (hc : IsCompact K)
    (hs : ∀ z ∈ K, ∃ A : Set X, IsClopen A ∧ z.1 ∈ A ∧ z.2 ∉ A) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ z ∈ K, z.1 ∈ V → z.2 ∈ V → False := by
  apply hc.induction_on (p := fun L => ∃ V : X.Opens, x ∈ V ∧
    ∀ z ∈ L, z.1 ∈ V → z.2 ∈ V → False)
  · exact ⟨⊤, trivial, fun _ h => False.elim h⟩
  · rintro s t h ⟨V, hx, hv⟩
    exact ⟨V, hx, fun z hz => hv z (h hz)⟩
  · rintro s t ⟨V, hx, hv⟩ ⟨W, hy, hw⟩
    refine ⟨V ⊓ W, ⟨hx, hy⟩, ?_⟩
    rintro z (h|h) a b
    · exact hv z h a.1 b.1
    · exact hw z h a.2 b.2
  · intro z hz
    obtain ⟨A, ha, h₁, h₂⟩ := hs z hz
    refine ⟨A ×ˢ Aᶜ, mem_nhdsWithin_of_mem_nhds
      ((ha.isOpen.prod ha.isClosed.isOpen_compl).mem_nhds ⟨h₁, h₂⟩), ?_⟩
    by_cases h : x ∈ A
    · exact ⟨⟨A, ha.isOpen⟩, h, fun _ hy _ hb => hy.2 hb⟩
    · exact ⟨⟨Aᶜ, ha.isClosed.isOpen_compl⟩, h, fun _ hy ha' _ => ha' hy.1⟩

lemma glue (F : Sheaf Scheme.zariskiTopology.{0} (Type 0))
    {J : Type} (X : J → Scheme.{0}) (q : ∀ j, yoneda.obj (X j) ⟶ F.obj)
    (ho : ∀ j, IsOpenImmersion.presheaf (q j))
    (hc : ∀ (T : Scheme.{0}) (g : yoneda.obj T ⟶ F.obj) (t : T),
      ∃ (j : J) (S : Scheme.{0}) (a : S ⟶ X j) (b : S ⟶ T) (s : S),
        b s = t ∧ yoneda.map a ≫ q j = yoneda.map b ≫ g) :
    F.obj.IsRepresentable := by
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc q) := by
    constructor
    intro T u
    let g : yoneda.obj T ⟶ F.obj := yonedaEquiv.symm u
    let R := fun j => (ho j).rep.pullback g
    let p : ∀ j, R j ⟶ T := fun j => (ho j).rep.snd g
    have cov : ∀ t, ∃ j y, p j y = t := by
      intro t
      obtain ⟨j, S, a, b, s, hs, e⟩ := hc T g t
      refine ⟨j, (ho j).rep.lift' a b e s, ?_⟩
      rw [← Scheme.Hom.comp_apply, show (ho j).rep.lift' a b e ≫ p j = b from
        (ho j).rep.lift'_snd a b e, hs]
    let C : T.OpenCover := Scheme.Cover.mkOfCovers J R p cov
      (fun j => (ho j).property_snd g)
    refine GrothendieckTopology.superset_covering _ ?_ C.mem_grothendieckTopology
    rintro W k ⟨Y, l, _, ⟨j⟩, rfl⟩
    change J at j
    change W ⟶ R j at l
    let d := l ≫ (ho j).rep.fst' g
    refine ⟨(Sigma.ι (fun j => yoneda.obj (X j)) j).app (op W) d, ?_⟩
    have eq : yoneda.map d ≫ q j = yoneda.map (l ≫ p j) ≫ g := by
      unfold d p
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ((ho j).rep.isPullback' g).w]
    have e := congrArg (fun m => yonedaEquiv m) eq
    rw [← NatTrans.comp_app_apply, Sigma.ι_desc]
    rw [← yonedaEquiv_naturality g, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at e
    simp only [g, Equiv.apply_symm_apply] at e
    exact e
  exact Scheme.LocalRepresentability.isRepresentable ho

end OMA.Aux_mo_365581

open OMA.S_mo_365581 OMA.Aux_mo_365581

theorem OMA.solution : type_of% @OMA.S_mo_365581.main := by
  intro F I U f K het he hc hk hd hs
  choose V hx hv using fun i => shrink (U i) (K i) (hk i) (hs i)
  refine glue F (J := Σ i, U i) (fun j => (V j.1 j.2).toScheme)
    (fun j => chart (F := F) (f j.1) (V j.1 j.2)) ?_ ?_
  · rintro ⟨i, x⟩
    have hm : Mono (chart (F := F) (f i) (V i x)) := by
      rw [NatTrans.mono_iff_mono_app]
      rintro ⟨T⟩
      rw [mono_iff_injective]
      intro a b hab
      change T ⟶ (V i x).toScheme at a b
      apply (cancel_mono (V i x).ι).mp
      by_contra hn
      obtain ⟨t, ht⟩ := hd i T (a ≫ (V i x).ι) (b ≫ (V i x).ι) hab hn
      exact hv i x _ ht (a t).property (b t).property
    refine ⟨(he i (V i x)).rep, ?_⟩
    intro A B g fst snd h
    exact het snd ((he i (V i x)).property g fst snd h)
      (yoneda.mono_of_mono_map (h.mono_snd_of_mono hm))
  · intro T g t
    obtain ⟨i, x, S, a, b, s, h, e⟩ := hc V hx T g t
    exact ⟨⟨i, x⟩, S, a, b, s, h, e⟩
