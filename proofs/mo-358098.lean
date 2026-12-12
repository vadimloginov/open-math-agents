import OMAStatements.S_mo_358098
import Mathlib

-- Problem: mo-358098
-- Upstream: https://mathoverflow.net/questions/358098
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358098
open OMA.S_mo_358098

variable {G : Type} [TopologicalSpace G] [Group G]

abbrev Q (G : Type) [Group G] := Quotient (conjSetoid G)
abbrev q (x : G) : Q G := Quotient.mk (conjSetoid G) x

omit [TopologicalSpace G] in
lemma turn (x y : G) : q (x * y) = q (y * x) :=
  Quotient.sound ⟨y, by group⟩

lemma invClass {f : C(G, ℂ)} (hf : f ∈ classFunctionSubalgebra G)
    (x y : G) (h : (conjSetoid G).r x y) : f x = f y := by
  obtain ⟨g, rfl⟩ := h
  change ∀ a b, f (a * b) = f (b * a) at hf
  rw [hf (g * x) (g⁻¹), inv_mul_cancel_left]

lemma opened [IsTopologicalGroup G] : IsOpenQuotientMap (q (G := G)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro s hs
  have he : q ⁻¹' (q '' s) = ⋃ g : G, (fun x => g * x * g⁻¹) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨g, hg⟩ := Quotient.exact e.symm
      exact Set.mem_iUnion.mpr ⟨g, show g * x * g⁻¹ ∈ s from hg.symm ▸ hy⟩
    · intro h
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp h
      exact ⟨_, hg, (show q x = q (g * x * g⁻¹) from Quotient.sound ⟨g, rfl⟩).symm⟩
  have hm : Topology.IsQuotientMap (q (G := G)) := isQuotientMap_quotient_mk'
  rw [← hm.isOpen_preimage, he]
  exact isOpen_iUnion fun g => hs.preimage (by fun_prop)

lemma haus [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : T2Space (Q G) := by
  apply (t2Space_iff_of_isOpenQuotientMap opened).2
  let F : G × G → G × G := fun p => (p.1, p.2 * p.1 * p.2⁻¹)
  have he : {p : G × G | q p.1 = q p.2} = Set.range F := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact (show q x = q y from h)
      exact ⟨(x,g), Prod.ext rfl hg⟩
    · rintro ⟨⟨a,g⟩, e⟩
      change q x = q y
      change (a, g * a * g⁻¹) = (x,y) at e
      cases e
      exact Quotient.sound ⟨g, rfl⟩
  rw [he]
  exact (isCompact_range (show Continuous F by unfold F; fun_prop)).isClosed

lemma sep [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (x y : Q G)
    (h : ∀ f : C(Q G, ℂ), f x = f y) : x = y := by
  let : T2Space (Q G) := haus
  by_contra hn
  obtain ⟨f, hx, hy, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr hn)
  have e : (f x : ℂ) = f y := h ⟨_, Complex.continuous_ofReal.comp f.continuous⟩
  rw [show f x = 0 from hx (Set.mem_singleton x),
      show f y = 1 from hy (Set.mem_singleton y)] at e
  simp at e

lemma compat [IsTopologicalGroup G] [CompactSpace G] :
    cocommSubalgebra (classicalCoprod G) (classicalFlip G) = classFunctionSubalgebra G := by
  apply StarSubalgebra.ext
  intro f
  change classicalCoprod G f = classicalFlip G (classicalCoprod G f) ↔
    ∀ x y, f (x * y) = f (y * x)
  exact ⟨fun h x y => DFunLike.congr_fun h (x,y),
    fun h => ContinuousMap.ext fun p => h p.1 p.2⟩

end OMA.Aux_mo_358098

open OMA.S_mo_358098 OMA.Aux_mo_358098
open scoped CStarAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_358098.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ _ _
    refine ⟨inferInstance, haus, opened.isOpenMap, ?_⟩
    let P := ContinuousMap.compStarAlgHom' ℂ ℂ
      (⟨q, continuous_quotient_mk'⟩ : C(G, Q G))
    let R := P.codRestrict (classFunctionSubalgebra G)
      (fun f x y => congrArg f (turn x y))
    have hb : Function.Bijective R := by
      constructor
      · intro f g h
        apply ContinuousMap.ext
        exact fun z => Quotient.inductionOn z fun x =>
          congrArg (fun u : classFunctionSubalgebra G => u.val x) h
      · intro f
        refine ⟨⟨Quotient.lift f.val (invClass f.property),
          f.val.continuous.quotient_lift (invClass f.property)⟩, ?_⟩
        exact Subtype.ext (ContinuousMap.ext fun _ => rfl)
    refine ⟨StarAlgEquiv.ofBijective R hb, fun _ _ => rfl, fun f => ?_⟩
    change ‖P f‖ = ‖f‖
    apply le_antisymm
    · exact ((P f).norm_le (norm_nonneg _)).2 fun x => f.norm_coe_le_norm (q x)
    · exact (f.norm_le (norm_nonneg _)).2 fun z =>
        Quotient.inductionOn z fun x => (P f).norm_coe_le_norm x
  · intro G H _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro φ
      constructor
      · rintro ⟨ψ, hp⟩ g x
        apply Quotient.exact (s := conjSetoid H)
        apply sep
        intro f
        rw [← hp, ← hp]
        exact congrArg (ψ f) (Quotient.sound ⟨g, rfl⟩)
      · intro h
        have hc : Continuous (fun x => q (φ x)) :=
          continuous_quotient_mk'.comp φ.continuous
        have he : ∀ a b, (conjSetoid G).r a b → q (φ a) = q (φ b) := by
          rintro a _ ⟨g, rfl⟩
          exact Quotient.sound (h g a)
        let F : C(Q G, Q H) := ⟨_, hc.quotient_lift (s := conjSetoid G) he⟩
        exact ⟨ContinuousMap.compStarAlgHom' ℂ ℂ F, fun _ _ => rfl⟩
    · intro φ h g x
      apply Quotient.exact (s := conjSetoid H)
      have e : x = g⁻¹ * (g * x) := (inv_mul_cancel_left g x).symm
      change q (φ x) = q (φ (g * x * g⁻¹))
      conv => lhs; rw [e]
      rcases h with h | h <;> rw [h g⁻¹, h (g * x)] <;> apply turn
    · intro K _ _ φ₁ φ₂ h₁ h₂
      constructor
      · intro g x
        obtain ⟨a, ha⟩ := h₁ g x
        change ∃ b, b * φ₂ (φ₁ x) * b⁻¹ = φ₂ (φ₁ (g * x * g⁻¹))
        rw [← ha]
        exact h₂ a _
      · intro ψ₁ ψ₂ ψ₁₂ e₁ e₂ e₁₂
        apply StarAlgHom.ext
        intro f
        apply ContinuousMap.ext
        intro z
        induction z using Quotient.inductionOn with
        | _ x =>
          change ψ₁₂ f (q x) = ψ₁ (ψ₂ f) (q x)
          exact (e₁₂ f x).trans ((e₁ _ x).trans (e₂ _ _)).symm
  · intro A A₂ _ _ Δ σ
    exact isClosed_eq (map_continuous Δ) ((map_continuous σ).comp (map_continuous Δ))
  · intro A A₂ B B₂ _ _ _ _ ΔA σA ΔB σB Φ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨Ψ, e⟩ a ha
      rw [← show (Ψ ⟨a,ha⟩ : B) = Φ a from e _]
      exact (Ψ ⟨a,ha⟩).property
    · intro h
      exact ⟨(Φ.comp (cocommSubalgebra ΔA σA).subtype).codRestrict
        (cocommSubalgebra ΔB σB) (fun a => h a a.property), fun _ => rfl⟩
    · rintro ⟨Φ₂, hs, hd⟩ a ha
      change ΔA a = σA (ΔA a) at ha
      have he := (congrArg Φ₂ ha).trans (hs _)
      change ΔB (Φ a) = σB (ΔB (Φ a))
      rcases hd with hd | hd
      · rw [hd]; exact he
      · rw [hd]; exact congrArg σB he
  · intro G H _ _ _ _ _ _ _ _ _
    rw [compat, compat]
    refine ⟨rfl, fun φ => ?_⟩
    constructor
    · intro h g x
      apply Quotient.exact (s := conjSetoid H)
      apply sep
      intro f
      let F : C(H, ℂ) := ⟨fun y => f (q y), f.continuous.comp continuous_quotient_mk'⟩
      exact invClass (h F (fun a b => congrArg f (turn a b))) x _ ⟨g,rfl⟩
    · intro h f hf x y
      have he := h y (x * y)
      rw [show y * (x * y) * y⁻¹ = y * x by group] at he
      exact invClass hf _ _ he
