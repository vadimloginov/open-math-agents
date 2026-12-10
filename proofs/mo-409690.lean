import OMAStatements.S_mo_409690
import Mathlib

-- Problem: mo-409690
-- Upstream: https://mathoverflow.net/questions/409690
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_409690

open OMA.S_mo_409690

theorem extendChar {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (hi : Function.Injective i) (χ : A →+ QModZ) :
    ∃ φ : B →+ QModZ, φ.comp i = χ := by
  let : Module.Injective ℤ QModZ := (Module.Baer.of_divisible QModZ).injective
  obtain ⟨v, hv⟩ := Module.Injective.out i.toIntLinearMap hi χ.toIntLinearMap
  exact ⟨v.toAddMonoidHom, AddMonoidHom.ext hv⟩

theorem through {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (χ : A →+ QModZ) (h : i.ker ≤ χ.ker) :
    ∃ φ : B →+ QModZ, φ.comp i = χ := by
  let e := QuotientAddGroup.quotientKerEquivRange i
  let v : i.range →+ QModZ :=
    (QuotientAddGroup.lift i.ker χ h).comp e.symm.toAddMonoidHom
  obtain ⟨φ, hφ⟩ := extendChar i.range.subtype Subtype.val_injective v
  refine ⟨φ, AddMonoidHom.ext fun x => ?_⟩
  have hx := DFunLike.congr_fun hφ (i.rangeRestrict x)
  change φ (i x) = v (i.rangeRestrict x) at hx
  rw [show (φ.comp i) x = φ (i x) from rfl, hx]
  change QuotientAddGroup.lift i.ker χ h (e.symm (i.rangeRestrict x)) = χ x
  rw [show i.rangeRestrict x = e (QuotientAddGroup.mk x) from rfl, e.symm_apply_apply]
  exact QuotientAddGroup.lift_mk _ _ _

theorem openSubgroupInside {P : Type} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] (hP : HasCompactOpenProfiniteSubgroup P)
    {O : Set P} (hO : IsOpen O) (h0 : 0 ∈ O) :
    ∃ V : AddSubgroup P, IsOpen (V : Set P) ∧ (V : Set P) ⊆ O := by
  classical
  obtain ⟨U, hUo, hUc, hsep⟩ := hP
  let I := {W : AddSubgroup P // IsOpen (W : Set P)}
  let S : I → Set P := fun W => (W.val : Set P)
  have hc : IsCompact ((U : Set P) \ O) := hUc.diff hO
  have hclosed : ∀ i : I, IsClosed (S i) :=
    fun i => i.val.isClosed_of_isOpen i.property
  have hemp : ((U : Set P) \ O) ∩ ⋂ i, S i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hu : x ∈ U := hx.1.1
    have hn : x ≠ 0 := fun he => hx.1.2 (he.symm ▸ h0)
    obtain ⟨W, hWo, hxW⟩ := hsep x hu hn
    exact hxW (Set.mem_iInter.mp hx.2 ⟨W, hWo⟩)
  obtain ⟨t, ht⟩ := hc.elim_finite_subfamily_closed S hclosed hemp
  let V := U ⊓ ⨅ i ∈ t, (i : I).val
  have hV : (V : Set P) = (U : Set P) ∩ ⋂ i ∈ t, S i := by
    ext x
    simp [V, S]
  refine ⟨V, ?_, ?_⟩
  · rw [hV]
    exact hUo.inter (isOpen_biInter_finset fun i _ => i.property)
  · rw [hV]
    intro x hx
    by_contra hn
    have hh : x ∈ ((U : Set P) \ O) ∩ ⋂ i ∈ t, S i :=
      ⟨⟨hx.1, hn⟩, hx.2⟩
    rw [ht] at hh
    exact hh

theorem middle {H P : Type} [AddCommGroup H] [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    (hP : HasCompactOpenProfiniteSubgroup P) (f : H →+ P)
    (hd : DiscreteTopology (Set.range f)) (φ : H →+ QModZ) :
    φ.comp f.ker.subtype = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ := by
  constructor
  · intro hφ
    let z : Set.range f := ⟨0, ⟨0, f.map_zero⟩⟩
    have hz : IsOpen ({z} : Set (Set.range f)) := isOpen_discrete _
    obtain ⟨O, hO, hOz⟩ := isOpen_induced_iff.mp hz
    have h0 : (0 : P) ∈ O := by
      have : z ∈ (Subtype.val : Set.range f → P) ⁻¹' O := by
        rw [hOz]
        exact Set.mem_singleton z
      exact this
    obtain ⟨V, hVo, hVO⟩ := openSubgroupInside hP hO h0
    let q := QuotientAddGroup.mk' V
    let i := q.comp f
    have hk : i.ker ≤ φ.ker := by
      intro x hx
      have hxV : f x ∈ V := by
        change q (f x) = 0 at hx
        change f x ∈ q.ker at hx
        rwa [QuotientAddGroup.ker_mk'] at hx
      have hfx : f x = 0 := by
        let a : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
        have ha : a ∈ (Subtype.val : Set.range f → P) ⁻¹' O := hVO hxV
        rw [hOz] at ha
        exact congrArg Subtype.val (Set.mem_singleton_iff.mp ha)
      exact DFunLike.congr_fun hφ ⟨x, hfx⟩
    obtain ⟨χ, hχ⟩ := through i φ hk
    let : DiscreteTopology (P ⧸ V) := QuotientAddGroup.discreteTopology_iff.mpr hVo
    have hχc : @Continuous (P ⧸ V) QModZ _ ⊥ χ :=
      @continuous_of_discreteTopology (P ⧸ V) _ _ QModZ ⊥ χ
    have hqc : Continuous q := QuotientAddGroup.continuous_mk
    exact ⟨⟨χ.comp q, @Continuous.comp P (P ⧸ V) QModZ _ _ ⊥ q χ hχc hqc⟩, hχ⟩
  · rintro ⟨ψ, hψ⟩
    rw [← hψ]
    ext x
    change ψ.toHom (f x) = 0
    rw [show f x = 0 from x.property, map_zero]

theorem cokernel {H P C : Type} [AddCommGroup H] [AddCommGroup P] [AddCommGroup C]
    (f : H →+ P) (g : (H →+ QModZ) →+ C) (hg : Function.Surjective g)
    (hk : ∀ φ : H →+ QModZ, g φ = 0 ↔ φ.comp f.ker.subtype = 0) :
    ∃ e : C ≃+ (f.ker →+ QModZ), ∀ φ : H →+ QModZ, e (g φ) = φ.comp f.ker.subtype := by
  let r : (H →+ QModZ) →+ (f.ker →+ QModZ) :=
    { toFun := fun φ => φ.comp f.ker.subtype
      map_zero' := by ext x; rfl
      map_add' := by intro a b; ext x; rfl }
  have hr : Function.Surjective r :=
    fun χ => extendChar f.ker.subtype Subtype.val_injective χ
  have heq : g.ker = r.ker := by
    ext φ
    exact hk φ
  let e := (QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq heq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective r hr))
  refine ⟨e, fun φ => ?_⟩
  change e (g φ) = r φ
  change (QuotientAddGroup.quotientKerEquivOfSurjective r hr)
    (QuotientAddGroup.quotientAddEquivOfEq heq
      ((QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm (g φ))) = r φ
  rw [show g φ = QuotientAddGroup.quotientKerEquivOfSurjective g hg (QuotientAddGroup.mk φ) from rfl,
    AddEquiv.symm_apply_apply]
  rfl

theorem topologyBounded {P : Type} [AddCommGroup P] [TopologicalSpace P]
    (n : ℕ) (hn : 0 < n) (hp : ∀ p : P, n • p = 0) (ψ : P →+ QModZ) :
    @Continuous P QModZ _ ⊥ ψ ↔ Continuous ψ := by
  constructor
  · intro h
    exact continuous_le_rng bot_le h
  · intro h
    let T : Set QModZ := {x | n • x = 0}
    have hf : T.Finite := AddCircle.finite_torsion 1 hn
    let : Finite T := hf.to_subtype
    have hm : ∀ p : P, ψ p ∈ T := by
      intro p
      change n • ψ p = 0
      rw [← map_nsmul, hp, map_zero]
    have hT : Continuous (fun p => (⟨ψ p, hm p⟩ : T)) := h.subtype_mk hm
    have hv : @Continuous T QModZ _ ⊥ Subtype.val :=
      @continuous_of_discreteTopology T _ _ QModZ ⊥ Subtype.val
    exact @Continuous.comp P T QModZ _ _ ⊥ _ _ hv hT

end OMA.Aux_mo_409690

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  intro H P _ _ _ _ _ hP f hd
  open OMA.Aux_mo_409690 in
  refine ⟨fun χ => extendChar f.ker.subtype Subtype.val_injective χ,
    middle hP f hd, ?_, topologyBounded⟩
  intro C _ g hg hk
  apply OMA.Aux_mo_409690.cokernel f g hg
  intro φ
  exact (hk φ).trans (OMA.Aux_mo_409690.middle hP f hd φ).symm
