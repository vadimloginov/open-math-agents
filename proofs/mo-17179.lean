import OMAStatements.S_mo_17179
import Mathlib

-- Problem: mo-17179
-- Upstream: https://mathoverflow.net/questions/17179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set


namespace OMA.Aux_mo_17179

open OMA.S_mo_17179

variable {G P B : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace P] [TopologicalSpace B] [MulAction G P] {p : P → B}

lemma move (h : IsPrincipalBundle G p) {x y : P} (he : p x = p y) :
    ∃! g : G, g • x = y := by
  obtain ⟨U, _, hu, φ, hp, ha⟩ := h.2.2 (p x)
  let a : p ⁻¹' U := ⟨x, hu⟩
  let b : p ⁻¹' U := ⟨y, show p y ∈ U from he ▸ hu⟩
  have hm (g : G) : g • a.val ∈ p ⁻¹' U := by
    change p (g • x) ∈ U
    rwa [h.2.1]
  refine ⟨(φ b).2 / (φ a).2, ?_, ?_⟩
  · suffices ∀ g : G, g * (φ a).2 = (φ b).2 → g • x = y from
      this _ (div_mul_cancel _ _)
    intro g hg
    apply congrArg Subtype.val (show (⟨g • a.val, hm g⟩ : p ⁻¹' U) = b from ?_)
    apply φ.injective
    rw [ha]
    exact Prod.ext (Subtype.ext ((hp a).trans (he.trans (hp b).symm))) hg
  · intro g hg
    have eq : (⟨g • a.val, hm g⟩ : p ⁻¹' U) = b := Subtype.ext hg
    have hh := ha g a (hm g)
    rw [eq] at hh
    exact (eq_div_iff_mul_eq').2 (congrArg Prod.snd hh.symm)

end OMA.Aux_mo_17179

open OMA.Aux_mo_17179

theorem OMA.solution : type_of% @OMA.S_mo_17179.main := by
  intro G X Y B _ _ _ _ _ _ _ _ p q h k f cf hf ha
  have inj : Function.Injective f := by
    intro x z hx
    obtain ⟨g, hg, _⟩ := move h ((hf x).symm.trans ((congrArg q hx).trans (hf z)))
    have eq : g • f x = f x := by rw [← ha, hg, hx]
    have eg := (move k (x := f x) rfl).unique eq (one_smul G _)
    rw [eg, one_smul] at hg
    exact hg
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨U, _, hu, φ, hp, _⟩ := h.2.2 (q y)
    let x := φ.symm (⟨q y, hu⟩, 1)
    have he : p x.val = q y := by rw [← hp x]; simp [x]
    obtain ⟨g, hg, _⟩ := move k ((hf x.val).trans he)
    exact ⟨g • x.val, (ha _ _).trans hg⟩
  let e := Equiv.ofBijective f ⟨inj, sur⟩
  refine ⟨⟨e, cf, ?_⟩, fun _ => rfl⟩
  change Continuous e.symm
  apply continuous_iff_continuousAt.2
  intro y
  obtain ⟨U, ou, hu, φ, hp, hφ⟩ := h.2.2 (q y)
  obtain ⟨V, ov, hv, ψ, hq, hψ⟩ := k.2.2 (q y)
  let W := q ⁻¹' (U ∩ V)
  have hy : y ∈ W := ⟨hu, hv⟩
  apply ContinuousWithinAt.continuousAt _ (((ou.inter ov).preimage k.1).mem_nhds hy)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hy]
  suffices Continuous (W.domRestrict e.symm) from this.continuousAt
  let b : W → U := fun z => ⟨q z.val, z.property.1⟩
  have cb : Continuous b := (k.1.comp continuous_subtype_val).subtype_mk _
  let s : W → p ⁻¹' U := fun z => φ.symm (b z, 1)
  have cs : Continuous s := φ.symm.continuous.comp (cb.prodMk continuous_const)
  have hs (z : W) : φ (s z) = (b z, 1) := φ.apply_symm_apply _
  have ps (z : W) : p (s z).val = q z.val := by rw [← hp, hs]
  have fs (z : W) : q (f (s z).val) = q z.val := (hf _).trans (ps z)
  let t : W → q ⁻¹' V := fun z => ⟨f (s z).val, show q (f (s z).val) ∈ V from
    (fs z).symm ▸ z.property.2⟩
  let u : W → q ⁻¹' V := fun z => ⟨z.val, z.property.2⟩
  have ct : Continuous t := (cf.comp (continuous_subtype_val.comp cs)).subtype_mk _
  have cu : Continuous u := continuous_subtype_val.subtype_mk _
  let g : W → G := fun z => (ψ (u z)).2 / (ψ (t z)).2
  have cg : Continuous g := (ψ.continuous.comp cu).snd.div' (ψ.continuous.comp ct).snd
  have ce : W.domRestrict e.symm = fun z => (φ.symm (b z, g z)).val := by
    funext z
    have hm : g z • (s z).val ∈ p ⁻¹' U := by
      change p _ ∈ U
      rw [h.2.1, ps]
      exact z.property.1
    have eq : φ.symm (b z, g z) = ⟨g z • (s z).val, hm⟩ := by
      apply φ.injective
      rw [φ.apply_symm_apply, hφ, hs]
      simp
    rw [eq]
    apply e.injective
    change e (e.symm z.val) = f (g z • (s z).val)
    rw [e.apply_symm_apply, ha]
    have hn : g z • (t z).val ∈ q ⁻¹' V := by
      change q (g z • f (s z).val) ∈ V
      rw [k.2.1, fs]
      exact z.property.2
    suffices (⟨g z • (t z).val, hn⟩ : q ⁻¹' V) = u z from
      congrArg Subtype.val this.symm
    apply ψ.injective
    rw [hψ]
    exact Prod.ext (Subtype.ext ((hq _).trans ((fs z).trans (hq (u z)).symm)))
      (div_mul_cancel _ _)
  rw [ce]
  exact continuous_subtype_val.comp (φ.symm.continuous.comp (cb.prodMk cg))
