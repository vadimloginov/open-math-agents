import OMAStatements.S_mo_191485
-- mo-191485
-- UTC: 2026-12-26T00:12:37Z
-- Source: 519fed8f08ba959db0406568530ffd97797681bd
-- Model: GPT-6
-- This handles all finite-index subgroups, hence finite-index centralizers.
-- For infinite index the transversal need not be finite and a new convex core is needed.
open OMA.S_mo_191485
theorem OMA.partial_1 {G : Type*} [Group G] (hG : VirtuallyCompactSpecial G)
    (K : Subgroup G) [K.FiniteIndex] : VirtuallyCompactSpecial K := by
  obtain ⟨H, hH, m, Γ, φ, hi, C, hn, hc, ha, F, hf, hs, ho⟩ := hG
  let f : H.subgroupOf K →* H :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨H.subgroupOf K, inferInstance, m, Γ, φ.comp f, ?_, C, hn, hc,
    fun x => ha (f x), ?_⟩
  · intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun z : H => (z : G)) (hi e)))
  let L := K.subgroupOf H
  let r : H ⧸ L → H := fun q => q.out⁻¹
  let B := fun (q : H ⧸ L) (y : Artin Γ) => φ (r q) * y
  refine ⟨Set.image2 B Set.univ F, Set.finite_univ.image2 B hf, ?_, ?_⟩
  · rintro _ ⟨q, _, y, hy, rfl⟩
    exact ha _ _ (hs hy)
  · intro x hx
    obtain ⟨y, hy, h, rfl⟩ := ho x hx
    let q : H ⧸ L := QuotientGroup.mk h⁻¹
    have hk : h * q.out ∈ L := by
      have e : h⁻¹⁻¹ * q.out ∈ L := QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
      simpa using e
    let a := h * q.out
    refine ⟨B q y, ⟨q, Set.mem_univ _, y, hy, rfl⟩, ⟨⟨a.val, hk⟩, a.property⟩, ?_⟩
    change φ (h * q.out) * (φ q.out⁻¹ * y) = φ h * y
    rw [← mul_assoc, ← map_mul, mul_inv_cancel_right]

