import OMAStatements.S_mo_424095
import Mathlib

-- Problem: mo-424095
-- Upstream: https://mathoverflow.net/questions/424095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped ComplexConjugate in
theorem OMA.aux_unit {u : ℂ} (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_424095.main := by
  have hU : ∀ u : OMA.S_mo_424095.U, ‖u.1‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 u.2
  have hD : ∀ u : OMA.S_mo_424095.D, ‖u.1‖ ≤ 1 := fun u => mem_closedBall_zero_iff.1 u.2
  have hc : ∀ u : OMA.S_mo_424095.U, u.1 * conj u.1 = 1 := fun u => OMA.aux_unit (hU u)
  let f1 : OMA.S_mo_424095.D × OMA.S_mo_424095.U → OMA.S_mo_424095.S3 := fun x =>
    ⟨(x.1.1 * conj x.2.1, x.2.1), by
      rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_mul, RCLike.norm_conj, hU x.2, mul_one]
      exact max_eq_right (hD x.1)⟩
  let f2 : OMA.S_mo_424095.U × OMA.S_mo_424095.D → OMA.S_mo_424095.S3 := fun y =>
    ⟨(y.1.1, y.2.1 * conj y.1.1), by
      rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_mul, RCLike.norm_conj, hU y.1, mul_one]
      exact max_eq_left (hD y.2)⟩
  have c1 : Continuous f1 := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have c2 : Continuous f2 := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)))
  have : CompactSpace OMA.S_mo_424095.D :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have : CompactSpace OMA.S_mo_424095.U :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : ℂ) 1)
  refine ⟨Sum.elim f1 f2, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (Sum.elim f1 f2) := c1.sumElim c2
    refine hcont.isClosedMap.isQuotientMap hcont ?_
    rintro ⟨⟨p, q⟩, h⟩
    have h' : max ‖p‖ ‖q‖ = 1 := by
      rw [← Prod.norm_mk]; exact mem_sphere_zero_iff_norm.1 h
    have hp : ‖p‖ ≤ 1 := h' ▸ le_max_left _ _
    have hq : ‖q‖ ≤ 1 := h' ▸ le_max_right _ _
    rcases max_choice ‖p‖ ‖q‖ with hm | hm
    · have hp1 : ‖p‖ = 1 := hm.symm.trans h'
      refine ⟨.inr (⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, ⟨q * p, mem_closedBall_zero_iff.2 ?_⟩), ?_⟩
      · rw [norm_mul, hp1, mul_one]; exact hq
      · apply Subtype.ext
        refine Prod.ext rfl ?_
        change q * p * conj p = q
        rw [mul_assoc, OMA.aux_unit hp1, mul_one]
    · have hq1 : ‖q‖ = 1 := hm.symm.trans h'
      refine ⟨.inl (⟨p * q, mem_closedBall_zero_iff.2 ?_⟩, ⟨q, mem_sphere_zero_iff_norm.2 hq1⟩), ?_⟩
      · rw [norm_mul, hq1, mul_one]; exact hp
      · apply Subtype.ext
        refine Prod.ext ?_ rfl
        change p * q * conj q = p
        rw [mul_assoc, OMA.aux_unit hq1, mul_one]
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    have h1 : z.1 * conj w.1 = z'.1 * conj w'.1 := congrArg (fun t => t.1.1) h
    have h2 : w.1 = w'.1 := congrArg (fun t => t.1.2) h
    have h3 : z.1 = z'.1 := by
      rw [← h2] at h1
      linear_combination w.1 * h1 - (z.1 - z'.1) * hc w
    exact Prod.ext (Subtype.ext h3) (Subtype.ext h2)
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : b.1 * conj a.1 = b'.1 * conj a'.1 := congrArg (fun t => t.1.2) h
    have h2 : a.1 = a'.1 := congrArg (fun t => t.1.1) h
    have h3 : b.1 = b'.1 := by
      rw [← h2] at h1
      linear_combination a.1 * h1 - (b.1 - b'.1) * hc a
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
  · rintro ⟨z, w⟩ ⟨a, b⟩
    change f1 (z, w) = f2 (a, b) ↔ ‖z.1‖ = 1 ∧ a.1 = z.1 * conj w.1 ∧ b.1 = z.1
    constructor
    · intro h
      have h1 : z.1 * conj w.1 = a.1 := congrArg (fun t => t.1.1) h
      have h2 : w.1 = b.1 * conj a.1 := congrArg (fun t => t.1.2) h
      refine ⟨?_, h1.symm, ?_⟩
      · have := congrArg norm h1
        rwa [norm_mul, RCLike.norm_conj, hU w, hU a, mul_one] at this
      · linear_combination (-b.1) * hc a - a.1 * h2 - w.1 * h1 + z.1 * hc w
    · rintro ⟨hz, h1, h2⟩
      apply Subtype.ext
      refine Prod.ext h1.symm ?_
      change w.1 = b.1 * conj a.1
      rw [h1, h2, map_mul, Complex.conj_conj, ← mul_assoc, OMA.aux_unit hz, one_mul]
