import OMAStatements.S_mo_119582
import Mathlib

-- Problem: mo-119582
-- Upstream: https://mathoverflow.net/questions/119582
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_119582
open OMA.S_mo_119582

lemma one_mem : (1 : ℂ) ∈ gaussianLattice :=
  AddSubgroup.subset_closure (by simp)

lemma half_out : (1 / 2 : ℂ) ∉ gaussianLattice := by
  have integral : ∀ z ∈ gaussianLattice, ∃ n : ℤ, z.re = n := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m+n, by simp [hm, hn]⟩
    | neg x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨-m, by simp [hm]⟩
  intro h
  obtain ⟨n, hn⟩ := integral _ h
  norm_num at hn
  have h₀ : (0 : ℝ) < n := by linarith
  have h₁ : (n : ℝ) < 1 := by linarith
  norm_cast at h₀ h₁
  omega

noncomputable def f : AffineAutA where
  linear := (LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ)
  preserves_lattice := by
    intro v
    change (_ ∧ v.2 ∈ gaussianLattice) ↔ (v.1 ∈ gaussianLattice ∧ -v.2 ∈ gaussianLattice)
    simp
  trans := (1/2, 1/2)

lemma comm (p : AbelianSurface) : f.toFun (-p) = -f.toFun p := by
  induction p using QuotientAddGroup.induction_on with
  | _ z =>
    change (QuotientAddGroup.mk (-z.1 + 1/2, - -z.2 + 1/2) : AbelianSurface) =
      QuotientAddGroup.mk (-(z.1 + 1/2), -(-z.2 + 1/2))
    rw [QuotientAddGroup.eq]
    constructor <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
      ring_nf <;> exact gaussianLattice.neg_mem one_mem

lemma inv (p : AbelianSurface) : f.toFun (f.toFun p) = p := by
  induction p using QuotientAddGroup.induction_on with
  | _ z =>
    change (QuotientAddGroup.mk (z.1 + 1/2 + 1/2, -(-z.2 + 1/2) + 1/2) : AbelianSurface) =
      QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    constructor <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring_nf
    · exact gaussianLattice.neg_mem one_mem
    · exact gaussianLattice.zero_mem

lemma free (p : AbelianSurface) : f.toFun p ≠ p ∧ f.toFun p ≠ -p := by
  induction p using QuotientAddGroup.induction_on with
  | _ z =>
    change (QuotientAddGroup.mk (z.1 + 1/2, -z.2 + 1/2) : AbelianSurface) ≠ QuotientAddGroup.mk z ∧
      (QuotientAddGroup.mk (z.1 + 1/2, -z.2 + 1/2) : AbelianSurface) ≠ QuotientAddGroup.mk (-z)
    constructor <;> intro h <;> rw [QuotientAddGroup.eq] at h
    · have a : -(z.1 + 1/2) + z.1 ∈ gaussianLattice := h.1
      apply half_out
      convert gaussianLattice.neg_mem a using 1
      ring
    · have a : -(-z.2 + 1/2) + -z.2 ∈ gaussianLattice := h.2
      apply half_out
      convert gaussianLattice.neg_mem a using 1
      ring

end OMA.Aux_mo_119582

open OMA.Aux_mo_119582 OMA.S_mo_119582 in
theorem OMA.solution : type_of% @OMA.S_mo_119582.main := by
  refine ⟨f, comm, inv, ?_, ?_, ?_⟩
  · rintro (q | ⟨p, l⟩)
    · induction q using Quotient.inductionOn with
      | _ x =>
        apply congrArg Sum.inl
        apply Quotient.sound
        exact Or.inl (inv x.1)
    · simp only [AffineAutA.inducedOnKummer, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · exact Subtype.ext (inv p.1)
      · induction l using Projectivization.ind with
        | _ v hv =>
          rw [Projectivization.map_mk, Projectivization.map_mk]
          congr 1
          exact Prod.ext rfl (neg_neg v.2)
  · rintro (q | ⟨p, l⟩)
    · induction q using Quotient.inductionOn with
      | _ x =>
        intro h
        have a := Quotient.exact (Sum.inl.inj h)
        exact a.elim (free x.1).1 (free x.1).2
    · intro h
      exact (free p.1).1 (congrArg (fun y => y.1.val) (Sum.inr.inj h))
  · change LinearMap.det (LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (-(LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = -1
    simp [LinearMap.det_prodMap]
