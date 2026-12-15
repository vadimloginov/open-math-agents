import OMAStatements.S_mo_470913
import Mathlib

-- Problem: mo-470913
-- Upstream: https://mathoverflow.net/questions/470913
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




open OMA.S_mo_470913
namespace OMA.Aux_mo_470913

universe v
variable {X : Type*} {A B : Type v} [TopologicalSpace X] {U : A → Set X} {V : B → Set X}
  {D : (A →₀ ℤ) →+ (B →₀ ℤ)} {s : Set X} {c : A →₀ ℤ}

omit [TopologicalSpace X] in
lemma outside (hc : Inside U c s) {a : A} {x : X} (hx : x ∈ U a) (hn : x ∉ s) :
    c a = 0 := by
  by_contra h
  exact hn (hc a h hx)

lemma boundary (hd : Faces U V D) (hs : IsClosed s) (hc : Inside U c s) :
    Inside V (D c) s := by
  intro b hb x hx
  by_contra hn
  apply hb
  rw [← c.sum_single]
  unfold Finsupp.sum
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have he : (D (Finsupp.single a (1 : ℤ))) b = (0 : ℤ) := by
    by_contra h
    exact hn (closure_minimal (hc a (Finsupp.mem_support_iff.mp ha)) hs (hd a b h hx))
  have eq : Finsupp.single a (c a) = c a • Finsupp.single a (1 : ℤ) := by
    simp [Finsupp.smul_single]
  rw [eq, map_zsmul, Finsupp.smul_apply, he, smul_zero]

end OMA.Aux_mo_470913

open OMA.Aux_mo_470913

theorem OMA.solution : type_of% @OMA.S_mo_470913.main := by
  classical
  intro X inst A B C U V D d f T t c z w hf ht hT ha hd hdd hc hz h0 hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a h
    by_contra hn
    simp [lowerCut, hn] at h
  · intro a h x hx
    change t ≤ f x
    by_contra! hlt
    have low : U a ⊆ {y | f y ≤ t} := by
      intro y hy
      change f y ≤ t
      by_contra! hgt
      have hit := (ha a).1.intermediate_value hx hy hf.continuousOn
        (show t ∈ Set.Icc (f x) (f y) from ⟨hlt.le, hgt.le⟩)
      exact hlt.ne ((ha a).2 hit x hx)
    simp [lowerCut, low] at h
  · intro l hl
    have eq : D (c - l) = w - (D l + z) := by
      rw [map_sub, hc]
      abel
    refine ⟨?_, by simp [hdd, hz], by abel, eq⟩
    intro b hb x hx
    change f x = t
    apply le_antisymm
    · by_contra! h
      have hl' := boundary hd (isClosed_le hf (continuous_const (y := t))) hl.1
      have h₁ := outside hl' hx (not_le.mpr h)
      have h₂ := outside h0 hx (ne_of_gt (ht.trans_lt h))
      exact hb (by simp [h₁, h₂])
    · by_contra! h
      have hr := boundary hd (isClosed_le (continuous_const (y := t)) hf) hl.2
      have h₁ := outside hr hx (not_le.mpr h)
      have h₂ := outside hw hx (ne_of_lt (h.trans_le hT))
      rw [eq, Finsupp.sub_apply, h₂, zero_sub, neg_eq_zero] at h₁
      exact hb h₁
  · intro s l r hst hl hr
    refine ⟨?_, by rw [map_sub]; abel⟩
    intro a h x hx
    change s ≤ f x ∧ f x ≤ t
    rw [Finsupp.sub_apply, sub_ne_zero] at h
    constructor
    · by_contra! hlt
      have h₁ := outside hl.2 hx (not_le.mpr hlt)
      have h₂ := outside hr.2 hx (not_le.mpr (hlt.trans_le hst))
      simp only [Finsupp.sub_apply, sub_eq_zero] at h₁ h₂
      exact h (h₂.symm.trans h₁)
    · by_contra! hgt
      exact h ((outside hr.1 hx (not_le.mpr hgt)).trans
        (outside hl.1 hx (not_le.mpr (hst.trans_lt hgt))).symm)
