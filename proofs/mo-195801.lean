import OMAStatements.S_mo_195801
import Mathlib

-- Problem: mo-195801
-- Upstream: https://mathoverflow.net/questions/195801
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_195801

open scoped WithZero
open OMA.S_mo_195801

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

lemma smaller {a b : K} (ha : a ≠ 0) (h : v a < v b) (hb : v b ≤ 1) :
    (-(v b).log).toNat < (-(v a).log).toNat := by
  have ha' := (v.ne_zero_iff).mpr ha
  have hb' := ne_of_gt (lt_of_le_of_lt zero_le h)
  have := (WithZero.log_lt_log ha' hb').mpr h
  have h0 := (WithZero.log_lt_log ha' one_ne_zero).mpr (h.trans_le hb)
  rw [WithZero.log_one] at h0
  omega

lemma best (A : Subring K) {b : K} (hb : b ∈ A) (hn : b ≠ 0) (hl : v b < 1) :
    ∃ t ∈ A, t ≠ 0 ∧ v t < 1 ∧ ∀ a ∈ A, v a < 1 → v a ≤ v t := by
  classical
  have ex : ∃ n : ℕ, ∃ t ∈ A, t ≠ 0 ∧ v t < 1 ∧ (-(v t).log).toNat = n :=
    ⟨_, b, hb, hn, hl, rfl⟩
  obtain ⟨t, ht, hne, hlt, he⟩ := Nat.find_spec ex
  refine ⟨t, ht, hne, hlt, fun a ha hal => le_of_not_gt fun h => ?_⟩
  have han : a ≠ 0 := by
    rintro rfl
    simp at h
  exact (smaller v hne h hal.le).not_ge
    (he.symm ▸ Nat.find_min' ex ⟨a, ha, han, hal, rfl⟩)

structure Good (A : Subring K) : Prop where
  bound : A ≤ v.valuationSubring.toSubring
  divide : ∀ a ∈ A, ∀ b ∈ A, v b = 1 → a / b ∈ A

lemma incl (A : Subring K) : A ≤ centerLocalRing v A :=
  fun x hx => ⟨x, hx, 1, A.one_mem, map_one v, (div_one x).symm⟩

lemma good {A : Subring K} (h : A ≤ v.valuationSubring.toSubring) :
    Good v (centerLocalRing v A) := by
  constructor
  · rintro _ ⟨a, ha, b, _, hb, rfl⟩
    change v (a / b) ≤ 1
    rw [v.map_div, hb, div_one]
    exact h ha
  · rintro _ ⟨a, ha, b, hb, h1, rfl⟩ _ ⟨c, hc, d, hd, h2, rfl⟩ h3
    rw [v.map_div, h2, div_one] at h3
    exact ⟨a * d, A.mul_mem ha hd, b * c, A.mul_mem hb hc,
      by rw [map_mul, h1, h3, mul_one], by rw [div_eq_mul_inv (a / b), inv_div, div_mul_div_comm]⟩

lemma dim (hv : Function.Surjective v) : ringKrullDim v.valuationSubring.toSubring = 1 := by
  obtain ⟨a, ha⟩ := hv (WithZero.exp (1 : ℤ))
  let : v.IsNontrivial := ⟨⟨a, by simp [ha], by simp [ha]⟩⟩
  exact IsDiscreteValuationRing.ringKrullDim_eq_one v.valuationSubring

lemma reach (x : K) (hx : v x ≤ 1) (A : Subring K) (g : Good v A)
    (b : K) (hb : b ∈ A) (hn : b ≠ 0) (ha : x * b ∈ A) :
    ∃ D, Relation.ReflTransGen (BlowupStep v) A D ∧ A ≤ D ∧ Good v D ∧ x ∈ D := by
  have hb' : v b ≤ 1 := g.bound hb
  rcases hb'.eq_or_lt with he | hl
  · exact ⟨A, .refl, le_rfl, g, by simpa [hn] using g.divide _ ha b hb he⟩
  obtain ⟨t, ht, htn, htl, hm⟩ := best v A hb hn hl
  let U := blowupChart v A t
  let D := centerLocalRing v U
  have hU : U ≤ v.valuationSubring.toSubring := by
    apply Subring.closure_le.mpr
    rintro z (hz | ⟨a, ha', hal, rfl⟩)
    · exact g.bound hz
    change v (a / t) ≤ 1
    rw [v.map_div]
    exact div_le_one_of_le₀ (hm a ha' hal) zero_le
  have sub : A ≤ D := fun _ hz => incl v U (Subring.subset_closure (Or.inl hz))
  have frac : ∀ a ∈ A, v a < 1 → a / t ∈ D := fun a ha' hal =>
    incl v U (Subring.subset_closure (Or.inr ⟨a, ha', hal, rfl⟩))
  have hal : v (x * b) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (by rwa [one_mul])
  obtain ⟨E, hE, hDE, gE, hxE⟩ := reach x hx D (good v hU) (b / t)
    (frac b hb hl) (div_ne_zero hn htn) (by rw [← mul_div_assoc]; exact frac _ ha hal)
  exact ⟨E, hE.head ⟨t, ht, htn, htl, hm, rfl⟩, sub.trans hDE, gE, hxE⟩
termination_by (-(v b).log).toNat
decreasing_by
  apply smaller v hn _ ((good v hU).bound (frac b hb hl))
  rw [v.map_div, lt_div_iff₀ (lt_of_le_of_ne zero_le ((v.ne_zero_iff).mpr htn).symm)]
  simpa using mul_lt_mul_of_pos_left htl (lt_of_le_of_ne zero_le ((v.ne_zero_iff).mpr hn).symm)

end OMA.Aux_mo_195801

open OMA.S_mo_195801 OMA.Aux_mo_195801 in
theorem OMA.solution : type_of% @OMA.S_mo_195801.main := by
  intro k K _ _ _ C B _ hB _ _ v hv hcenter hdivisor
  rw [hdivisor]
  refine ⟨?_, dim v hv⟩
  let A := centerLocalRing v C.toSubring
  have many (s : Finset K) (hs : ∀ x ∈ s, v x ≤ 1) :
      ∃ D, Relation.ReflTransGen (BlowupStep v) A D ∧ A ≤ D ∧ Good v D ∧
        ∀ x ∈ s, x ∈ D := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨A, .refl, le_rfl, good v hcenter, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨D, hD, hAD, gD, hmem⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
      obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective C x
      change (a : K) / (b : K) = x at he
      have bn : (b : K) ≠ 0 := by
        exact fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
      have sub : C.toSubring ≤ D := (incl v C.toSubring).trans hAD
      have ha : x * (b : K) ∈ D := by rw [← he, div_mul_cancel₀ _ bn]; exact sub a.property
      obtain ⟨E, hE, hDE, gE, hx⟩ := reach v x (hs x (by simp)) D gD b (sub b.property) bn ha
      refine ⟨E, hD.trans hE, hAD.trans hDE, gE, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hDE (hmem y hy)
  obtain ⟨s, hs⟩ := hB
  have hsub : B.toSubring ≤ v.valuationSubring.toSubring := hdivisor ▸ incl v B.toSubring
  obtain ⟨D, hD, hAD, gD, hmem⟩ := many s (by
    intro x hx
    apply hsub
    change x ∈ B
    rw [← hs]
    exact Algebra.subset_adjoin hx)
  let T : Subalgebra k K := { D with
    algebraMap_mem' := fun r => hAD (incl v C.toSubring (C.algebraMap_mem r)) }
  have hBT : B ≤ T := by
    rw [← hs]
    exact Algebra.adjoin_le (fun x hx => hmem x hx)
  have he : D = v.valuationSubring.toSubring := by
    refine le_antisymm gD.bound ?_
    rw [← hdivisor]
    rintro _ ⟨a, ha, b, hb, h1, rfl⟩
    exact gD.divide a (hBT ha) b (hBT hb) h1
  exact he ▸ hD
