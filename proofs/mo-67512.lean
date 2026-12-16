import OMAStatements.S_mo_67512
import Mathlib

-- Problem: mo-67512
-- Upstream: https://mathoverflow.net/questions/67512
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_67512
open OMA.S_mo_67512 WeierstrassCurve Affine

def curve (K : Type) [Field K] : WeierstrassCurve K := ⟨0,0,0,1,0⟩

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

instance elliptic : (curve K).IsElliptic := by
  constructor
  norm_num [isUnit_iff_ne_zero, Δ, b₂, b₄, b₆, b₈, curve]

lemma count (s : Finset K) (hs : ∀ x : K, x ∈ s ↔ x ^ 3 + x = 0) :
    Nat.card (twoTorsion (curve K)) = s.card + 1 := by
  have hn (x : s) : (curve K).toAffine.Nonsingular x 0 := by
    apply equation_iff_nonsingular.mp
    simpa [equation_iff, curve] using ((hs x).mp x.property).symm
  let f : Option ↥s → twoTorsion (curve K)
    | none => 0
    | some x => ⟨.some x 0 (hn x), by
        change 2 • (Point.some _ _ (hn x)) = 0
        rw [two_smul, ← neg_eq_iff_add_eq_zero, Point.neg_some, Point.some.injEq]
        simp [negY, curve]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_|a) (_|b) h
      · rfl
      · exact absurd (congrArg Subtype.val h) (by change Point.zero ≠ Point.some _ _ (hn b); exact nofun)
      · exact absurd (congrArg Subtype.val h) (by change Point.some _ _ (hn a) ≠ Point.zero; exact nofun)
      · exact congrArg Option.some (Subtype.ext (Point.some.inj (congrArg Subtype.val h)).1)
    · rintro ⟨p,hp⟩
      change 2 • p = 0 at hp
      cases p with
      | zero => exact ⟨none,rfl⟩
      | some x y h =>
        rw [two_smul, ← neg_eq_iff_add_eq_zero, Point.neg_some, Point.some.injEq] at hp
        have hy := hp.2
        simp [negY, curve] at hy
        have : y = 0 := by linear_combination -hy / 2
        subst y
        have hx : x ∈ s := by
          rw [hs]
          symm
          simpa [equation_iff, curve] using h.1
        exact ⟨some ⟨x,hx⟩,rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_coe]

end OMA.Aux_mo_67512

open OMA.Aux_mo_67512 OMA.S_mo_67512 Complex

theorem OMA.solution : type_of% @OMA.S_mo_67512.main := by
  have hr : Nat.card (twoTorsion (curve ℝ)) = 2 := by
    rw [count {0}]
    · simp
    intro x
    rw [Finset.mem_singleton, show x ^ 3 + x = x * (x ^ 2 + 1) by ring, mul_eq_zero]
    simp [show x ^ 2 + 1 ≠ 0 by positivity]
  refine ⟨curve ℝ, inferInstance, ?_, ?_, inferInstance,
    ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩, ?_⟩
  · obtain ⟨a,b,h,_⟩ := Nat.card_eq_two_iff.mp hr
    let : Nontrivial (twoTorsion (curve ℝ)) := ⟨a,b,h⟩
    obtain ⟨p,hp⟩ := exists_ne (0 : twoTorsion (curve ℝ))
    exact ⟨p.val, addOrderOf_eq_prime (show 2 • p.val = 0 from p.property)
      (fun he => hp (Subtype.ext he))⟩
  · rintro ⟨e⟩
    have h := Nat.card_congr e.toEquiv
    rw [hr, IsAddKleinFour.card_four] at h
    contradiction
  · have hb : (curve ℝ).baseChange ℂ = curve ℂ := by
      ext <;> simp [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [hb]
    have hc : Nat.card (twoTorsion (curve ℂ)) = 4 := by
      rw [count {0,I,-I}]
      · have hi : I ≠ -I := by
          intro h
          have := congrArg Complex.im h
          norm_num at this
        simp [hi, I_ne_zero, Ne.symm I_ne_zero]
      intro x
      have hf : x ^ 3 + x = x * ((x - I) * (x + I)) := by
        linear_combination x * I_sq
      rw [hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
      simp
    let G := ↥(twoTorsion (curve ℂ))
    have : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · have he : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩
        exact False.elim (by change Nat.card G = 4 at hc; omega)
      exact h
    have ht (p : G) : 2 • p = 0 := Subtype.ext p.property
    have : IsAddKleinFour G := by
      refine ⟨hc, dvd_antisymm (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr ht) ?_⟩
      obtain ⟨p,hp⟩ := exists_ne (0 : G)
      simpa only [addOrderOf_eq_prime (ht p) hp] using AddMonoid.addOrder_dvd_exponent p
    exact IsAddKleinFour.nonempty_addEquiv
