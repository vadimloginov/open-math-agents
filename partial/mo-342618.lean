import OMAStatements.S_mo_342618
import Mathlib.Algebra.MonoidAlgebra.Support
-- ID: mo-342618
-- UTC: 2026-12-26T16:50:00Z
-- Source: c589bf2637bca4f14aec91d46aa590eb93a86bf6
-- Model: GPT-6
-- Missing: deduce a uniform vanishing length from either derived-length equality.
open MonoidAlgebra

theorem OMA.partial_1 (K G : Type*) [Field K] [Group G] [Finite G] (n : ℕ)
    (van : ∀ l : List (commutatorSet G), l.length = n →
      (l.map (fun g => (single g.val (1 : K) - 1 : MonoidAlgebra K G))).prod = 0) :
    Nat.card (commutator G) ≤ 2 ^ n := by
  classical
  let d := fun g : commutatorSet G => (single g.val (1 : K) - 1 : MonoidAlgebra K G)
  by_contra! big
  have aux : ∀ m ≤ n, ∃ l : List (commutatorSet G), l.length = m ∧
      (l.map d).prod ≠ 0 ∧ (l.map d).prod.coeff.support.card ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, by simp, by simp [one_def]⟩
    | succ m ih =>
      intro hm
      obtain ⟨l, hl, hx, hc⟩ := ih (by omega)
      let x := (l.map d).prod
      have ex : ∃ g, x * d g ≠ 0 := by
        by_contra! h
        let H : Subgroup G :=
          { carrier := {g | ∀ a, x.coeff (a * g) = x.coeff a}
            one_mem' := by simp
            mul_mem' := by
              intro a b ha hb t
              rw [← mul_assoc, hb, ha]
            inv_mem' := by
              intro a ha t
              exact (show x.coeff (t * a⁻¹ * a) = x.coeff (t * a⁻¹) from ha _).symm.trans
                (by simp) }
        have sub : commutator G ≤ H := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          intro g hg a
          have e := h ⟨g,hg⟩
          simp only [d, mul_sub, mul_one, sub_eq_zero] at e
          simpa using (congrArg (fun z : MonoidAlgebra K G => z.coeff (a*g)) e).symm
        obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr
          (show x.coeff ≠ 0 from fun e => hx (coeff_inj.mp e))
        let f : commutator G → x.coeff.support := fun g => ⟨a * g.val, by
          exact Finsupp.mem_support_iff.mpr (fun e => Finsupp.mem_support_iff.mp ha ((show x.coeff (a * g.val) = x.coeff a from sub g.property a).symm.trans e))⟩
        have b := Nat.card_le_card_of_injective f (by
          intro g t e
          exact Subtype.ext (mul_left_cancel (congrArg Subtype.val e)))
        rw [Nat.card_eq_fintype_card (α := ↥x.coeff.support), Fintype.card_coe] at b
        exact big.not_ge (b.trans (hc.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      obtain ⟨g,hg⟩ := ex
      refine ⟨l ++ [g], by simp [hl], by simpa [x] using hg, ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
      change (x * (single g.val 1 - 1)).coeff.support.card ≤ _
      rw [mul_sub, mul_one, coeff_sub, pow_succ, mul_two]
      exact (Finset.card_le_card Finsupp.support_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_le_card (support_coeff_mul_single_subset x 1 g.val)).trans
            (Finset.card_image_le.trans hc)) hc))
  obtain ⟨l,hl,h,_⟩ := aux n le_rfl
  exact h (van l hl)
