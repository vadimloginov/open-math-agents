import OMAStatements.S_mo_53996
import Mathlib

-- Problem: mo-53996
-- Upstream: https://mathoverflow.net/questions/53996
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_53996

theorem pairSquare (n : ℕ) (H : Type*) [AddCommGroup H] [Finite H]
    (N : ℕ) [NeZero N] (B : H →+ H →+ ZMod N)
    (alt : ∀ x, B x x = 0) (nd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hn : Nat.card H = n) : IsSquare (Nat.card H) := by
  classical
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    have skew (a b : H) : B a b = -B b a := by
      have h := alt (a + b)
      simp only [map_add, AddMonoidHom.add_apply, alt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left (by solve | exact h | exact (add_comm _ _).trans h)
    obtain ⟨x, hx⟩ := Finite.exists_max (fun a => Nat.card (B a).range)
    by_cases hsmall : Nat.card (B x).range ≤ 1
    · have hs : Subsingleton H := by
        suffices hz : ∀ a : H, a = 0 from ⟨fun a b => (hz a).trans (hz b).symm⟩
        intro a
        apply nd
        intro b
        have hc : Nat.card (B a).range = 1 :=
          le_antisymm ((hx a).trans hsmall) Nat.card_pos
        have := (Nat.card_eq_one_iff_unique.mp hc).1
        exact congrArg Subtype.val (Subsingleton.elim ((B a).rangeRestrict b) 0)
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩]
      exact ⟨1, rfl⟩
    obtain ⟨g, hg⟩ := (B x).range.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
    obtain ⟨y, rfl⟩ := (show g ∈ (B x).range by rw [← hg]; exact AddSubgroup.mem_zmultiples g)
    have he : (B x).range = (B y).range := by
      apply AddSubgroup.eq_of_le_of_card_ge _ (hx y)
      rw [← hg, AddSubgroup.zmultiples_le, skew]
      exact (B y).range.neg_mem ⟨x, rfl⟩
    let F := (B x).rangeRestrict.prod (B y).rangeRestrict
    have gen (u : (B x).range) (v : (B y).range) :
        ∃ i j : ℤ, F (i • y + j • x) = (u, v) := by
      obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (show u.val ∈ AddSubgroup.zmultiples (B x y) by rw [hg]; exact u.property)
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (show v.val ∈ AddSubgroup.zmultiples (B y x) by
          rw [skew y x, AddSubgroup.zmultiples_neg, hg, he]; exact v.property)
      refine ⟨i, j, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change B x _ = u.val
        simp only [map_add, map_zsmul, alt, smul_zero, add_zero, hi]
      · change B y _ = v.val
        simp only [map_add, map_zsmul, alt, smul_zero, zero_add, hj]
    have sur : Function.Surjective F := by
      rintro ⟨u,v⟩
      obtain ⟨i,j,h⟩ := gen u v
      exact ⟨_, h⟩
    have card := F.ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective F sur).toEquiv,
      Nat.card_prod, ← congrArg (fun S : AddSubgroup (ZMod N) => Nat.card S) he] at card
    have lt : Nat.card F.ker < n := by
      rw [← hn, card]
      exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_mul_of_lt_of_le
        (lt_of_not_ge hsmall) (le_of_lt (lt_of_not_ge hsmall)))
    let C := (B.comp F.ker.subtype).compl₂ F.ker.subtype
    have reg : ∀ z, (∀ w, C z w = 0) → z = 0 := by
      intro z hz
      apply Subtype.ext
      apply nd
      intro a
      obtain ⟨i,j,h⟩ := gen (F a).1 (F a).2
      have hm : a - (i • y + j • x) ∈ F.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, h]
        exact sub_self _
      have h0 : B z.val (a - (i • y + j • x)) = 0 := hz ⟨_, hm⟩
      have hk : F z.val = 0 := z.property
      have hxz : B x z.val = 0 := congrArg (fun t => t.1.val) hk
      have hyz : B y z.val = 0 := congrArg (fun t => t.2.val) hk
      simpa only [map_sub, map_add, map_zsmul, skew z.val y, skew z.val x,
        hxz, hyz, neg_zero, smul_zero, add_zero, sub_zero] using h0
    have sq := ih _ lt F.ker C (fun z => alt z.val) reg rfl
    rw [card]
    exact IsSquare.mul ⟨_, rfl⟩ sq

end OMA.Aux_mo_53996

theorem OMA.solution : type_of% @OMA.S_mo_53996.main := by
  constructor
  · intro H _ _ N _ _ B alt nd
    rw [← Nat.card_eq_fintype_card]
    exact OMA.Aux_mo_53996.pairSquare _ H N B alt nd rfl
  · intro N d hN hd h
    obtain ⟨k,m,hk,hm,e,s⟩ := Nat.sq_mul_squarefree_of_pos hN
    refine ⟨k,m,hk,hm,?_,e.symm.trans (mul_comm _ _)⟩
    have hd' : 2 * d ≠ 0 := by omega
    apply (Nat.factorization_le_iff_dvd hk.ne' hd').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hpk : p ∣ k
      · rw [Nat.factorization_eq_one_of_squarefree s hp hpk]
        apply (hp.dvd_iff_one_le_factorization hd').mp
        by_contra hn
        obtain ⟨a, ha⟩ := h p hp (by rintro rfl; exact hn (dvd_mul_right _ _))
          (fun hpd => hn (dvd_mul_of_dvd_right hpd 2))
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at ha
          exact pow_ne_zero _ hp.ne_zero ha
        have he := congrArg (fun t : ℕ => t.factorization p) ha
        simp only [hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_mul ha0 ha0, Finsupp.add_apply] at he
        rw [← e, Nat.factorization_mul (pow_ne_zero _ hm.ne') hk.ne',
          Finsupp.add_apply, Nat.factorization_eq_one_of_squarefree s hp hpk,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpk]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime k hp]
      exact Nat.zero_le _
