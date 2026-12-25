import OMAStatements.S_mo_407936
import Mathlib
-- ID: mo-407936
-- UTC: 2026-12-25T11:48:37Z
-- SHA: acbac6b036514dd1a8d95ec9b4725e2c8895bcf7
-- Model: GPT-6
open Polynomial OMA.S_mo_407936
open AdjoinRoot
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_407936.main := by
  constructor
  · intro A _ _ _ 𝒜 _ n B k p hk hp
    have hn : p ≠ 0 := by
      intro h
      have := hp.natDegree
      simp [h, hk.ne] at this
    have : Nontrivial A := by
      by_contra! h
      exact hn (Subsingleton.elim _ _)
    have he : eval₂ ((AdjoinRoot.of p).comp B.Sq) (root p + root p ^ 2) p = 0 := by
      have h := congrArg (AdjoinRoot.mk p) hp.wu
      rw [map_mul, mk_self, zero_mul, ← aeval_eq, aeval_def, eval₂_comp,
        eval₂_add, eval₂_X, eval₂_pow, eval₂_X, eval₂_map, AdjoinRoot.algebraMap_eq] at h
      exact h
    let I := (lcoeff A (k-1)).comp (AdjoinRoot.modByMonicHom hp.monic)
    have hi (q : A[X]) (hq : q.natDegree < k) :
        I (AdjoinRoot.mk p q) = q.coeff (k-1) := by
      dsimp only [I, LinearMap.comp_apply]
      rw [modByMonicHom_mk, (modByMonic_eq_self_iff hp.monic).mpr
        (by rw [degree_eq_natDegree hn, hp.natDegree]; exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hq))]
      rfl
    have powers : ∀ j < k, I (root p ^ j) = if j + 1 = k then 1 else 0 := by
      intro j hj
      rw [← mk_X, ← map_pow, hi _ (by simpa using hj), coeff_X_pow]
      split_ifs <;> first | rfl | omega
    have dual : ∀ y, (∀ z, B.μ (I (y * z)) = 0) → y = 0 := by
      intro y hy
      have hI (z : AdjoinRoot p) : I (y * z) = 0 := by
        apply B.duality
        intro b
        have h := hy (b • z)
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm b] at h
        exact h
      let q := AdjoinRoot.modByMonicHom hp.monic y
      have hq : q.natDegree < k := by
        unfold q
        obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
        rw [modByMonicHom_mk, ← hp.natDegree]
        apply natDegree_modByMonic_lt _ hp.monic
        intro e
        have := hp.natDegree
        simp [e, hk.ne] at this
      have eq : AdjoinRoot.mk p q = y := mk_leftInverse hp.monic y
      by_cases hz : q = 0
      · rw [← eq, hz, map_zero]
      let d := k - 1 - q.natDegree
      have hd : q.natDegree + d = k - 1 := by unfold d; omega
      have h := hI (AdjoinRoot.mk p (X ^ d))
      rw [← eq, ← map_mul, hi _ (by rw [natDegree_mul_X_pow _ hz, hd]; omega),
        ← hd, coeff_mul_X_pow] at h
      have hz : q = 0 := leadingCoeff_eq_zero.mp h
      rw [← eq, hz, map_zero]
    have hunit : IsUnit (fiberClass p) := by
      let J := nilradical (AdjoinRoot p)
      let g := (Ideal.Quotient.mk J).comp (AdjoinRoot.mk p)
      have hg (u : A[X]) : g (p.comp u) = g u ^ k := by
        conv_lhs => arg -1; arg 1; rw [p.as_sum_range_C_mul_X_pow]
        rw [hp.natDegree, Polynomial.sum_comp, map_sum, Finset.sum_eq_single_of_mem k
          (Finset.mem_range.mpr (by omega))]
        · rw [mul_comp, C_comp, pow_comp, X_comp, ← hp.natDegree, ← leadingCoeff,
            hp.monic.leadingCoeff, C_1, one_mul, map_pow]
        intro i hi hne
        have hil : i < k := by simp at hi; omega
        have hm := hp.degree_coeff (k-i) (by omega)
        rw [show k-(k-i) = i by omega] at hm
        have hn : IsNilpotent (p.coeff i) := by
          refine ⟨n+1, ?_⟩
          have h := SetLike.pow_mem_graded (n+1) hm
          rw [B.above _ (by rw [smul_eq_mul]; exact lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_right _ (by omega)))] at h
          exact h
        have hc : g (C (p.coeff i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (show _ ∈ nilradical _ from mem_nilradical.mpr ((hn.map C).map (AdjoinRoot.mk p)))
        rw [mul_comp, C_comp, map_mul, hc, zero_mul]
      have hx := hg X
      rw [comp_X, show g p = 0 by simp [g]] at hx
      have hz : g X = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply mem_nilradical.mpr
        apply IsNilpotent.of_pow (m := k)
        apply mem_nilradical.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_pow]
        exact hx.symm
      have hh := hg (X + 1)
      rw [map_add, hz, map_one, zero_add, one_pow] at hh
      have hn : IsNilpotent (fiberClass p - 1) := by
        apply mem_nilradical.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, map_one, sub_eq_zero]
        exact hh
      simpa using hn.isUnit_one_add
    let S := AdjoinRoot.lift _ _ he
    have hc : CharP A 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) A) 2 (by decide)
    have hr (y z : AdjoinRoot p) (e : S y = fiberClass p * z) : B.Sq (I y) = I z := by
      let T := (X + 1 : A[X])
      let U := (X + X^2 : A[X])
      let r := p.comp T
      have ht : T.comp T = X := by
        simp only [T, add_comp, X_comp, one_comp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hu : U.comp T = U := by
        simp only [U, T, add_comp, X_comp, pow_comp]
        linear_combination CharTwo.add_self_eq_zero (X : A[X]) + CharTwo.add_self_eq_zero (1 : A[X])
      have hdT : T.natDegree = 1 := by simpa [T] using natDegree_X_add_C (1 : A)
      have hdU : U.natDegree = 2 := by
        rw [show U = X + X^2 by rfl, natDegree_add_eq_right_of_natDegree_lt (by simp)]
        simp
      have hdr : r.natDegree = k := by
        simpa [taylor_apply, r, T, hp.natDegree] using natDegree_taylor p (1 : A)
      have mr : r.Monic := hp.monic.comp (by simpa [T] using monic_X_add_C (1 : A)) (by omega)
      have cop : IsCoprime p r := by
        obtain ⟨v,hv⟩ := hunit.exists_right_inv
        obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective v
        obtain ⟨a,ha⟩ := AdjoinRoot.mk_eq_zero.mp
          (show AdjoinRoot.mk p (1 - r*b) = 0 by rw [map_sub,map_one,map_mul,sub_eq_zero]; exact hv.symm)
        exact ⟨a,b,by linear_combination -ha⟩
      let Q := AdjoinRoot.modByMonicHom hp.monic
      have bound (x : AdjoinRoot p) : (Q x).natDegree < k := by
        obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
        unfold Q
        rw [modByMonicHom_mk, ← hp.natDegree]
        apply natDegree_modByMonic_lt _ hp.monic
        intro h
        have := hp.natDegree
        simp [h,hk.ne] at this
      let f := (Q y).map B.Sq
      let q := r * Q z
      let D := f.comp U - (q + q.comp T)
      have hq : q.comp T = p * (Q z).comp T := by
        simp only [q,r,mul_comp,comp_assoc,ht,comp_X]
      have hd : p ∣ D := by
        apply AdjoinRoot.mk_eq_zero.mp
        have hf : AdjoinRoot.mk p (f.comp U) = S y := by
          unfold f U
          rw [← aeval_eq, aeval_def, eval₂_comp, eval₂_add, eval₂_X, eval₂_pow, eval₂_X,
            eval₂_map, AdjoinRoot.algebraMap_eq]
          exact (lift_mk he _).symm.trans (congrArg S (mk_leftInverse hp.monic y))
        unfold D
        rw [map_sub, hf, map_add, hq, map_mul, map_mul, mk_self, zero_mul, add_zero, sub_eq_zero]
        rw [show AdjoinRoot.mk p (Q z) = z from mk_leftInverse hp.monic z]
        exact e
      have hd' : r ∣ D := by
        have hh : D.comp T = D := by
          simp only [D,sub_comp,add_comp,comp_assoc,ht,hu,comp_X,add_comm]
        rw [← hh]
        obtain ⟨a,ha⟩ := hd
        rw [ha,mul_comp]
        exact dvd_mul_right _ _
      have hf : f.natDegree ≤ k-1 := by
        have hl : f.natDegree ≤ (Q y).natDegree := natDegree_map_le
        have := bound y
        omega
      have hqdeg : q.natDegree ≤ k+(k-1) := by
        have hl : q.natDegree ≤ r.natDegree + (Q z).natDegree := natDegree_mul_le
        have := bound z
        omega
      have eq : f.comp U = q + q.comp T := by
        by_contra h
        apply (hp.monic.mul mr).not_dvd_of_natDegree_lt (sub_ne_zero.mpr h) _ (cop.mul_dvd hd hd')
        rw [hp.monic.natDegree_mul mr, hp.natDegree, hdr]
        refine lt_of_le_of_lt (natDegree_sub_le ..) (max_lt ?_ ?_)
        · apply lt_of_le_of_lt natDegree_comp_le
          rw [hdU]; omega
        · refine lt_of_le_of_lt (natDegree_add_le ..) (max_lt (by omega) ?_)
          apply lt_of_le_of_lt natDegree_comp_le
          rw [hdT]; omega
      let m := (k-1)*2
      have hleft : (f.comp U).coeff m = f.coeff (k-1) := by
        rcases hf.eq_or_lt with h|h
        · unfold m
          rw [← h, ← hdU, coeff_comp_degree_mul_degree (by omega)]
          have hm : U.Monic := by
            unfold Monic leadingCoeff
            rw [hdU]
            simp [U,coeff_X]
          rw [hm.leadingCoeff,one_pow,mul_one,coeff_natDegree]
        rw [coeff_eq_zero_of_natDegree_lt (by
          apply lt_of_le_of_lt natDegree_comp_le
          rw [hdU]; unfold m; omega), coeff_eq_zero_of_natDegree_lt h]
      have hright : (q + q.comp T).coeff m = (Q z).coeff (k-1) := by
        have htay : q.comp T = taylor 1 q := by simp [T,taylor_apply]
        have hder : (hasseDeriv m q).natDegree ≤ 1 :=
          (natDegree_hasseDeriv_le q m).trans (by unfold m; omega)
        have hm : (m : A) = 0 := by
          unfold m
          rw [Nat.cast_mul, Nat.cast_ofNat, show (2:A) = 0 by rw [← one_add_one_eq_two]; exact CharTwo.add_self_eq_zero _, mul_zero]
        rw [coeff_add, htay, taylor_coeff, eq_X_add_C_of_natDegree_le_one hder,
            eval_add,eval_mul,eval_C,eval_X,mul_one,eval_C,hasseDeriv_coeff,hasseDeriv_coeff,
            zero_add,Nat.choose_self,Nat.cast_one,one_mul,add_comm 1 m,Nat.choose_succ_self_right,
            Nat.cast_add,hm,Nat.cast_one,zero_add,one_mul,add_comm _ (q.coeff m),← add_assoc,
            CharTwo.add_self_eq_zero,zero_add,show m+1=k+(k-1) by unfold m; omega]
        rw [coeff_mul_add_eq_of_natDegree_le hdr.le (by have := bound z; omega),
            show r.coeff k = 1 by rw [← hdr,coeff_natDegree,mr.leadingCoeff],one_mul]
      rw [eq, hright] at hleft
      change B.Sq ((Q y).coeff (k-1)) = (Q z).coeff (k-1)
      simpa [f,coeff_map] using hleft.symm
    have fa : Finite A := Module.finite_of_finite (ZMod 2)
    have fs : Module.Finite A (AdjoinRoot p) := (powerBasis' hp.monic).finite
    have ft : Finite (AdjoinRoot p) := Module.finite_of_finite A
    have bs : Function.Surjective B.Sq := by
      let P (x : A) := ∃ y, B.Sq y = x
      have zero : P 0 := ⟨0,map_zero _⟩
      have add (x y : A) : P x → P y → P (x+y) := by
        rintro ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b,map_add _ _ _⟩
      have hom (d : ℕ) : ∀ i, n < i + d → ∀ x ∈ 𝒜 i, P x := by
        induction d with
        | zero =>
          intro i hi x hx
          rw [B.above i (by omega), Submodule.mem_bot] at hx
          exact hx.symm ▸ zero
        | succ d ih =>
          intro i hi x hx
          have h : P (B.Sq x - x) := by
            refine Submodule.iSup_induction _ (motive := P) (B.Sq_leading i x hx) ?_ zero add
            intro j y hy
            refine Submodule.iSup_induction _ (motive := P) hy ?_ zero add
            intro hij z hz
            exact ih j (by omega) z hz
          obtain ⟨a,ha⟩ := h
          exact ⟨x-a,by rw [map_sub,ha,sub_sub_cancel]⟩
      intro x
      exact DirectSum.Decomposition.inductionOn 𝒜 (motive := P) zero
        (fun {i} y => hom (n+1) i (by omega) y y.property) add x
    have bi := Finite.injective_iff_surjective.mpr bs
    have si : Function.Injective S := by
      intro x y heq
      apply sub_eq_zero.mp
      apply dual
      intro z
      have h := hr ((x-y)*z) 0 (by rw [map_mul,map_sub,heq,sub_self,zero_mul,mul_zero])
      rw [map_zero] at h
      rw [bi (h.trans (map_zero B.Sq).symm), map_zero]
    obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp si (fiberClass p)
    let L : A →ₗ[ZMod 2] Module.Dual (ZMod 2) A :=
      { toFun := fun a => B.μ.comp (LinearMap.mul (ZMod 2) A a)
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    have le (a b : A) : L a b = B.μ (a*b) := rfl
    have linj : Function.Injective L := by
      intro a b e
      apply sub_eq_zero.mp
      apply B.duality
      intro c
      rw [sub_mul,map_sub,← le,← le,e,sub_self]
    have ls := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L) (by simp)).mp linj
    obtain ⟨v,hv⟩ := ls (B.μ.comp (B.Sq.toAddMonoidHom.toZModLinearMap 2))
    have base : IsWuClass B.Sq B.μ v := by
      intro a
      rw [← le, hv]
      rfl
    let w := AdjoinRoot.of p v * u
    have total : IsWuClass S (fun y => B.μ (I y)) w := by
      intro x
      have h := hr (u*x) (S x) (by rw [map_mul,hu])
      change B.μ (I (S x)) = B.μ (I (AdjoinRoot.of p v * u * x))
      rw [← h,base,mul_assoc,← AdjoinRoot.algebraMap_eq,← Algebra.smul_def,map_smul,smul_eq_mul]
    refine ⟨S, I, fun _ => lift_of he, lift_root he, powers, hr, hunit, dual,
      v, w, ?_, ?_, ⟨u,hu,fun a ha => si (ha.trans hu.symm)⟩, ?_, ?_⟩
    · intro a
      refine ⟨fun ha => linj ?_, by rintro rfl; exact base⟩
      ext x
      exact (ha x).symm.trans (base x)
    · intro a
      refine ⟨fun ha => sub_eq_zero.mp (dual (a-w) ?_), by rintro rfl; exact total⟩
      intro z
      rw [sub_mul,map_sub,map_sub,sub_eq_zero]
      exact (ha z).symm.trans (total z)
    · intro a ha
      rw [si (ha.trans hu.symm)]
    · unfold w
      rw [map_mul,hu]
      exact congrArg (· * fiberClass p) (lift_of he)
  · intro A _ _ _ 𝒜 _ Sq k x hx
    have : CharP A 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) A) 2 (by decide)
    suffices h : ∀ s : Finset (Fin k), IsSWPolynomial 𝒜 Sq s.card (∏ i ∈ s, (X + C (x i))) by
      simpa using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.prod_empty]
      refine ⟨monic_one, natDegree_one, ?_, by simp⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using SetLike.one_mem_graded 𝒜
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      have hm := monic_X_add_C (x a)
      refine ⟨hm.mul ih.monic, ?_, ?_, ?_⟩
      · rw [hm.natDegree_mul ih.monic, ih.natDegree, natDegree_X_add_C, add_comm]
      · intro i hi
        rw [add_mul, coeff_add, coeff_C_mul]
        apply Submodule.add_mem
        · by_cases h : i ≤ s.card
          · rw [show s.card + 1 - i = s.card - i + 1 by omega, coeff_X_mul]
            exact ih.degree_coeff i h
          · rw [show s.card + 1 - i = 0 by omega, coeff_X_mul_zero]
            exact Submodule.zero_mem _
        · cases i with
          | zero =>
            rw [Nat.sub_zero, coeff_eq_zero_of_natDegree_lt (by rw [ih.natDegree]; omega), mul_zero]
            exact Submodule.zero_mem _
          | succ i =>
            rw [Nat.add_sub_add_right, show i + 1 = 1 + i by omega]
            exact SetLike.mul_mem_graded (hx a).1 (ih.degree_coeff i (by omega))
      · have h : ((X + C (x a)).map Sq).comp (X + X ^ 2) =
            (X + C (x a)) * (X + C (x a)).comp (X + 1) := by
          simp only [Polynomial.map_add, map_X, map_C, add_comp, X_comp, C_comp,
            (hx a).2, map_add, map_pow, pow_comp]
          linear_combination -(X : A[X]) * CharTwo.add_self_eq_zero (C (x a))
        rw [Polynomial.map_mul, mul_comp, h, ih.wu, mul_comp]
        ring
  
