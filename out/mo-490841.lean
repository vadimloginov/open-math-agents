import OMAStatements.S_mo_490841
import Mathlib
-- ID: mo-490841
-- UTC: 2026-12-23T14:16:29Z
-- SHA: 6931ffe223c856554227a251321c453d7b052c0d
-- Model: GPT-6

open OMA.S_mo_490841 Module Filter
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490841.main) := by
  classical
  intro hyp
  suffices bad : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (b : HilbertBasis ℕ ℂ H), (HH0 H ≃ₗ[ℂ] ℂ) → False by
    let H := lp (fun _ : ℕ => ℂ) 2
    let b : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    exact bad H b (hyp H b).some
  intro H _ _ _ b e
  have bound (T : TraceClass H) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (x y : Fin m → H),
      Orthonormal ℂ x → Orthonormal ℂ y →
      ∑ i, ‖⟪y i, T.val (x i)⟫_ℂ‖ ≤ C := by
    obtain ⟨a,u,v,ha,hu,hv,hr⟩ : IsTraceClass T.val := T.property
    refine ⟨∑' j, ‖a j‖, tsum_nonneg fun _ => norm_nonneg _, ?_⟩
    intro m x y hx hy
    let f (i : Fin m) (j : ℕ) := (a j * ⟪u j,x i⟫_ℂ) • v j
    have hs (i : Fin m) : Summable (f i) := by
      apply Summable.of_norm
      refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
      simp only [f, norm_smul, norm_mul]
      have h := norm_inner_le_norm (𝕜 := ℂ) (u j) (x i)
      rw [hx.1 i, mul_one] at h
      simpa using mul_le_mul_of_nonneg_left (hv j) (norm_nonneg (a j)) |>.trans' (by
        exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (h.trans (hu j)) (norm_nonneg (a j))) (norm_nonneg _))
    let g (i : Fin m) (j : ℕ) := ‖⟪y i, f i j⟫_ℂ‖
    have hg (i : Fin m) : Summable (g i) :=
      ((innerSL ℂ (y i)).summable (hs i)).norm
    calc
      _ ≤ ∑ i, ∑' j, g i j := by
        apply Finset.sum_le_sum
        intro i _
        rw [hr]
        change ‖(innerSL ℂ (y i)) (∑' j, f i j)‖ ≤ _
        rw [ContinuousLinearMap.map_tsum _ (hs i)]
        exact norm_tsum_le_tsum_norm (hg i)
      _ = ∑' j, ∑ i, g i j := (Summable.tsum_finsetSum (fun i _ => hg i)).symm
      _ ≤ _ := by
        refine Summable.tsum_le_tsum (fun j => ?_) (summable_sum fun i _ => hg i) ha
        have h1 := hx.sum_inner_products_le (s := Finset.univ) (u j)
        have h2 := hy.sum_inner_products_le (s := Finset.univ) (v j)
        have hh : ∑ i, (‖⟪x i,u j⟫_ℂ‖ * ‖⟪y i,v j⟫_ℂ‖) ≤ 1 := by
          have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i => ‖⟪x i,u j⟫_ℂ‖) (fun i => ‖⟪y i,v j⟫_ℂ‖)
          have hu' : ‖u j‖ ^ 2 ≤ 1 := by nlinarith [hu j, norm_nonneg (u j)]
          have hv' : ‖v j‖ ^ 2 ≤ 1 := by nlinarith [hv j, norm_nonneg (v j)]
          have h4 := h3.trans (mul_le_mul (h1.trans hu') (h2.trans hv') (by positivity) zero_le_one)
          nlinarith
        have h5 := mul_le_mul_of_nonneg_left hh (norm_nonneg (a j))
        rw [Finset.mul_sum, mul_one] at h5
        simpa only [g, f, inner_smul_right, norm_mul, mul_assoc, norm_inner_symm (u j)] using h5
  let D := H →ₗ[ℂ] ℂ
  have prepend (m : ℕ) (x : Fin m → H) (hx : Orthonormal ℂ x)
      (z : H) (hz : ‖z‖ = 1) (ho : ∀ i, ⟪x i,z⟫_ℂ = 0) :
      Orthonormal ℂ (Fin.cons z x : Fin (m+1) → H) := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [inner_self_eq_norm_sq_to_K, hz]
    · simp [Ne.symm (Fin.succ_ne_zero _), fun i => (inner_eq_zero_symm.mp (ho i))]
    · simp [ho]
    · simp [orthonormal_iff_ite.mp hx]
  have small (T : TraceClass H) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ s : Finset D, s.card ≤ 2*n ∧
        ∀ x : H, (∀ l ∈ s, l x = 0) → (n : ℝ) * ‖T.val x‖ ≤ C * ‖x‖ := by
    obtain ⟨C,hC,hb⟩ := bound T
    refine ⟨C,hC,?_⟩
    intro n hn
    by_contra! h
    have build : ∀ m : ℕ, m ≤ n → ∃ x y : Fin m → H, Orthonormal ℂ x ∧
        Orthonormal ℂ y ∧ ∀ i, C < (n : ℝ) * ‖⟪y i,T.val (x i)⟫_ℂ‖ := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨0,0,by simp,by simp,by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨x,y,hx,hy,hi⟩ := ih (by omega)
        let f : Fin m → D := fun i => (innerSL ℂ (x i)).toLinearMap
        let g : Fin m → D := fun i => (innerSL ℂ (y i)).toLinearMap.comp T.val.toLinearMap
        obtain ⟨z,hz,hbig⟩ := h (Finset.univ.image f ∪ Finset.univ.image g) (by
          refine (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
          simp only [Finset.card_univ, Fintype.card_fin]; omega)
        have zn : z ≠ 0 := by intro he; simp [he] at hbig
        have tn : T.val z ≠ 0 := by
          intro he
          rw [he,norm_zero,mul_zero] at hbig
          exact (not_lt_of_ge (mul_nonneg hC (norm_nonneg _))) hbig
        let w := (‖z‖ : ℂ)⁻¹ • z
        let t := (‖T.val z‖ : ℂ)⁻¹ • T.val z
        have hw : ‖w‖ = 1 := norm_smul_inv_norm zn
        have ht : ‖t‖ = 1 := norm_smul_inv_norm tn
        refine ⟨Fin.cons w x, Fin.cons t y, prepend m x hx w hw ?_, prepend m y hy t ht ?_, ?_⟩
        · intro i
          have he : ⟪x i,z⟫_ℂ = 0 := hz (f i) (by simp)
          simp [w, he]
        · intro i
          have he : ⟪y i,T.val z⟫_ℂ = 0 := hz (g i) (by simp)
          simp [t, he]
        · intro i
          cases i using Fin.cases with
          | succ j => simpa using hi j
          | zero =>
            simp only [Fin.cons_zero, w, t, map_smul, inner_smul_right, inner_smul_left,
              inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, RCLike.norm_conj,
              Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_pow,
              RCLike.norm_ofReal, abs_norm]
            have hp := norm_pos_iff.mpr zn
            have hq := norm_pos_iff.mpr tn
            field_simp
            exact hbig
    obtain ⟨x,y,hx,hy,hi⟩ := build n le_rfl
    have : NeZero n := ⟨hn.ne'⟩
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hi i)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hb n x y hx hy) (Nat.cast_nonneg n))) hh
  let P : Submodule ℂ (TraceClass H) := {
    carrier := {T | ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, 0 < n → ∃ s : Finset D, s.card ≤ k*n ∧
        ∀ x : H, (∀ l ∈ s, l x = 0) → (n : ℝ)^2 * ‖T.val x‖ ≤ C * ‖x‖}
    zero_mem' := by
      refine ⟨0,0,fun n _ => ⟨∅,by simp,fun x _ => ?_⟩⟩
      change (n : ℝ)^2 * ‖(0 : H)‖ ≤ _
      simp
    add_mem' := by
      rintro A B ⟨k,C,hA⟩ ⟨j,E,hB⟩
      refine ⟨k+j,C+E,fun n hn => ?_⟩
      obtain ⟨s,hs,ha⟩ := hA n hn
      obtain ⟨t,ht,hb⟩ := hB n hn
      refine ⟨s ∪ t,by rw [add_mul]; exact (Finset.card_union_le ..).trans (Nat.add_le_add hs ht),?_⟩
      intro x hx
      change (n : ℝ)^2 * ‖A.val x + B.val x‖ ≤ _
      rw [add_mul]
      apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _))
      rw [mul_add]
      exact add_le_add (ha x fun l hl => hx l (Finset.mem_union_left _ hl))
        (hb x fun l hl => hx l (Finset.mem_union_right _ hl))
    smul_mem' := by
      rintro c A ⟨k,C,hA⟩
      refine ⟨k,‖c‖*C,fun n hn => ?_⟩
      obtain ⟨s,hs,ha⟩ := hA n hn
      refine ⟨s,hs,fun x hx => ?_⟩
      change (n : ℝ)^2 * ‖c • A.val x‖ ≤ _
      rw [norm_smul, mul_left_comm, mul_assoc ‖c‖ C]
      exact mul_le_mul_of_nonneg_left (ha x hx) (norm_nonneg _)
  }
  have prod (A B : TraceClass H) : A * B ∈ P := by
    obtain ⟨C,hC,hA⟩ := small A
    obtain ⟨E,_,hB⟩ := small B
    refine ⟨4,C*E,fun n hn => ?_⟩
    obtain ⟨s,hs,ha⟩ := hA n hn
    obtain ⟨t,ht,hb⟩ := hB n hn
    let f : D → D := fun l => l.comp B.val.toLinearMap
    refine ⟨s.image f ∪ t,(Finset.card_union_le ..).trans ?_,fun x hx => ?_⟩
    · have he : (s.image f).card ≤ s.card := Finset.card_image_le
      omega
    · have ha' := ha (B.val x) fun l hl => hx (f l)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem f hl))
      have hb' := hb x fun l hl => hx l (Finset.mem_union_right _ hl)
      change (n : ℝ)^2 * ‖A.val (B.val x)‖ ≤ _
      calc
        _ = n * ((n : ℝ) * ‖A.val (B.val x)‖) := by ring
        _ ≤ n * (C * ‖B.val x‖) := mul_le_mul_of_nonneg_left ha' (by positivity)
        _ = C * (n * ‖B.val x‖) := by ring
        _ ≤ C * (E * ‖x‖) := mul_le_mul_of_nonneg_left hb' hC
        _ = _ := by ring
  have inc : commSubspace H ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,B,rfl⟩
    exact P.sub_mem (prod A B) (prod B A)
  let I := Σ n : ℕ, Fin (n^3)
  have : Infinite I := by
    let j : ℕ → I := fun n => ⟨n+1,⟨0,by positivity⟩⟩
    exact Infinite.of_injective j (fun i k h => Nat.succ.inj (congrArg Sigma.fst h))
  let r : ℕ ≃ I := Classical.choice inferInstance
  obtain ⟨p,hp⟩ := Countable.exists_injective_nat (Bool × I)
  let v (c : Bool) (i : I) := b (p (c,i))
  have vo (c : Bool) (i : I) : ‖v c i‖ = 1 := b.orthonormal.1 _
  let a (i : I) : ℂ := 1 / (i.1 : ℂ)^5
  have an (i : I) : ‖a i‖ = 1 / (i.1 : ℝ)^5 := by simp [a]
  have ha : Summable (fun j => ‖a (r j)‖) := by
    apply (r.summable_iff (f := fun i => ‖a i‖)).mpr
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    convert (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide) using 1
    ext n
    simp only [tsum_fintype, an, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  have diag (c : Bool) : ∃ T : TraceClass H, ∀ (d : Bool) (i : I),
      T.val (v d i) = if c = d then a i • v d i else 0 := by
    let F (j : ℕ) : H →L[ℂ] H :=
      a (r j) • ((InnerProductSpace.toDual ℂ H) (v c (r j))).smulRight (v c (r j))
    have hF : Summable F := by
      apply Summable.of_norm
      simpa only [F, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
        LinearIsometryEquiv.norm_map, vo, mul_one] using ha
    let T := ∑' j, F j
    have act (x : H) : T x = ∑' j, (a (r j) * ⟪v c (r j),x⟫_ℂ) • v c (r j) := by
      change (ContinuousLinearMap.apply ℂ H x) (∑' j, F j) = _
      rw [ContinuousLinearMap.map_tsum _ hF]
      congr 1
      funext j
      change a (r j) • (⟪v c (r j),x⟫_ℂ • v c (r j)) = _
      rw [smul_smul]
    have ht : IsTraceClass T := ⟨_,_,_,ha,fun j => (vo c (r j)).le,fun j => (vo c (r j)).le,act⟩
    refine ⟨⟨T,ht⟩,?_⟩
    intro d i
    change T (v d i) = _
    rw [act, tsum_eq_single (r.symm i)]
    · simp only [r.apply_symm_apply]
      by_cases h : c = d
      · subst d
        simp [vo]
      · have he : p (c,i) ≠ p (d,i) := fun he => h (congrArg Prod.fst (hp he))
        simp [v, orthonormal_iff_ite.mp b.orthonormal, he, h]
    · intro j hj
      have he : p (c,r j) ≠ p (d,i) := fun he =>
        hj (r.eq_symm_apply.mpr (congrArg Prod.snd (hp he)))
      simp [v, orthonormal_iff_ite.mp b.orthonormal, he]
  have outside (c : Bool) (T : TraceClass H)
      (ht : ∀ i, T.val (v c i) = a i • v c i) : T ∉ P := by
    rintro ⟨k,C,hC⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (max (C * ((k : ℝ)+1)^5) 0)
    have mp : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
    have mn : 0 < m := by exact_mod_cast mp
    let N := (k+1)*m
    obtain ⟨s,hs,h⟩ := hC (m^3) (by positivity)
    have dim : s.card < N^3 := by
      unfold N
      rw [mul_pow]
      apply lt_of_le_of_lt hs
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith [Nat.zero_le (k^3)]) (by positivity)
    let w : Fin (N^3) → H := fun i => v c ⟨N,i⟩
    have hw : Orthonormal ℂ w := by
      apply b.orthonormal.comp (fun i : Fin (N^3) => p (c,⟨N,i⟩))
      intro i j hij
      exact eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (hp hij))).2
    let L := Fintype.linearCombination ℂ w
    let M : H →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi fun i => i.val
    obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := M.comp L) (by
        simpa only [finrank_pi, Fintype.card_fin, Fintype.card_coe] using dim))
    have lx : L z ≠ 0 := by
      intro he
      exact hne (hw.linearIndependent.fintypeLinearCombination_injective (he.trans (map_zero L).symm))
    have eq : T.val (L z) = (1 / (N : ℂ)^5) • L z := by
      simp only [L, Fintype.linearCombination_apply, map_sum, map_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show T.val (w i) = (1 / (N : ℂ)^5) • w i from ht ⟨N,i⟩, smul_comm]
    have ez : M (L z) = 0 := hz
    have hl := h (L z) fun l hl => congrFun ez ⟨l,hl⟩
    rw [eq, norm_smul, ← mul_assoc] at hl
    have hh := le_of_mul_le_mul_right hl (norm_pos_iff.mpr lx)
    rw [show ‖1 / (N : ℂ)^5‖ = 1 / (N : ℝ)^5 by simp] at hh
    simp only [Nat.cast_pow, N, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] at hh
    have hh' : (m : ℝ) ≤ C * ((k : ℝ)+1)^5 := by
      field_simp at hh
      linarith
    exact (not_lt_of_ge hh') ((le_max_left _ _).trans_lt hm)
  obtain ⟨A,hA⟩ := diag false
  obtain ⟨B,hB⟩ := diag true
  let q := e.toLinearMap.comp (commSubspace H).mkQ
  have ker (T : TraceClass H) (h : q T = 0) : T ∈ P := by
    apply inc
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact e.injective (h.trans (map_zero e).symm)
  have hn : q B ≠ 0 := fun h => outside true B (fun i => by simpa using hB true i) (ker B h)
  let t := q A / q B
  apply outside false (A - t • B)
  · intro i
    change A.val (v false i) - t • B.val (v false i) = _
    simp [hA, hB]
  · apply ker
    rw [map_sub,map_smul,smul_eq_mul, show t = q A / q B from rfl,div_mul_cancel₀ _ hn,sub_self]

