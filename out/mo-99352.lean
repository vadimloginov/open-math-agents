import OMAStatements.S_mo_99352
import Mathlib
-- ID: mo-99352
-- UTC: 2026-12-25T07:38:36Z
-- SHA: 881492e011e0188304667defc502e530b4bf1fea
-- Model: GPT-6

open OMA.S_mo_99352 MvPolynomial

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_99352.main := by
  classical
  have inc (K : Type) [Field K] (v : AdditiveValuation K) (n : ℕ)
      (V W : Set (Fin n → K)) :
      tropicalize v (V ∩ W) ⊆ tropicalize v V ∩ tropicalize v W := by
    rintro w ⟨x, ⟨hx, hy⟩, hw⟩
    exact ⟨⟨x,hx,hw⟩, x,hy,hw⟩
  have finiteVal {K : Type} [Field K] (v : AdditiveValuation K) (x : K) (hx : x ≠ 0) :
      ∃ z : ℤ, (z : WithTop ℤ) = v.val x :=
    WithTop.ne_top_iff_exists.mp (mt (v.val_eq_top_iff x).mp hx)
  have vone {K : Type} [Field K] (v : AdditiveValuation K) : v.val 1 = 0 := by
    obtain ⟨z,hz⟩ := finiteVal v 1 one_ne_zero
    have h := v.val_mul 1 1
    rw [one_mul, ← hz, ← WithTop.coe_add, WithTop.coe_inj] at h
    rw [← hz, show z = 0 by omega, WithTop.coe_zero]
  have vneg {K : Type} [Field K] (v : AdditiveValuation K) (x : K) :
      v.val (-x) = v.val x := by
    obtain ⟨z,hz⟩ := finiteVal v (-1) (neg_ne_zero.mpr one_ne_zero)
    have h := v.val_mul (-1) (-1)
    rw [neg_mul_neg, one_mul, vone, ← hz, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_inj] at h
    rw [← neg_one_mul, v.val_mul, ← hz, show z = 0 by omega, WithTop.coe_zero, zero_add]
  have hyp (K : Type) [Field K] (v : AdditiveValuation K) (n : ℕ)
      (f : MvPolynomial (Fin n) K) : tropicalize v (torusZeroSet f) ⊆ tropHyp v f := by
    rintro w ⟨x, ⟨hx, he⟩, hw⟩
    by_cases hf : f = 0
    · exact Or.inl hf
    right
    let t := fun d : Fin n →₀ ℕ => f.coeff d * ∏ i ∈ d.support, x i ^ d i
    have vt (d : Fin n →₀ ℕ) : v.val (t d) = tropTerm v f w d := by
      unfold t tropTerm
      rw [v.val_mul]
      congr 1
      rw [show (∏ i ∈ d.support, x i ^ d i) = ∏ i, x i ^ d i from
        Finsupp.prod_fintype d (fun i k => x i ^ k) (by simp)]
      suffices ∀ s : Finset (Fin n), v.val (∏ i ∈ s, x i ^ d i) =
          ↑(∑ i ∈ s, (d i : ℤ) * w i) from this _
      intro s
      induction s using Finset.induction_on with
      | empty => simp [vone]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, v.val_mul, ih, WithTop.coe_add]
        congr 1
        generalize d i = k
        induction k with
        | zero => simp [vone]
        | succ k ih => rw [pow_succ, v.val_mul, ih, hw, Nat.cast_succ, add_mul, one_mul,
            WithTop.coe_add]
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image f.support (tropTerm v f w)
      (Finset.nonempty_iff_ne_empty.mpr (by simpa using hf))
    refine ⟨a,ha,?_⟩
    by_contra hn
    have strict (s : Finset (Fin n →₀ ℕ)) (hs : s ⊆ f.support.erase a) :
        v.val (t a) < v.val (∑ b ∈ s, t b) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, v.val_zero, lt_top_iff_ne_top, ne_eq, v.val_eq_top_iff]
        exact mul_ne_zero (mem_support_iff.mp ha)
          (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb]
        apply lt_of_lt_of_le _ (v.val_add _ _)
        obtain ⟨hba,hb'⟩ := Finset.mem_erase.mp (hs (Finset.mem_insert_self b s))
        apply lt_min
        · rw [vt,vt]
          exact lt_of_le_of_ne (hm b hb') (fun e => hn ⟨b,hb',Ne.symm hba,e,hm⟩)
        · exact ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    have h := strict _ (Finset.Subset.refl _)
    have hz : t a + ∑ b ∈ f.support.erase a, t b = 0 := by
      rw [Finset.add_sum_erase _ _ ha]
      exact (eval_eq x f).symm.trans he
    rw [eq_neg_of_add_eq_zero_left hz, vneg] at h
    exact lt_irrefl _ h
  refine ⟨inc, hyp, ?_, ?_⟩
  · let v : AdditiveValuation ℚ := {
      val := fun x => if x = 0 then ⊤ else 0
      val_zero := by simp
      val_eq_top_iff := by intro x; simp
      val_mul := by intro x y; by_cases h : x = 0 <;> by_cases k : y = 0 <;> simp [h,k]
      val_add := by
        intro x y
        by_cases h : x = 0
        · simp [h]
        by_cases k : y = 0
        · simp [k]
        simp [h,k]; split <;> simp }
    refine ⟨v, X 0 - C 1, X 0 - C 2, ?_⟩
    intro he
    have hw : (0 : Fin 2 → ℤ) ∈ tropicalize v (torusZeroSet (X 0 - C 1)) ∩
        tropicalize v (torusZeroSet (X 0 - C 2)) := by
      constructor
      · exact ⟨fun _ => 1, by simp [torusZeroSet], by simp [v]⟩
      · exact ⟨fun _ => 2, by norm_num [torusZeroSet], by norm_num [v]⟩
    rw [← he] at hw
    obtain ⟨x, ⟨⟨_,h⟩,⟨_,k⟩⟩,_⟩ := hw
    simp only [map_sub, eval_X, eval_C] at h k
    linarith
  · intro K _ v a b c d e f ha hb hc hd he hf hab hcb hac
    dsimp only
    let tie := fun A B C : ℤ =>
      (A = B ∧ A ≤ C) ∨ (A = C ∧ A ≤ B) ∨ (B = C ∧ B ≤ A)
    have line (r s t : K) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
        (R S T : ℤ) (hR : ↑R = v.val r) (hS : ↑S = v.val s) (hT : ↑T = v.val t)
        (w : Fin 2 → ℤ) (hw : w ∈ tropHyp v (linearPoly2 r s t)) :
        tie (R + w 0) (S + w 1) T := by
      let i : Fin 2 →₀ ℕ := Finsupp.single 0 1
      let j : Fin 2 →₀ ℕ := Finsupp.single 1 1
      let P := linearPoly2 r s t
      have ij : i ≠ j := by
        intro h
        have := DFunLike.congr_fun h 0
        simp [i,j] at this
      have iz : i ≠ 0 := by simp [i]
      have jz : j ≠ 0 := by simp [j]
      have cf (k : Fin 2 →₀ ℕ) : P.coeff k =
          r * (if i = k then 1 else 0) + s * (if j = k then 1 else 0) -
          (if 0 = k then t else 0) := by
        simp only [P, linearPoly2, coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_C, i, j]
      have ci : P.coeff i = r := by rw [cf]; simp [Ne.symm ij, Ne.symm iz]
      have cj : P.coeff j = s := by rw [cf]; simp [ij, Ne.symm jz]
      have cz : P.coeff 0 = -t := by rw [cf]; simp [iz,jz]
      have mi : i ∈ P.support := mem_support_iff.mpr (by rw [ci]; exact hr)
      have mj : j ∈ P.support := mem_support_iff.mpr (by rw [cj]; exact hs)
      have mz : 0 ∈ P.support := mem_support_iff.mpr (by rw [cz]; exact neg_ne_zero.mpr ht)
      have casesP (k) (hk : k ∈ P.support) : k = i ∨ k = j ∨ k = 0 := by
        by_contra! h
        apply mem_support_iff.mp hk
        rw [cf]
        simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]
      have ti : tropTerm v P w i = ↑(R + w 0) := by
        unfold tropTerm
        rw [ci, ← hR, WithTop.coe_add]
        simp [Fin.sum_univ_two, i]
      have tj : tropTerm v P w j = ↑(S + w 1) := by
        unfold tropTerm
        rw [cj, ← hS, WithTop.coe_add]
        simp [Fin.sum_univ_two, j]
      have tz : tropTerm v P w 0 = ↑T := by
        unfold tropTerm
        rw [cz, vneg, ← hT]
        simp
      change P = 0 ∨ _ at hw
      rcases hw with h | ⟨k,hk,l,hl,hkl,eq,le⟩
      · simp [h] at mi
      change ∀ m ∈ P.support, tropTerm v P w k ≤ tropTerm v P w m at le
      have li := le i mi
      have lj := le j mj
      have lz := le 0 mz
      change tropTerm v P w k = tropTerm v P w l at eq
      have hl' := casesP l hl
      rcases casesP k hk with h₁ | h₁ | h₁ <;>
        rcases hl' with h₂ | h₂ | h₂ <;> subst k <;> subst l <;>
        first | exact (hkl rfl).elim | skip
      all_goals
        simp only [ti, tj, tz, WithTop.coe_inj, WithTop.coe_le_coe] at eq li lj lz
        unfold tie
        omega
    obtain ⟨A,hA⟩ := finiteVal v a ha
    obtain ⟨B,hB⟩ := finiteVal v b hb
    obtain ⟨C,hC⟩ := finiteVal v c hc
    obtain ⟨D,hD⟩ := finiteVal v d hd
    obtain ⟨E,hE⟩ := finiteVal v e he
    obtain ⟨F,hF⟩ := finiteVal v f hf
    let V := torusZeroSet (linearPoly2 a b c)
    let W := torusZeroSet (linearPoly2 d e f)
    let H := tropHyp v (linearPoly2 a b c) ∩ tropHyp v (linearPoly2 d e f)
    have sub : tropicalize v V ∩ tropicalize v W ⊆ H :=
      Set.inter_subset_inter (hyp K v 2 _) (hyp K v 2 _)
    have ex : ∃ w, w ∈ tropicalize v (V ∩ W) := by
      have den : a * e - d * b ≠ 0 := sub_ne_zero.mpr (mt (congrArg v.val) hab)
      have nx : c * e - f * b ≠ 0 := sub_ne_zero.mpr (mt (congrArg v.val) hcb)
      have ny : a * f - d * c ≠ 0 := sub_ne_zero.mpr (mt (congrArg v.val) hac)
      let x : Fin 2 → K := ![(c * e - f * b) / (a * e - d * b),
        (a * f - d * c) / (a * e - d * b)]
      have hx (i) : x i ≠ 0 := by
        fin_cases i
        · exact div_ne_zero nx den
        · exact div_ne_zero ny den
      choose w hw using fun i => finiteVal v (x i) (hx i)
      refine ⟨w,x,⟨⟨hx,?_⟩,⟨hx,?_⟩⟩,fun i => (hw i).symm⟩ <;>
        simp [linearPoly2, x] <;> rw [sub_eq_zero, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff den] <;> ring
    obtain ⟨w,hw⟩ := ex
    have wh := sub (inc K v 2 V W hw)
    simp only [v.val_mul, ← hA, ← hB, ← hC, ← hD, ← hE, ← hF,
      ← WithTop.coe_add, ne_eq, WithTop.coe_inj] at hab hcb hac
    have unique (z : Fin 2 → ℤ) (hz : z ∈ H) : z = w := by
      have u := line a b c ha hb hc A B C hA hB hC z hz.1
      have t := line d e f hd he hf D E F hD hE hF z hz.2
      have r := line a b c ha hb hc A B C hA hB hC w wh.1
      have s := line d e f hd he hf D E F hD hE hF w wh.2
      clear * - u t r s hab hcb hac tie
      unfold tie at u t r s
      have h : z 0 = w 0 ∧ z 1 = w 1 := by omega
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have back : H ⊆ tropicalize v (V ∩ W) := by
      intro z hz
      rwa [unique z hz]
    exact ⟨Set.Subset.antisymm (inc K v 2 V W) (sub.trans back),
      Set.Subset.antisymm ((inc K v 2 V W).trans sub) back, w, wh, unique⟩

