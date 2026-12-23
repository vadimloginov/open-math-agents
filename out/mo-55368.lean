import OMAStatements.S_mo_55368
import Mathlib
-- ID: mo-55368
-- UTC: 2026-12-23T03:59:16Z
-- Source: 190b27e6e2329de54021762320049ca659578529
-- Model: GPT-6
open Finset OMA.S_mo_55368 Matrix

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_55368.main := by
  have lemma3 (n k : ℕ) (x : Fin n → ℝ) (hk : 0 < k) (hle : 2*k ≤ n)
      (hx : StrictAnti x) :
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        (∏ t ∈ S, ∏ p ∈ Sᶜ, (x t - x p))⁻¹ = 0 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let D (T : Finset (Fin n)) := ∏ t ∈ T, ∏ p ∈ Tᶜ, (x t - x p)
    have inner (T : Finset (Fin n)) (ht : T.card = r) :
        ∑ j ∈ Tᶜ, (D (insert j T))⁻¹ = 0 := by
      let P : Polynomial ℝ := ∏ t ∈ T, (Polynomial.X - Polynomial.C (x t))
      have hc : Tᶜ.card = n - r := by simp [card_compl, ht]
      have hn : P.natDegree = r := by
        unfold P
        rw [← Lagrange.nodal_eq, Lagrange.natDegree_nodal, ht]
      have hd : P.degree < ↑Tᶜ.card := by
        apply lt_of_le_of_lt Polynomial.degree_le_natDegree
        rw [hn, hc]; norm_cast; omega
      have hl := Lagrange.coeff_eq_sum (s := Tᶜ) hx.injective.injOn hd
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hn,hc]; omega)] at hl
      have hz := congrArg (fun y : ℝ => (-1 : ℝ)^r * y / D T) hl
      simp only [mul_zero, zero_div, mul_sum, sum_div] at hz
      rw [hz]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_compl.mp hj
      have hs : (insert j T)ᶜ = Tᶜ.erase j := by ext; simp
      have hp : (-1 : ℝ)^r * P.eval (x j) = ∏ t ∈ T, (x t - x j) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [← ht, ← prod_neg]; simp
      have hd' : D T = (∏ t ∈ T, (x t - x j)) *
          ∏ t ∈ T, ∏ p ∈ Tᶜ.erase j, (x t - x p) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun t _ => (mul_prod_erase _ _ hj).symm
      have hne : (∏ t ∈ T, (x t - x j)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun t ht' => sub_ne_zero.mpr (hx.injective.ne (by grind))
      rw [← mul_div_assoc, hp, hd']
      unfold D
      rw [prod_insert hj', hs, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      field_simp
    apply (mul_eq_zero.mp (show ((r+1 : ℕ) : ℝ) *
      (∑ S ∈ powersetCard (r+1) univ, (D S)⁻¹) = 0 from ?_)).resolve_left (by positivity)
    calc
      _ = ∑ S ∈ powersetCard (r+1) univ, ∑ j : Fin n, if j ∈ S then (D S)⁻¹ else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hS
        rw [← sum_filter]
        simp [(mem_powersetCard.mp hS).2]
      _ = ∑ T ∈ powersetCard r univ, ∑ j : Fin n, if j ∉ T then (D (insert j T))⁻¹ else 0 := by
        rw [sum_comm, sum_comm (s := powersetCard r univ)]
        apply sum_congr rfl
        intro j _
        rw [← sum_filter, ← sum_filter]
        refine sum_bij' (fun S _ => S.erase j) (fun T _ => insert j T) ?_ ?_ ?_ ?_ ?_
        · intro S h
          simp only [mem_filter, mem_powersetCard] at h
          simp [mem_powersetCard, card_erase_of_mem h.2, h.1.2]
        · intro T h
          simp only [mem_filter, mem_powersetCard] at h
          simp [mem_powersetCard, card_insert_of_notMem h.2, h.1.2]
        · exact fun S h => insert_erase (mem_filter.mp h).2
        · exact fun T h => erase_insert (mem_filter.mp h).2
        · intro S h
          rw [insert_erase (mem_filter.mp h).2]
      _ = 0 := by
        apply sum_eq_zero
        intro T hT
        rw [← sum_filter, show univ.filter (· ∉ T) = Tᶜ by ext; simp]
        exact inner T (mem_powersetCard.mp hT).2
  have lemma4 (n k : ℕ) (x : Fin n → ℝ) (hk : 0 < k) (hkn : k < n)
      (hx : StrictAnti x) :
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        (∏ t ∈ S, ∏ p ∈ Sᶜ, (x t - x p))⁻¹ = 0 := by
    by_cases h : 2*k ≤ n
    · exact lemma3 n k x hk h hx
    have hz := lemma3 n (n-k) x (by omega) (by omega) hx
    rw [← mul_zero ((-1 : ℝ)^(k*(n-k)))⁻¹, ← hz, mul_sum]
    refine sum_bij' (fun S _ => Sᶜ) (fun T _ => Tᶜ) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      simp [mem_powersetCard, card_compl, (mem_powersetCard.mp hs).2]
    · intro T ht
      simp [mem_powersetCard, card_compl, (mem_powersetCard.mp ht).2, Nat.sub_sub_self hkn.le]
    · exact fun _ _ => compl_compl _
    · exact fun _ _ => compl_compl _
    intro S hs
    have hc := (mem_powersetCard.mp hs).2
    rw [compl_compl, ← mul_inv]
    congr 1
    rw [prod_comm (s := Sᶜ), Nat.mul_comm k, pow_mul, ← hc, ← prod_const, ← prod_mul_distrib]
    apply prod_congr rfl
    intro t _
    rw [show n - S.card = Sᶜ.card by simp [card_compl], ← prod_neg]
    simp
  have lemma5 {n : ℕ} (S : Finset (Fin n)) :
      depth S.card S = ∑ t ∈ S, (Sᶜ.filter (· < t)).card := by
    have H (T : Finset (Fin n)) :
        ∑ t ∈ T, (T.filter (· < t)).card = ∑ i ∈ range T.card, i := by
      induction T using Finset.induction_on_max with
      | empty => simp
      | @insert a s ha ih =>
        have hn : a ∉ s := fun h => (ha a h).false
        rw [sum_insert hn, card_insert_of_notMem hn, sum_range_succ, add_comm, ← ih]
        congr 1
        · apply sum_congr rfl
          intro t ht
          rw [filter_insert, if_neg (not_lt.mpr (ha t ht).le)]
        · rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem ha]
    have e : (∑ t ∈ S, t.val) = (∑ t ∈ S, (Sᶜ.filter (· < t)).card) +
        ∑ i ∈ range S.card, i := by
      rw [← H, ← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      rw [← Fin.card_Iio t, ← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_Iio, mem_union, mem_filter, mem_compl]
        tauto
      · simp [disjoint_left]; grind
    unfold depth
    rw [e, Nat.add_sub_cancel]
  have lemma6 (n k : ℕ) (x : Fin n → ℝ) (hk : 0 < k) (hkn : k < n)
      (hx : StrictAnti x)
      (hnorm : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
        coeff k x S ^ 2 =
          ∏ q ∈ S, ∏ p ∈ univ.filter (fun p => p < q ∧ p ∉ S), ((x p - x q) ^ 2)⁻¹) :
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        (-1 : ℝ) ^ depth k S * coeff k x S ^ 2 *
          ∏ p, ∏ q, (if p < q then
            (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
            else 1) = 0 := by
    rw [← lemma4 n k x hk hkn hx]
    apply sum_congr rfl
    intro S hs
    have hcard := (mem_powersetCard.mp hs).2
    let f (p q : Fin n) : ℝ := if p < q ∧ p ∉ S ∧ q ∈ S then x p - x q else 1
    let g (p q : Fin n) : ℝ := if p < q ∧ p ∈ S ∧ q ∉ S then (x p - x q)⁻¹ else 1
    have hr : (∏ p, ∏ q, (if p < q then
            (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
            else 1)) = (∏ q ∈ S, ∏ p ∈ Sᶜ, (if p < q then x p - x q else 1)) *
            ∏ p ∈ S, ∏ q ∈ Sᶜ, (if p < q then (x p - x q)⁻¹ else 1) := by
      trans (∏ p, ∏ q, f p q) * ∏ p, ∏ q, g p q
      · rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro p _
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro q _
        by_cases h : p < q <;> by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
          simp [f,g,h,hp,hq]
      · rw [prod_comm (f := f)]
        have e : S = univ.filter (· ∈ S) := by ext; simp
        have ec : Sᶜ = univ.filter (· ∉ S) := by ext; simp
        have eprod (F : Fin n → ℝ) : ∏ t ∈ S, F t = ∏ t, if t ∈ S then F t else 1 := by rw [← prod_filter, ← e]
        conv_rhs => rw [eprod, eprod (fun p => ∏ q ∈ Sᶜ, (if p < q then (x p - x q)⁻¹ else 1))]
        congr 1 <;> apply prod_congr rfl <;> intro t _ <;> split
        all_goals first | (rw [ec, prod_filter]; apply prod_congr rfl; intro u _; unfold f; split_ifs <;> grind)
                        | (rw [ec, prod_filter]; apply prod_congr rfl; intro u _; unfold g; split_ifs <;> grind)
                        | (apply prod_eq_one; intro u _; unfold f; split <;> grind)
                        | (apply prod_eq_one; intro u _; unfold g; split <;> grind)
    rw [hr, hnorm S hs, ← hcard, lemma5, ← prod_pow_eq_pow_sum, ← prod_inv_distrib]
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro t ht
    rw [show univ.filter (fun p => p < t ∧ p ∉ S) = Sᶜ.filter (· < t) by ext; simp [and_comm],
      ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib,
      ← prod_mul_distrib, ← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    rcases lt_or_gt_of_ne (show p ≠ t from fun e => mem_compl.mp hp (e.symm ▸ ht)) with h|h
    · have hn := (sub_pos.mpr (hx h)).ne'
      simp [h, not_lt.mpr h.le]
      rw [← neg_sub (x p) (x t)]
      field_simp
    · simp [h, not_lt.mpr h.le]
  have lemma7 (n k : ℕ) (x : Fin n → ℝ) (hk : k < n)
      (hx : StrictAnti x) (S : Finset (Fin n)) (hc : S.card = k) :
      coeff k x S ^ 2 =
          ∏ q ∈ S, ∏ p ∈ univ.filter (fun p => p < q ∧ p ∉ S), ((x p - x q) ^ 2)⁻¹ := by
    let s := S.orderEmbOfFin hc
    let W (a : Fin n) (j : Fin k) := ∏ p ∈ Iio a, (x (s j) - x p)
    let F (a : Fin n) (j : Fin k) := W a j / W (s j) j
    let A (t : Fin k → Fin n) := Matrix.of (fun i j => F (t i) j)
    let U (t : Fin k → Fin n) := univ.image t
    have us : U s = S := image_orderEmbOfFin_univ S hc
    have wn (j : Fin k) : W (s j) j ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (hx.injective.ne (ne_of_gt (mem_Iio.mp hp)))
    have fz (a : Fin n) (j : Fin k) (h : s j < a) : F a j = 0 := by
      unfold F W
      rw [prod_eq_zero (mem_Iio.mpr h) (sub_self _), zero_div]
    have support (t : Fin k → Fin n) (ht : StrictMono t) (hn : (A t).det ≠ 0)
        (hne : U t ≠ S) : (∑ i, (t i).val) < ∑ i, (s i).val ∧ wt x S < wt x (U t) := by
      rw [det_apply'] at hn
      obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hn
      have le (i : Fin k) : t (σ i) ≤ s i := by
        by_contra! h
        exact hσ (by rw [prod_eq_zero (f := fun j => A t (σ j) j) (mem_univ i) (show A t (σ i) i = 0 from fz _ _ h), mul_zero])
      have ex : ∃ i ∈ (univ : Finset (Fin k)), t (σ i) < s i := by
        by_contra! h
        apply hne
        rw [← us]
        ext a
        simp only [U, mem_image, mem_univ, true_and]
        have eq (i) := (le i).antisymm (h i (mem_univ i))
        exact ⟨fun ⟨i,hi⟩ => ⟨σ.symm i, by rw [← eq, σ.apply_symm_apply, hi]⟩,
          fun ⟨i,hi⟩ => ⟨σ i, (eq i).trans hi⟩⟩
      constructor
      · rw [← Equiv.sum_comp σ (fun i => (t i).val)]
        exact sum_lt_sum (fun i _ => le i) ex
      · unfold wt
        rw [← us]
        unfold U
        rw [sum_image s.injective.injOn, sum_image ht.injective.injOn,
          ← Equiv.sum_comp σ (fun i => x (t i))]
        obtain ⟨i, hi, h⟩ := ex
        exact sum_lt_sum (fun i _ => hx.antitone (le i)) ⟨i, hi, hx h⟩
    let B (t : Fin k → Fin n) (i : Fin k) :=
      (A t).updateRow i (fun j => (x (s j) - x (t i)) * F (t i) j)
    have diff (t : Fin k → Fin n) (ht : StrictMono t) :
        ∑ i, (B t i).det = (wt x S - wt x (U t)) * (A t).det := by
      simp only [B, det_apply']
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro σ _
      have e : wt x S - wt x (U t) = ∑ i, (x (s (σ.symm i)) - x (t i)) := by
        unfold wt
        rw [← us]
        unfold U
        rw [sum_image s.injective.injOn, sum_image ht.injective.injOn, sum_sub_distrib,
          Equiv.sum_comp σ.symm (fun i => x (s i))]
      rw [e, sum_mul]
      apply sum_congr rfl
      intro i _
      have eq (j : Fin k) :
          (A t).updateRow i (fun l => (x (s l) - x (t i)) * F (t i) l) (σ j) j =
          (if j = σ.symm i then x (s j) - x (t i) else 1) * A t (σ j) j := by
        by_cases h : j = σ.symm i
        · subst j; simp [A]
        · have hh : σ j ≠ i := fun e => h (σ.eq_symm_apply.mpr e)
          simp [h, updateRow_ne hh]
      simp_rw [eq]
      rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ _)]
      ring
    have path (m : ℕ) (t : Fin k → Fin n) (ht : StrictMono t)
        (hm : (∑ i, (t i).val) + m = ∑ i, (s i).val) :
        ∑ f : Fin m → Fin n, pathTerm x S (U t) (List.ofFn f) = (A t).det := by
      induction m generalizing t with
      | zero =>
        simp only [List.ofFn_zero, pathTerm, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fin, pow_zero, one_smul]
        split
        · rename_i h
          have eq : t = s := orderEmbOfFin_unique hc
            (fun i => h ▸ (show t i ∈ U t from mem_image_of_mem t (mem_univ i))) ht
          rw [eq, det_of_isUpperTriangular]
          · symm; exact prod_eq_one fun i _ => div_self (wn i)
          · exact fun i j h => fz _ _ (s.strictMono h)
        · rename_i h
          exact (by by_contra hn; have := (support t ht (Ne.symm hn) h).1; omega)
      | succ m ih =>
        have hne : U t ≠ S := by
          intro h
          have eq : t = s := orderEmbOfFin_unique hc
            (fun i => h ▸ (show t i ∈ U t from mem_image_of_mem t (mem_univ i))) ht
          rw [eq] at hm
          omega
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)),
          Fintype.sum_prod_type]
        let G (a : Fin n) := ∑ l : Fin m → Fin n, pathTerm x S (U t) (a :: List.ofFn l)
        simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
        change ∑ a, G a = _
        rw [← sum_subset (subset_univ (U t)) (show ∀ a ∈ univ, a ∉ U t → G a = 0 by
          intro a _ h
          have e : lower a (U t) = none := by unfold lower; split <;> simp [h]
          simp [G, pathTerm, e])]
        unfold U
        rw [sum_image ht.injective.injOn]
        have step (i : Fin k) : G (t i) = (wt x S - wt x (U t))⁻¹ * (B t i).det := by
          have hi : t i ∈ U t := mem_image_of_mem t (mem_univ _)
          by_cases h : (t i).val + 1 < n
          · let b : Fin n := ⟨(t i).val + 1,h⟩
            let u := Function.update t i b
            have eq : B t i = A u := by
              ext a j
              by_cases ha : a = i
              · subst a
                have he : Iio b = insert (t i) (Iio (t i)) := by
                  ext p; simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff, b]; omega
                simp only [B,A,u,F,W,he,updateRow_self,of_apply,Function.update_self, prod_insert (show t i ∉ Iio (t i) by simp), mul_div_assoc]
              · simp [B,A,u,ha]
            rw [eq]
            by_cases hb : b ∈ U t
            · have e : lower (t i) (U t) = none := by rw [lower, dif_pos h]; simp [show (⟨_,h⟩ : Fin n) ∈ U t from hb]
              obtain ⟨j,_,hj⟩ := mem_image.mp hb
              have hij : i ≠ j := by intro he; subst j; simp [b, Fin.ext_iff] at hj
              have hz : (A u).det = 0 := det_zero_of_row_eq hij (by ext; simp [A,u,hij.symm,hj])
              simp [G, pathTerm,e,hz]
            have hu : StrictMono u := by
              intro a c hac
              have lt := ht hac
              have hn : t c ≠ b := fun he => hb (he ▸ (show t c ∈ U t from mem_image_of_mem t (mem_univ c)))
              simp only [u, Function.update_apply]
              have bv : b.val = (t i).val + 1 := rfl
              split_ifs <;> subst_vars <;> omega
            have ue : U u = insert b ((U t).erase (t i)) := by
              ext a
              simp only [U, mem_image, mem_univ, true_and, mem_insert, mem_erase]
              constructor
              · rintro ⟨j,rfl⟩
                by_cases hj : j = i
                · simp [hj,u]
                · exact Or.inr (by simp only [u,Function.update_of_ne hj]; exact ⟨ht.injective.ne hj,j,rfl⟩)
              · rintro (rfl|⟨hne',j,rfl⟩)
                · exact ⟨i, by simp [u]⟩
                · exact ⟨j, Function.update_of_ne (show j ≠ i by grind) _ _⟩
            have el : lower (t i) (U t) = some (U u) := by
              rw [lower, dif_pos h, if_pos ⟨hi,hb⟩, ue]
            have hm' : (∑ j, (u j).val) + m = ∑ j, (s j).val := by
              rw [← hm, ← add_sum_erase _ (fun j => (u j).val) (mem_univ i),
                ← add_sum_erase _ (fun j => (t j).val) (mem_univ i)]
              have he : ∑ j ∈ univ.erase i, (u j).val = ∑ j ∈ univ.erase i, (t j).val := by
                apply sum_congr rfl; intro j hj; simp [u,(mem_erase.mp hj).1]
              rw [he]; simp [u,b]; omega
            simp only [G, pathTerm, el]
            rw [← mul_sum, ih u hu hm']
          · have hz : (B t i).det = 0 := by
              apply det_eq_zero_of_row_eq_zero i
              intro j
              simp only [B, updateRow_self]
              by_cases he : s j = t i
              · simp [he]
              · rw [fz _ _ (by omega), mul_zero]
            have e : lower (t i) (U t) = none := by rw [lower,dif_neg h]
            simp [G,pathTerm,e,hz]
        simp_rw [step]
        rw [← mul_sum, diff t ht]
        by_cases hz : (A t).det = 0
        · simp [hz]
        exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (support t ht hz hne).2.ne) _
    let z : Fin k → Fin n := fun i => i.castLE hk.le
    have zm : StrictMono z := fun _ _ h => h
    have zt : U z = top n k := by
      ext a
      simp only [U, top, mem_image, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ i.isLt, fun h => ⟨⟨a.val,h⟩,rfl⟩⟩
    have zmass : (∑ i, (z i).val) = ∑ i ∈ range k, i := Fin.sum_univ_eq_sum_range id k
    have smass : (∑ i ∈ S, i.val) = ∑ i, (s i).val := by
      conv_lhs => rw [← us]
      exact sum_image s.injective.injOn
    have le : (∑ i, (z i).val) ≤ ∑ i, (s i).val := by
      apply sum_le_sum
      intro i _
      change i.val ≤ (s i).val
      rw [← Fin.card_Iio i, ← Fin.card_Iio (s i), ← card_image_of_injective (Iio i) s.injective]
      apply card_le_card
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact mem_Iio.mpr (s.strictMono (mem_Iio.mp hj))
    have ce : coeff k x S = (A z).det := by
      unfold coeff
      rw [← zt]
      apply path _ _ zm
      unfold depth
      rw [smass, ← zmass, Nat.add_sub_of_le le]
    let P (i : Fin k) : Polynomial ℝ := ∏ p ∈ Iio (z i), (Polynomial.X - Polynomial.C (x p))
    let V := Matrix.of (fun i j => W (z i) j)
    have dv : V.det = ∏ i : Fin k, ∏ j ∈ Ioi i, (x (s j) - x (s i)) := by
      rw [← det_vandermonde (fun i => x (s i)),
        det_eval_matrixOfPolynomials_eq_det_vandermonde _ P, ← det_transpose V]
      · congr 1
        ext i j
        simp [V,W,P,Polynomial.eval_prod]
      · intro i
        unfold P
        rw [← Lagrange.nodal_eq, Lagrange.natDegree_nodal, Fin.card_Iio]
        rfl
      · intro i
        unfold P
        rw [← Lagrange.nodal_eq]
        exact Lagrange.nodal_monic
    have az : (A z).det = (∏ j, (W (s j) j)⁻¹) * V.det := by
      rw [← det_mul_row]
      congr 1
      ext i j
      simp [A,F,V,div_eq_mul_inv,mul_comm]
    have dv' : V.det = ∏ j : Fin k, ∏ p ∈ (Iio (s j)).filter (· ∈ S), (x (s j) - x p) := by
      rw [dv]
      have e (i : Fin k) : Ioi i = univ.filter (i < ·) := by ext; simp
      conv_lhs => simp only [e, prod_filter]
      rw [prod_comm]
      apply prod_congr rfl
      intro j _
      rw [← prod_filter]
      refine prod_bij (fun i _ => s i) ?_ (fun _ _ _ _ he => s.injective he) ?_ (fun _ _ => rfl)
      · intro i hi
        exact mem_filter.mpr ⟨mem_Iio.mpr (s.strictMono (mem_filter.mp hi).2), orderEmbOfFin_mem S hc i⟩
      · intro a ha
        obtain ⟨hl,hm⟩ := mem_filter.mp ha
        rw [← us] at hm
        obtain ⟨i,_,rfl⟩ := mem_image.mp hm
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,s.lt_iff_lt.mp (mem_Iio.mp hl)⟩,rfl⟩
    rw [ce,az,dv',← prod_mul_distrib, ← prod_pow]
    conv_rhs => rw [← us,prod_image s.injective.injOn,us]
    apply prod_congr rfl
    intro j _
    let T := Iio (s j)
    have he : univ.filter (fun p => p < s j ∧ p ∉ S) = T.filter (· ∉ S) := by ext; simp [T]
    rw [he]
    have hne : (∏ p ∈ T.filter (· ∈ S), (x (s j) - x p)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp =>
        sub_ne_zero.mpr (hx.injective.ne (ne_of_gt (mem_Iio.mp (mem_filter.mp hp).1)))
    unfold W
    rw [← prod_filter_mul_prod_filter_not T (· ∈ S), mul_inv, mul_right_comm, inv_mul_cancel₀ hne,
      one_mul, ← prod_inv_distrib, ← prod_pow]
    apply prod_congr rfl
    intro p _
    rw [inv_pow, sub_sq_comm]
  intro n k x h₀ hk hx
  have hn := fun S (hs : S ∈ powersetCard k (univ : Finset (Fin n))) =>
    lemma7 n k x hk hx S (mem_powersetCard.mp hs).2
  exact ⟨hn, lemma6 n k x h₀ hk hx hn⟩
