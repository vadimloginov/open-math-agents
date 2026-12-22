import OMAStatements.S_mo_60518
import Mathlib
-- ID: mo-60518
-- UTC: 2026-12-22T22:30:45Z
-- SHA: 8b1814ffd30c1f08c97ca5fb6bcff3708afc7adc
-- Model: GPT-6

open OMA.S_mo_60518 Finset
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_60518.main := by
  classical
  intro d n hd hn u b hu gp
  let D := fun i x => planeDistance (u i) x (b i)
  have geo : ∀ T : Finset (Fin n), T.card = d + 1 →
      ∃ x r, isInball u b T x r ∧
        (∀ y, (∀ i ∈ T, D i y ≤ r) → y = x) ∧
        (∀ y s, isInball u b T y s → y = x ∧ s = r) := by
    intro T hT
    have he (i : T) : (T.erase i.val).card = d := by
      rw [card_erase_of_mem i.property, hT]; omega
    choose v hv using fun i : T => (gp.1 _ (he i)).exists
    have off (i j : T) (h : i ≠ j) : inner ℝ (u j) (v i) = b j :=
      hv i _ (mem_erase.mpr ⟨fun e => h (Subtype.ext e.symm), j.property⟩)
    let a := fun i : T => inner ℝ (u i) (v i) - b i
    have an (i : T) : a i ≠ 0 := by
      intro h
      apply gp.2.1 T hT
      refine ⟨v i, fun j hj => ?_⟩
      by_cases e : j = i.val
      · subst j; exact sub_eq_zero.mp h
      exact hv i j (mem_erase.mpr ⟨e,hj⟩)
    let c := fun (y : Point d) (i : T) => (inner ℝ (u i) y - b i) / a i
    let V := fun w : T → ℝ => ∑ i, w i • v i
    have coord (w : T → ℝ) (hw : ∑ i, w i = 1) (j : T) : c (V w) j = w j := by
      apply (div_eq_iff (an j)).2
      unfold V
      rw [inner_sum, show b j = ∑ i, w i * b j from by rw [← sum_mul, hw, one_mul],
        ← sum_sub_distrib, sum_eq_single j]
      · rw [real_inner_smul_right]; unfold a; ring
      · intro i _ hij; rw [real_inner_smul_right, off i j hij, sub_self]
      · simp
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < T.card by omega)
    let q : T := ⟨p,hp⟩
    have repr (y : Point d) : (∑ i, c y i) = 1 ∧ V (c y) = y := by
      let w := fun i => c y i + if i = q then 1 - ∑ j, c y j else 0
      have hw : ∑ i, w i = 1 := by simp [w, sum_add_distrib]
      have eq : V w = y := by
        have h (z : Point d) (hz : z = V w - y + v q) :
            ∀ j ∈ T.erase q.val, onPlane (u j) z (b j) := by
          rintro j hj
          obtain ⟨hne,hj'⟩ := mem_erase.mp hj
          let i : T := ⟨j,hj'⟩
          have e := coord w hw i
          have hi : i ≠ q := fun H => hne (congrArg Subtype.val H)
          rw [show w i = c y i by simp [w,hi]] at e
          have E := (div_left_inj' (an i)).mp e
          change inner ℝ (u i) z = b i
          rw [hz, inner_add_right, inner_sub_right, off q i hi.symm]
          linarith
        have e := (gp.1 _ (he q)).unique (h _ rfl) (hv q)
        exact sub_eq_zero.mp (add_right_cancel (e.trans (zero_add _).symm))
      have ec : c y = w := funext fun i => by simpa only [eq] using coord w hw i
      rw [ec]; exact ⟨hw,eq⟩
    let t := fun i => |a i|⁻¹
    have tp (i : T) : 0 < t i := inv_pos.mpr (abs_pos.mpr (an i))
    have : Nonempty T := ⟨q⟩
    have sp : 0 < ∑ i, t i := sum_pos (fun i _ => tp i) univ_nonempty
    let r := (∑ i, t i)⁻¹
    have rp : 0 < r := inv_pos.mpr sp
    let w := fun i => r * t i
    have sw : ∑ i, w i = 1 := by
      unfold w r; rw [← mul_sum, inv_mul_cancel₀ sp.ne']
    let x := V w
    have distc (y : Point d) (i : T) : |c y i| = D i y * t i := by
      simp [c, D, planeDistance, div_eq_mul_inv, t]
    have tang (i : T) : D i x = r := by
      apply mul_right_cancel₀ (tp i).ne'
      rw [← distc, show c x i = w i from coord w sw i, abs_of_pos (mul_pos rp (tp i))]
    have unique (y : Point d) (hy : ∀ i ∈ T, D i y ≤ r) : y = x := by
      have le (i : T) (_ : i ∈ univ) : c y i ≤ w i := by
        apply (le_abs_self _).trans
        rw [distc]; exact mul_le_mul_of_nonneg_right (hy i i.property) (tp i).le
      have E := (sum_eq_sum_iff_of_le le).mp ((repr y).1.trans sw.symm)
      exact (repr y).2.symm.trans (congrArg V (funext fun i => E i (mem_univ i)))
    refine ⟨x,r,⟨rp,fun i hi => tang ⟨i,hi⟩,v,?_,?_⟩,unique,?_⟩
    · exact fun i j hj h => hv i j (mem_erase.mpr ⟨h,hj⟩)
    · intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      suffices V (c y) ∈ convexHull ℝ (Set.range v) by rwa [(repr y).2] at this
      refine (convex_convexHull ℝ _).sum_mem ?_ (repr y).1
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
      intro i _
      have h := abs_real_inner_le_norm (u i) (y - x)
      rw [hu, one_mul, inner_sub_right] at h
      have e : |c y i - c x i| < r * t i := by
        unfold c t
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_right (h.trans_lt hy) (tp i)
      rw [show c x i = r * t i from coord w sw i] at e
      linarith [(abs_lt.mp e).1]
    · rintro y s ⟨hs,ht,z,hz,hball⟩
      have zv : z = v := funext fun i => (gp.1 _ (he i)).unique
        (fun j hj => hz i j (mem_erase.mp hj).2 (mem_erase.mp hj).1) (hv i)
      subst z
      have pos (i : T) : 0 ≤ c y i := by
        have cv : Convex ℝ {l | 0 ≤ c l i} := by
          intro l hl m hm f g hf hg hfg
          change 0 ≤ c l i at hl
          change 0 ≤ c m i at hm
          change 0 ≤ c (f • l + g • m) i
          have e : c (f • l + g • m) i = f * c l i + g * c m i := by
            unfold c
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rw [show g = 1 - f by linarith]; ring
          rw [e]; exact add_nonneg (mul_nonneg hf hl) (mul_nonneg hg hm)
        refine convexHull_min ?_ cv (hball (Metric.mem_ball_self hs))
        rintro _ ⟨j,rfl⟩
        change 0 ≤ c (v j) i
        by_cases e : j = i
        · subst j; unfold c; exact (div_self (an i)).symm ▸ (zero_le_one : (0:ℝ) ≤ 1)
        simp [c,off j i e]
      have E : s * (∑ i, t i) = 1 := by
        rw [mul_sum, ← (repr y).1]
        apply sum_congr rfl
        intro i _
        exact ((abs_of_nonneg (pos i)).symm.trans ((distc y i).trans
          (congrArg (· * t i) (ht i i.property)))).symm
      have sr : s = r := mul_right_cancel₀ sp.ne' (E.trans (inv_mul_cancel₀ sp.ne').symm)
      exact ⟨unique y fun i hi => (ht i hi).le.trans sr.le,sr⟩
  have pick : ∀ T : Finset (Fin n), ∃ x r, T.card = d + 1 →
      isInball u b T x r ∧ (∀ y, (∀ i ∈ T, D i y ≤ r) → y = x) ∧
        (∀ y s, isInball u b T y s → y = x ∧ s = r) := by
    intro T
    by_cases h : T.card = d + 1
    · obtain ⟨x,r,H⟩ := geo T h; exact ⟨x,r,fun _ => H⟩
    exact ⟨0,0,fun e => (h e).elim⟩
  choose X R hX using pick
  let L := fun (T : Finset (Fin n)) i => D i (X T) < R T
  let B := fun (S : Finset (Fin n)) => S.powersetCard (d+1)
  let A := fun S T => Finset.filter (L T) (S : Finset (Fin n))
  let C := fun S k => ((B S).filter fun T => (A S T).card = k).card
  have dis (S T : Finset (Fin n)) (ht : T ∈ B S) (i) (hi : i ∈ T) : ¬ L T i :=
    ((hX T (mem_powersetCard.mp ht).2).1.2.1 i hi).not_lt
  have sub (S T : Finset (Fin n)) (ht : T ∈ B S) : A S T ⊆ S \ T := by
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨h,fun f => dis S T ht i f e⟩
  have top (S : Finset (Fin n)) (hs : d+1 ≤ S.card) :
      C S (S.card - d - 1) = 1 := by
    obtain ⟨T,ht,hmax⟩ := exists_max_image (B S) R (powersetCard_nonempty.mpr hs)
    have hT := mem_powersetCard.mp ht
    have H := hX T hT.2
    let F := fun i => {y | D i y ≤ R T}
    have cv (i : Fin n) (_ : i ∈ S) : Convex ℝ (F i) := by
      intro y hy z hz f g hf hg hfg
      change |inner ℝ (u i) y - b i| ≤ R T at hy
      change |inner ℝ (u i) z - b i| ≤ R T at hz
      change |inner ℝ (u i) (f • y + g • z) - b i| ≤ R T
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        show f * inner ℝ (u i) y + g * inner ℝ (u i) z - b i =
          f * (inner ℝ (u i) y - b i) + g * (inner ℝ (u i) z - b i) by
            linear_combination b i * hfg]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hf, abs_of_nonneg hg]
      nlinarith [mul_le_mul_of_nonneg_left hy hf,mul_le_mul_of_nonneg_left hz hg,
        congrArg (· * R T) hfg]
    have dim : Module.finrank ℝ (Point d) = d := by simp [Point]
    obtain ⟨y,hy⟩ := Convex.helly_theorem (by rwa [dim] : Module.finrank ℝ (Point d) + 1 ≤ S.card)
      cv (by
        intro U hU hcard
        rw [dim] at hcard
        refine ⟨X U, Set.mem_iInter₂.mpr fun i hi => ?_⟩
        exact ((hX U hcard).1.2.1 i hi).le.trans (hmax U (mem_powersetCard.mpr ⟨hU,hcard⟩)))
    have all : ∀ i ∈ S, D i (X T) ≤ R T := by
      have e := H.2.1 y fun i hi => Set.mem_iInter₂.mp hy i (hT.1 hi)
      rw [← e]; exact fun i hi => Set.mem_iInter₂.mp hy i hi
    have eq (i) (hi : D i (X T) = R T) : i ∈ T := by
      let P := {j | D j (X T) = R T}
      have e : (T : Set (Fin n)) = P := Set.eq_of_subset_of_ncard_le
        (fun j hj => H.1.2.1 j hj) (by
          rw [Set.ncard_coe_finset,hT.2]; exact gp.2.2 _ _ H.1.1)
      exact show i ∈ (T : Set (Fin n)) from e.symm ▸ (show i ∈ P from hi)
    apply card_eq_one.mpr
    refine ⟨T, ?_⟩
    ext U
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hu',hc⟩
      obtain ⟨us,uc⟩ := mem_powersetCard.mp hu'
      have ae := eq_of_subset_of_card_le (sub S U hu') (by
        rw [card_sdiff_of_subset us,uc,hc]; omega)
      have bound (i) (hi : i ∈ S) : D i (X U) ≤ R U := by
        by_cases h : i ∈ U
        · exact ((hX U uc).1.2.1 i h).le
        have m : i ∈ A S U := ae.symm ▸ mem_sdiff.mpr ⟨hi,h⟩
        exact le_of_lt (mem_filter.mp m).2
      have e := H.2.1 (X U) fun i hi => (bound i (hT.1 hi)).trans (hmax U hu')
      have re : R U = R T := by
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
        have g := bound i (hT.1 hi)
        rw [e, show D i (X T) = R T from H.1.2.1 i hi] at g
        exact le_antisymm (hmax U hu') g
      apply eq_of_subset_of_card_le _ (by omega)
      intro i hi
      apply eq
      rw [← e, ← re]; exact (hX U uc).1.2.1 i hi
    · rintro rfl
      refine ⟨ht,?_⟩
      have ae : A S U = S \ U := by
        apply Subset.antisymm (sub _ _ ht)
        intro i hi
        obtain ⟨h,g⟩ := mem_sdiff.mp hi
        exact mem_filter.mpr ⟨h,lt_of_le_of_ne (all i h) (fun e => g (eq i e))⟩
      rw [ae,card_sdiff_of_subset hT.1,hT.2]; omega
  have recu (S : Finset (Fin n)) (k : ℕ) :
      ∑ i ∈ S, C (S.erase i) k =
      C S k * (S.card - d - 1 - k) + C S (k+1) * (k+1) := by
    let P := fun i T => i ∉ (T : Finset (Fin n)) ∧ (A (S.erase i) T).card = k
    have row (i : Fin n) : C (S.erase i) k =
        ∑ T ∈ B S, if P i T then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
      unfold C
      congr 1
      ext T
      simp only [B,mem_filter,mem_powersetCard,P]
      have e : T ⊆ S.erase i ↔ T ⊆ S ∧ i ∉ T := by
        constructor
        · intro h
          exact ⟨h.trans (erase_subset _ _),fun f => notMem_erase i S (h f)⟩
        · rintro ⟨h,g⟩ j hj
          exact mem_erase.mpr ⟨fun e => g (e ▸ hj),h hj⟩
      rw [e]; tauto
    simp_rw [row]
    rw [sum_comm]
    have cc (j : ℕ) : C S j = ∑ T ∈ B S, if (A S T).card = j then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
    rw [cc k,cc (k+1),sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
    let M := A S T
    let N := (S \ T) \ M
    have ms : M ⊆ S \ T := sub S T ht
    have nc : N.card = S.card - d - 1 - M.card := by
      unfold N; rw [card_sdiff_of_subset ms,card_sdiff_of_subset ts,tc]; omega
    have em (i : Fin n) : A (S.erase i) T = M.erase i := by
      ext j; simp [M,A,and_assoc]
    have pn (i : Fin n) (hi : i ∈ S) :
        (if P i T then 1 else 0 : ℕ) =
        (if i ∈ N then 1 else 0) * (if M.card = k then 1 else 0) +
        (if i ∈ M then 1 else 0) * (if M.card = k+1 then 1 else 0) := by
      unfold P
      rw [em]
      by_cases h : i ∈ M
      · have g := (mem_sdiff.mp (ms h)).2
        have pos := card_pos.mpr (show M.Nonempty from ⟨i,h⟩)
        have e : M.card - 1 = k ↔ M.card = k+1 := by omega
        simp [card_erase_of_mem h,N,h,g,e]
      · by_cases g : i ∈ T <;> simp [N,h,hi,g]
    rw [sum_congr rfl pn,sum_add_distrib,← sum_mul,← sum_mul,sum_boole,sum_boole,
      Nat.cast_id,Nat.cast_id]
    have f (U : Finset (Fin n)) (h : U ⊆ S) : S.filter (· ∈ U) = U := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun g => h g)
    rw [f N ((sdiff_subset).trans sdiff_subset),f M (ms.trans sdiff_subset),nc]
    change _ = (if M.card = k then 1 else 0) * _ + (if M.card = k+1 then 1 else 0) * _
    split_ifs <;> simp only [mul_zero,zero_mul,one_mul,mul_one] <;> omega
  have count (m : ℕ) : ∀ (S : Finset (Fin n)) (k : ℕ),
      S.card = d + m + 1 + k → C S k = (d+m).choose d := by
    induction m with
    | zero =>
      intro S k h
      simpa only [show S.card - d - 1 = k by omega,Nat.add_zero,Nat.choose_self]
        using top S (by omega)
    | succ m ih =>
      intro S k h
      have g := recu S k
      have row (i) (hi : i ∈ S) : C (S.erase i) k = (d+m).choose d :=
        ih _ _ (by rw [card_erase_of_mem hi]; omega)
      rw [sum_congr rfl row, sum_const, smul_eq_mul, ih S (k+1) (by omega),
        show S.card - d - 1 - k = m+1 by omega,h] at g
      have e := Nat.choose_mul_succ_eq (d+m) d
      rw [show d+m+1-d = m+1 by omega] at e
      apply Nat.eq_of_mul_eq_mul_right (show 0 < m+1 by omega)
      rw [← Nat.add_assoc d m 1,← e]
      nlinarith
  intro k hk
  let U : Finset (Fin n) := univ
  have cu : U.card = n := by simp [U]
  have target : C U k = (n-k-1).choose d := by
    rw [count (n-d-1-k) U k (by omega),show d + (n-d-1-k) = n-k-1 by omega]
  refine Eq.trans ?_ target
  unfold C
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext T
  rw [Set.mem_ofPred,mem_coe,mem_filter,mem_powersetCard]
  have card : ({i : Fin n | planeDistance (u i) (X T) (b i) < R T} :
      Set (Fin n)).ncard = (A U T).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [A,U,L,D]
  constructor
  · rintro ⟨ht,y,s,hy,hs⟩
    obtain ⟨rfl,rfl⟩ := (hX T ht).2.2 y s hy
    exact ⟨⟨subset_univ _,ht⟩,card.symm.trans hs⟩
  · rintro ⟨⟨_,ht⟩,hc⟩
    exact ⟨ht,X T,R T,(hX T ht).1,card.trans hc⟩

