import OMAStatements.S_mo_504200
-- ID: mo-504200
-- UTC: 2026-12-21T01:49:17Z
-- SHA: 36a20df7bc4881ff07cd8af10933a8062bf16c71
-- Model: GPT-6
open OMA.S_mo_504200 Finset
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_504200.main := by
  intro n m hm hmn
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have expand (w : Fin n → ℕ) (k : ℕ) :
        alternant n w * elementary n m k =
        ∑ s ∈ (univ : Finset (Fin n)).powersetCard m,
          alternant n (fun i => w i + if i ∈ s then k else 0) := by
      classical
      have de (v : Fin n → ℕ) := Matrix.det_apply' (show Matrix (Fin n) (Fin n) (Poly n) from fun i j => MvPolynomial.X j ^ (v i + (n-1-i.val)))
      change ∀ v, alternant n v = _ at de
      simp only [de, elementary, sum_mul]
      rw [sum_comm (s := (univ : Finset (Fin n)).powersetCard m)]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_sum]
      refine sum_bij' (fun s _ => s.map σ.toEmbedding)
        (fun s _ => s.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
      · simp [mem_powersetCard]
      · simp [mem_powersetCard]
      · intro s hs
        ext i
        simp
      · intro s hs
        ext i
        simp
      · intro s hs
        rw [mul_assoc]
        congr 1
        have e : (∏ i ∈ s, (MvPolynomial.X i : Poly n) ^ k) = ∏ i : Fin n, if i ∈ s then (MvPolynomial.X i : Poly n) ^ k else 1 := by rw [← prod_filter]; simp
        rw [e, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        by_cases h : i ∈ s <;> simp [h, add_right_comm (w (σ i)) k, pow_add, mul_assoc]
    classical
    let B := (univ : Finset (Fin n)).powersetCard m
    let D (v : Fin n → ℕ) : Matrix (Fin n) (Fin n) (Poly n) :=
      fun i j => MvPolynomial.X j ^ (v i + (n-1-i.val))
    have nz (v : Fin n → ℕ) (h : alternant n v ≠ 0) (i j : Fin n) (hne : i ≠ j) :
        v i + (n-1-i.val) ≠ v j + (n-1-j.val) := by
      intro he
      apply h
      change (D v).det = 0
      apply Matrix.det_zero_of_row_eq hne
      funext x
      simp only [D, he]
    have cut (P : ℕ → Prop) (h : ∀ i, P i → i < n)
        (hp : ∀ i, P (i+1) → P i) :
        ∃ a : ℕ, ∀ i, P i ↔ i < a := by
      have ex : ∃ i, ¬ P i := ⟨n, fun hn => lt_irrefl _ (h n hn)⟩
      refine ⟨Nat.find ex, fun i => ⟨fun hi => ?_, fun hi => by_contra fun hh => ?_⟩⟩
      · by_contra! hh
        have aux : ∀ j, Nat.find ex ≤ j → P j → False := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => exact Nat.find_spec ex
          | succ j _ ih => exact fun hj => ih (hp j hj)
        exact aux i hh hi
      · exact (Nat.not_le.mpr hi) (Nat.find_min' ex hh)
    let pref (a : ℕ) := univ.filter (fun i : Fin n => i.val < a)
    have pc (a : ℕ) (ha : a ≤ n) : (pref a).card = a := by
      rw [← card_range a]
      apply card_bij (fun i _ => i.val)
      · simp [pref]
      · exact fun _ _ _ _ h => Fin.ext h
      · intro i hi
        rw [mem_range] at hi
        exact ⟨⟨i, by omega⟩, by simp [pref, hi], rfl⟩
    have e1 : alternant n (fun _ => 0) * elementary n m 1 =
        alternant n (fun i => if i.val < m then 1 else 0) := by
      rw [expand, sum_eq_single_of_mem (pref m) (by simp [pref, mem_powersetCard, pc m hmn.le] <;> exact pc m hmn.le)]
      · simp [pref]
      intro s hs hne
      simp only [zero_add]
      by_contra h
      let P := fun i : ℕ => ∃ hi : i < n, (⟨i,hi⟩ : Fin n) ∈ s
      obtain ⟨a,ha⟩ := cut P (by rintro i ⟨hi,_⟩; exact hi) (by
        rintro i ⟨hi,hj⟩
        refine ⟨by omega, ?_⟩
        by_contra hx
        have q := nz _ h ⟨i, by omega⟩ ⟨i+1,hi⟩ (by simp)
        simp only [if_neg hx, if_pos hj] at q
        omega)
      have han : a ≤ n := by
        by_contra! hn
        obtain ⟨hi,_⟩ := (ha n).mpr hn
        omega
      have he : s = pref a := by
        ext i
        simpa [P,pref] using ha i.val
      have hc := (mem_powersetCard.mp hs).2
      rw [he, pc a han] at hc
      exact hne (hc ▸ he)
    let C (t : Bool) (a b : ℕ) := univ.filter (fun i : Fin n =>
      if t then (i.val % 2 = 0 ∧ i.val / 2 < a) ∨ (i.val % 2 = 1 ∧ i.val / 2 < b)
      else i.val < a ∨ (m ≤ i.val ∧ i.val < m+b))
    let fits (t : Bool) (a b : ℕ) := if t then 2*a ≤ n+1 ∧ 2*b ≤ n else a ≤ m ∧ m+b ≤ n
    have cc (t : Bool) (a b : ℕ) (h : fits t a b) : (C t a b).card = a+b := by
      conv_rhs => rw [← card_range (a+b)]
      apply card_bij (fun i _ => if t then
          (if i.val % 2 = 0 then i.val / 2 else a + i.val / 2)
          else if i.val < m then i.val else a + (i.val-m))
      · intro i hi
        cases t <;> simp [C,fits] at hi h ⊢ <;> split <;> omega
      · intro i hi j hj he
        apply Fin.ext
        cases t <;> simp [C,fits] at hi hj he h <;> split_ifs at he <;> omega
      · intro i hi
        rw [mem_range] at hi
        cases t
        · simp [fits] at h
          by_cases ha : i < a
          · exact ⟨⟨i, by omega⟩, by simp [C, ha], by simp [show i < m by omega]⟩
          · refine ⟨⟨m+(i-a), by omega⟩, ?_, ?_⟩ <;> simp [C] <;> omega
        · simp [fits] at h
          by_cases ha : i < a
          · refine ⟨⟨2*i, by omega⟩, ?_, ?_⟩ <;> simp [C] <;> omega
          · refine ⟨⟨2*(i-a)+1, by omega⟩, ?_, ?_⟩ <;> simp [C] <;> (try split) <;> omega
    let V (t : Bool) (s : Finset (Fin n)) (i : Fin n) :=
      if t then (if i ∈ s then 2 else 0)
      else (if i.val < m then 1 else 0) + (if i ∈ s then 1 else 0)
    let I := (range (m+1)).filter fun r => m+r ≤ n
    let A (t : Bool) (r : ℕ) := if t then (if (m-r)%2 = 0 then (m-r)/2 else (m+r+1)/2) else m-r
    let S (t : Bool) (r : ℕ) := C t (A t r) (m-A t r)
    have fitA (t : Bool) (r : ℕ) (hr : r ∈ I) : A t r ≤ m ∧ fits t (A t r) (m-A t r) := by
      simp [I] at hr
      cases t <;> simp [fits,A] <;> (try split_ifs) <;> omega
    have cover (t : Bool) (s : Finset (Fin n)) (hs : s ∈ B) (h : alternant n (V t s) ≠ 0) :
        ∃ r ∈ I, S t r = s := by
      let P (i : ℕ) := ∃ hi : i < n, (⟨i,hi⟩ : Fin n) ∈ s
      have step (i j : ℕ) (hij : if t then j = i+2 else j = i+1 ∧ (i < m ↔ j < m))
          (hj : P j) : P i := by
        obtain ⟨hj,hj'⟩ := hj
        have lt : i < j := by split at hij <;> omega
        refine ⟨by omega, ?_⟩
        by_contra hi
        have q := nz _ h ⟨i,by omega⟩ ⟨j,hj⟩ (by simp; omega)
        cases t <;> simp only [V,hi,hj',if_true,if_false,Bool.false_eq_true] at hij q <;>
          (try split_ifs at q) <;> omega
      obtain ⟨a,ha⟩ := cut (fun i => if t then P (2*i) else i < m ∧ P i)
        (by intro i hi; split at hi; · obtain ⟨_,_⟩ := hi; omega
            · omega)
        (by intro i hi; cases t <;> simp at hi ⊢
            · exact ⟨by omega, step i _ (by simp; omega) hi.2⟩
            · exact step _ _ (by simp; omega) hi)
      obtain ⟨b,hb⟩ := cut (fun i => if t then P (2*i+1) else P (m+i))
        (by intro i hi; split at hi <;> obtain ⟨_,_⟩ := hi <;> omega)
        (by intro i hi; cases t <;> simp at hi ⊢ <;> exact step _ _ (by simp; omega) hi)
      have fit : fits t a b := by
        cases t <;> simp [fits] at ha hb ⊢
        · constructor
          · by_contra! hh
            exact (lt_irrefl _) ((ha m).mpr hh).1
          · by_contra! hh
            obtain ⟨_,_⟩ := (hb (n-m)).mpr (by omega)
            omega
        · constructor
          · by_contra! hh
            obtain ⟨_,_⟩ := (ha ((n+1)/2)).mpr (by omega)
            omega
          · by_contra! hh
            obtain ⟨_,_⟩ := (hb (n/2)).mpr (by omega)
            omega
      have he : C t a b = s := by
        ext i
        have hp : P i.val ↔ i ∈ s := by simp [P]
        rw [← hp]
        cases t <;> simp [C] at ha hb ⊢
        · by_cases hi : i.val < m
          · rw [← ha]; simp [hi,not_le.mpr hi]
          · have hh := hb (i.val-m)
            rw [show m+(i.val-m) = i.val by omega] at hh
            simp [fits] at fit
            rw [hh]; omega
        · rw [← ha, ← hb]
          by_cases hi : i.val % 2 = 0
          · simp [hi,show 2*(i.val/2) = i.val by omega]
          · simp [show i.val%2 = 1 by omega,show 2*(i.val/2)+1 = i.val by omega]
      have hc := cc t a b fit
      rw [he, (mem_powersetCard.mp hs).2] at hc
      suffices ∃ r ∈ I, A t r = a by
        obtain ⟨r,hr,hr'⟩ := this
        exact ⟨r,hr,by unfold S; rw [hr',show m-a = b by omega,he]⟩
      cases t <;> simp [fits] at fit
      · exact ⟨b,by simp [I]; omega, by simp [A]; omega⟩
      · refine ⟨if a ≤ b then b-a else a-b-1, ?_, ?_⟩ <;> simp [I,A] <;> split_ifs <;> omega
    have sm (t : Bool) (r : ℕ) (hr : r ∈ I) (i : Fin n) :
        i ∈ S t r ↔ i.val < m-r ∨ (i.val < m+r ∧
          if t then (m-r)%2 ≠ i.val%2 else m ≤ i.val) := by
      simp [I] at hr
      cases t <;> simp [S,C,A] <;> (try split_ifs) <;> omega
    have totals (t : Bool) :
        ∑ s ∈ B, alternant n (V t s) = ∑ r ∈ I, alternant n (V t (S t r)) := by
      have sub : I.image (S t) ⊆ B := by
        intro s hs
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
        obtain ⟨h1,h2⟩ := fitA t r hr
        simp [B,mem_powersetCard,S,cc _ _ _ h2,h1]
      rw [← sum_subset sub (by
        intro s hs hn
        by_contra h
        exact hn (mem_image.mpr (cover t s hs h)))]
      apply sum_image
      intro r hr q hq he
      have aux (x y : ℕ) (hx : x ∈ I) (hy : y ∈ I) (ee : S t x = S t y) : x ≤ y := by
        by_contra! hh
        let i : Fin n := ⟨m-x,by omega⟩
        have eq := sm t x hx i
        rw [ee, sm t y hy] at eq
        simp [I] at hx hy
        cases t <;> simp [i] at eq <;> omega
      exact le_antisymm (aux r q hr hq he) (aux q r hq hr he.symm)
    let F (r : ℕ) := alternant n (fun i => shape m r i.val)
    have first (r : ℕ) (hr : r ∈ I) : alternant n (V false (S false r)) = F r := by
      unfold F
      congr 1
      funext i
      have hh := sm false r hr i
      simp [I] at hr
      simp [V,hh,shape]
      split_ifs <;> omega
    have second (r : ℕ) (hr : r ∈ I) :
        alternant n (V true (S true r)) = (-1 : Poly n)^r * F r := by
      let W (k : ℕ) := fun i : Fin n =>
        if i.val < m-r then 2 else if i.val < m-r+2*k then 1
        else if i.val < m+r ∧ (m-r)%2 ≠ i.val%2 then 2 else 0
      have hr' := hr
      simp [I] at hr'
      have start : V true (S true r) = W 0 := by
        funext i
        simp [V,sm true r hr,W]
        split_ifs <;> omega
      have finish : alternant n (W r) = F r := by
        unfold F
        congr 1
        funext i
        simp [W,shape,show m-r+2*r=m+r by omega]
        split_ifs <;> omega
      suffices ∀ k ≤ r, alternant n (W 0) = (-1 : Poly n)^k * alternant n (W k) by
        rw [start,this r le_rfl,finish]
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        let a : Fin n := ⟨m-r+2*k,by omega⟩
        let b : Fin n := ⟨m-r+2*k+1,by omega⟩
        have hab : a ≠ b := by simp [a,b]
        have eq : D (W k) = (D (W (k+1))).submatrix (Equiv.swap a b) id := by
          apply Matrix.ext; intro i j
          rw [Matrix.submatrix_apply]
          simp only [D, id_eq]
          apply congrArg (fun e : ℕ => (MvPolynomial.X j : Poly n) ^ e)
          have bound : m-r+2*k+1 < n := by omega
          clear hab
          by_cases h : i = a
          · subst i
            rw [Equiv.swap_apply_left]
            simp [W,a,b]
            split_ifs <;> omega
          by_cases g : i = b
          · subst i
            rw [Equiv.swap_apply_right]
            clear h; simp [W,a,b]
            split_ifs <;> omega
          rw [Equiv.swap_apply_of_ne_of_ne h g]
          have ha : i.val ≠ m-r+2*k := fun e => h (Fin.ext e)
          have hb : i.val ≠ m-r+2*k+1 := fun e => g (Fin.ext e)
          clear h g
          simp only [W]
          split_ifs <;> omega
        have neg : alternant n (W k) = -alternant n (W (k+1)) := by
          change (D (W k)).det = -(D (W (k+1))).det
          rw [eq, Matrix.det_permute, Equiv.Perm.sign_swap hab]
          simp
        rw [ih (by omega),neg,pow_succ]
        ring
    rw [sq, mul_sub, ← mul_assoc,e1,expand, expand]
    simp only [zero_add]
    change (∑ s ∈ B, alternant n (V false s)) - (∑ s ∈ B, alternant n (V true s)) = _
    rw [totals,totals,← sum_sub_distrib]
    have fi : (range (m+1)).filter (fun r => Odd r ∧ m+r ≤ n) = I.filter Odd := by
      ext r
      simp [I,and_comm,and_left_comm]
    rw [fi,sum_filter (s := I) Odd,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [first r hr,second r hr]
    change F r - (-1 : Poly n)^r * F r = 2 * (if Odd r then F r else 0)
    rcases Nat.even_or_odd r with he|ho
    · rw [if_neg (by simpa using he : ¬ Odd r),he.neg_one_pow]
      ring
    · rw [if_pos ho,ho.neg_one_pow]
      ring
  · rw [card_eq_one]
    have h1 : 1 ∈ (range (m+1)).filter (fun r => Odd r ∧ m+r ≤ n) := by
      simp only [mem_filter, mem_range, odd_one, true_and]
      omega
    constructor
    · rintro ⟨x,hx⟩
      rw [hx, mem_singleton] at h1
      by_contra! h
      have h3 : 3 ∈ (range (m+1)).filter (fun r => Odd r ∧ m+r ≤ n) := by
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide, by omega⟩
      rw [hx, mem_singleton] at h3
      omega
    · intro h
      refine ⟨1, ?_⟩
      ext r
      rw [mem_singleton]
      constructor
      · intro hr
        obtain ⟨hr, ⟨k,hk⟩,hle⟩ := mem_filter.mp hr
        replace hr := mem_range.mp hr
        omega
      · rintro rfl
        exact h1
  · have pair : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → Poly n),
        2 * (∑ t ∈ s.powersetCard 2, ∏ i ∈ t, f i) =
        (∑ i ∈ s, f i)^2 - ∑ i ∈ s, f i ^ 2 := by
      intro α inst s f
      induction s using Finset.induction_on with
      | empty => simp [powersetCard_eq_filter, filter_singleton]
      | @insert a s ha ih =>
        rw [powersetCard_succ_insert ha 1, sum_union, sum_image, powersetCard_one]
        · rw [sum_map]
          simp [ha, sum_insert]
          have e : (∑ x ∈ s, ∏ i ∈ ({a,x} : Finset α), f i) = f a * ∑ x ∈ s, f x := by
            rw [mul_sum]
            refine sum_congr rfl fun x hx => ?_
            have h : a ≠ x := by rintro rfl; contradiction
            simp [h]
          rw [e]
          linear_combination ih
        · intro x hx y hy he
          have hx' := (mem_powersetCard.mp hx).1
          have hy' := (mem_powersetCard.mp hy).1
          have h := congrArg (fun t : Finset α => t.erase a) he
          simpa [show a ∉ x from fun h => ha (hx' h), show a ∉ y from fun h => ha (hy' h)] using h
        · rw [disjoint_left]
          intro x hx hy
          obtain ⟨y,_,rfl⟩ := mem_image.mp hy
          exact ha ((mem_powersetCard.mp hx).1 (mem_insert_self _ _))
    unfold doubleWedgeCharacter elementary
    rw [show (8 : Poly n) = 4 * 2 by norm_num, mul_assoc, pair]
    let s := (univ : Finset (Fin n)).powersetCard m
    let f := fun t : Finset (Fin n) => ∏ i ∈ t, (MvPolynomial.X i : Poly n)
    have h := pair s f
    have g := pair s (fun t => f t ^ 2)
    simp only [f, s, ← prod_pow, ← pow_mul] at h g
    simp only [pow_one, ← prod_pow]
    rw [show 2 * 2 = 4 by decide] at g
    rw [← h, ← g]
    ring
