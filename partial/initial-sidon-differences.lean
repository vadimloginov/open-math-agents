import OMAStatements.S_initial_sidon_differences
import Mathlib
-- ID: initial-sidon-differences
-- UTC: 2026-12-23T22:05:02Z
-- SHA: 3b59a993030c868daa31022fba33227f670e02a1
-- Model: GPT-6
open OMA.S_initial_sidon_differences Finset
open scoped Pointwise

-- Sliding windows of length H. A sharper estimate for long shifts would be
-- needed to replace the exponent 5/3 by the requested 3/2.
set_option maxHeartbeats 3200000 in
theorem OMA.partial_1 (A : Finset ℤ) (hs : IsSidon A) (hn : 2 ≤ A.card)
    (H : ℕ) (hH : 0 < H) (cover : Icc (1:ℤ) (2*H-1) ⊆ A - A) :
    H^3 ≤ 8*A.card^5 := by
  classical
  let K := 2*A.card^2 / H
  let T := range (K+1)
  let I := range H
  let b (k i : ℕ) : ℤ := ↑(k*H+i)
  let U := (T ×ˢ I).image (fun z => b z.1 z.2)
  let S := A + U
  let g (u x : ℤ) : ℤ := if x-u ∈ A then 1 else 0
  let f (k : ℕ) (x : ℤ) := ∑ i ∈ I, g (b k i) x
  let N := (A.card : ℤ)
  have mem (u : ℤ) (hu : u ∈ U) (x : ℤ) (hx : x-u ∈ A) : x ∈ S := by
    exact Finset.mem_add.mpr ⟨x-u,hx,u,hu,by ring⟩
  have mass (u : ℤ) (hu : u ∈ U) : ∑ x ∈ S, g u x = N := by
    have e : S.filter (fun x => x-u ∈ A) = A.image (· + u) := by
      ext x
      simp only [mem_filter, mem_image]
      exact ⟨fun h => ⟨x-u,h.2,by ring⟩, by
        rintro ⟨a,ha,rfl⟩
        have h : a+u-u ∈ A := by simpa
        exact ⟨mem _ hu _ h,h⟩⟩
    unfold g
    rw [← sum_filter, e, sum_const, card_image_of_injective _ (add_left_injective u)]
    simp [N]
  have corr (u v : ℤ) (hu : u ∈ U) (d : u < v) (hd : v-u ≤ 2*H-1) :
      ∑ x ∈ S, g u x * g v x = 1 := by
    obtain ⟨a,ha,c,hc,he⟩ := Finset.mem_sub.mp (cover (Finset.mem_Icc.mpr ⟨by omega,hd⟩))
    have ea : c+v-u = a := by omega
    rw [sum_eq_single_of_mem (c+v) (mem u hu _ (by rwa [ea]))]
    · simp [g,ea,ha,hc]
    intro x _ ne
    unfold g
    split_ifs with h1 h2
    · have h := hs (v-u) (by omega) (x := (x-u,x-v)) (y := (a,c))
        ⟨h1,h2,by dsimp; ring⟩ ⟨ha,hc,he⟩
      exact False.elim (ne (by have := congrArg Prod.snd h; simp at this; omega))
    all_goals simp
  have ub (k i : ℕ) (hk : k ∈ T) (hi : i ∈ I) : b k i ∈ U :=
    mem_image.mpr ⟨(k,i),mem_product.mpr ⟨hk,hi⟩,rfl⟩
  have expand (k l : ℕ) :
      ∑ x ∈ S, f k x * f l x =
        ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ S, g (b k i) x * g (b l j) x := by
    unfold f
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have norm (k : ℕ) (hk : k ∈ T) :
      ∑ x ∈ S, f k x * f k x = (H:ℤ)*(H+(N-1)) := by
    rw [expand]
    have aux (i : ℕ) (hi : i ∈ I) :
        ∑ j ∈ I, ∑ x ∈ S, g (b k i) x * g (b k j) x = H+(N-1) := by
      trans ∑ j ∈ I, ((1:ℤ) + if i = j then N-1 else 0)
      · apply sum_congr rfl
        intro j hj
        have u := ub k i hk hi
        have v := ub k j hk hj
        simp only [I, mem_range] at hi hj
        rcases lt_trichotomy i j with e|rfl|e
        · rw [if_neg e.ne, add_zero]
          apply corr _ _ u <;> unfold b <;> omega
        · rw [if_pos rfl, show (1:ℤ)+(N-1) = N by ring, ← mass _ u]
          apply sum_congr rfl
          intro x _
          unfold g
          split <;> simp
        · rw [if_neg e.ne', add_zero]
          simp_rw [mul_comm (g (b k i) _)]
          apply corr _ _ v <;> unfold b <;> omega
      · rw [sum_add_distrib, sum_ite_eq_of_mem _ _ (fun _ => N-1) hi]
        simp [I]
    rw [sum_congr rfl aux]
    simp [I]
  have adj (k : ℕ) (hk : k ∈ T) :
      ∑ x ∈ S, f k x * f (k+1) x = (H:ℤ)^2 := by
    rw [expand]
    trans ∑ _i ∈ I, ∑ _j ∈ I, (1:ℤ)
    · apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      apply corr _ _ (ub k i hk hi) <;> unfold b <;>
        simp only [I, mem_range, Nat.add_mul, one_mul] at * <;> omega
    simp [I,sq]
  have zero : 0 ∈ T := mem_range.mpr (Nat.succ_pos _)
  have dist (k l : ℕ) (hk : k ∈ T) (hl : l ∈ T) :
      ∑ x ∈ S, (f l x - f k x)^2 =
        2*((H:ℤ)*(H+(N-1)) - ∑ x ∈ S, f k x * f l x) := by
    simp_rw [show ∀ x, (f l x - f k x)^2 =
      f l x * f l x + f k x * f k x - 2*(f k x * f l x) from fun x => by ring]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, norm k hk, norm l hl]
    ring
  have far (k : ℕ) (hk : k ∈ T) :
      (H:ℤ)^2 - k^2*H*N ≤ ∑ x ∈ S, f 0 x * f k x := by
    have est (x : ℤ) :
        (f k x - f 0 x)^2 ≤ (k:ℤ) * ∑ j ∈ range k, (f (j+1) x - f j x)^2 := by
      have hh := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun j => f (j+1) x - f j x)
      rw [sum_range_sub (fun j => f j x), card_range] at hh
      exact hh
    have e := sum_le_sum (fun x (_ : x ∈ S) => est x)
    rw [dist 0 k zero hk, ← mul_sum, sum_comm] at e
    have step (j : ℕ) (hj : j ∈ range k) :
        ∑ x ∈ S, (f (j+1) x - f j x)^2 = 2*H*(N-1) := by
      have hj' : j ∈ T := mem_range.mpr (by simp only [T,mem_range] at hk hj; omega)
      have hs' : j+1 ∈ T := mem_range.mpr (by simp only [T,mem_range] at hk hj; omega)
      rw [dist j _ hj' hs', adj j hj']
      ring
    rw [sum_congr rfl step, sum_const, card_range, nsmul_eq_mul] at e
    have t : 1 ≤ N := by unfold N; omega
    nlinarith only [e, show 0 ≤ (k:ℤ)^2*H by positivity, mul_nonneg (Int.natCast_nonneg H) (sub_nonneg.mpr t)]
  have cap (x : ℤ) : ∑ k ∈ T, f k x ≤ N := by
    unfold f g
    rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    unfold N
    apply Int.ofNat_le.mpr
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => x - b z.1 z.2)
    · exact fun _ h => (mem_filter.mp h).2
    intro z hz w hw eq
    have iz := (mem_product.mp (mem_filter.mp hz).1).2
    have iw := (mem_product.mp (mem_filter.mp hw).1).2
    simp only [I,mem_range] at iz iw
    dsimp only [b] at eq
    have hzw : z.1 = w.1 := by
      rcases lt_trichotomy z.1 w.1 with h|h|h
      · have p := Nat.mul_le_mul_right H h
        rw [Nat.succ_mul] at p
        omega
      · exact h
      · have p := Nat.mul_le_mul_right H h
        rw [Nat.succ_mul] at p
        omega
    rw [hzw] at eq
    exact Prod.ext hzw (by omega)
  have total : ∑ k ∈ T, ∑ x ∈ S, f 0 x * f k x ≤ H*N^2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ S, f 0 x * N := by
        apply sum_le_sum
        intro x _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left (cap x)
        unfold f g
        apply sum_nonneg
        intro i _
        split <;> simp
      _ = _ := by
        rw [← sum_mul]
        unfold f
        rw [sum_comm, sum_congr rfl (fun i hi => mass _ (ub 0 i zero hi))]
        simp [I,sq,mul_assoc]
  have key : H ≤ 2*K^2*A.card := by
    by_contra! h
    have low (k : ℕ) (hk : k ∈ T) :
        (H:ℤ)^2 ≤ 2 * ∑ x ∈ S, f 0 x * f k x := by
      have hk' : k ≤ K := Nat.le_of_lt_succ (mem_range.mp hk)
      have small : 2*k^2*A.card ≤ H := by
        apply le_trans _ h.le
        gcongr
      have small' : 2*(k:ℤ)^2*N ≤ H := by unfold N; exact_mod_cast small
      nlinarith only [far k hk, mul_le_mul_of_nonneg_right small' (Int.natCast_nonneg H)]
    have e := sum_le_sum low
    rw [sum_const, nsmul_eq_mul, ← mul_sum, show T.card = K+1 from card_range _] at e
    have big : 2*A.card^2 < (K+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self K)
    have big' : 2*N^2 < ((K+1:ℕ):ℤ)*H := by unfold N; exact_mod_cast big
    nlinarith only [e,total,mul_lt_mul_of_pos_right big' (show (0:ℤ) < H by omega)]
  have kh : K*H ≤ 2*A.card^2 := Nat.div_mul_le_self _ _
  calc
    H^3 = H*H^2 := by ring
    _ ≤ 2*K^2*A.card*H^2 := Nat.mul_le_mul_right _ key
    _ = 2*(K*H)^2*A.card := by ring
    _ ≤ 2*(2*A.card^2)^2*A.card := by gcongr
    _ = 8*A.card^5 := by ring

theorem OMA.partial_2 (A : Finset ℤ) (hs : IsSidon A) (hn : 2 ≤ A.card) :
    (L A)^3 ≤ 64*A.card^5 := by
  let R := {l : ℕ | Icc (1:ℤ) l ⊆ A - A}
  have hr : R.Nonempty := ⟨0, by intro x hx; rw [mem_Icc] at hx; omega⟩
  have hb : BddAbove R := by
    refine ⟨(A-A).card, ?_⟩
    intro l hl
    have e := Finset.card_le_card (show Icc (1:ℤ) l ⊆ A-A from hl)
    simpa [Int.card_Icc] using e
  have hm : Icc (1:ℤ) (L A) ⊆ A - A := Nat.sSup_mem hr hb
  by_cases h : L A = 0
  · simp [h]
  let H := (L A + 1)/2
  have cp : Icc (1:ℤ) (2*H-1) ⊆ A - A := by
    intro x hx
    apply hm
    rw [mem_Icc] at hx ⊢
    unfold H at hx
    omega
  have b := OMA.partial_1 A hs hn H (by unfold H; omega) cp
  have l : L A ≤ 2*H := by unfold H; omega
  calc
    (L A)^3 ≤ (2*H)^3 := by gcongr
    _ = 8*H^3 := by ring
    _ ≤ 8*(8*A.card^5) := Nat.mul_le_mul_left _ b
    _ = _ := by ring
