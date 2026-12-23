import OMAStatements.S_oeis_a227604_asymptotic
import Mathlib

-- Problem: oeis-a227604-asymptotic
-- Upstream: https://oeis.org/A227604-Asymptotic
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P
open Finset

noncomputable def M (x : Fin 7 → ℤ) : ℝ :=
  if ∀ i, 0 ≤ x i then ((∑ i, x i).toNat.factorial : ℝ) / ∏ i, ((x i).toNat.factorial : ℝ) else 0

def e (a : Fin 7) : Fin 7 → ℤ := Pi.single a 1

lemma e_same (a : Fin 7) : e a a = 1 := by simp [e]
lemma e_ne {a b : Fin 7} (h : b ≠ a) : e a b = 0 := by simp [e, h]
lemma sum_e (a : Fin 7) : ∑ i, e a i = 1 := by simp [e]

lemma M_neg {x : Fin 7 → ℤ} (i : Fin 7) (h : x i < 0) : M x = 0 := by
  unfold M; rw [if_neg]; intro h'; exact absurd (h' i) (by omega)

lemma M_sub (X : Fin 7 → ℕ) (a : Fin 7) :
    M ((fun i => (X i : ℤ)) - e a) =
      (X a : ℝ) * ((∑ i, X i - 1).factorial : ℝ) / ∏ i, ((X i).factorial : ℝ) := by
  by_cases h : X a = 0
  · rw [M_neg a (by simp [h, e_same]), h]; simp
  · have hpos : ∀ i, 0 ≤ ((fun i => (X i : ℤ)) - e a) i := by
      intro i
      by_cases hi : i = a
      · subst hi; simp only [Pi.sub_apply, e_same]; omega
      · simp only [Pi.sub_apply, e_ne hi]; omega
    unfold M
    rw [if_pos hpos]
    have h1 : (∑ i, ((fun i => (X i : ℤ)) - e a) i).toNat = ∑ i, X i - 1 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_e]
      rw [← Nat.cast_sum]; omega
    rw [h1]
    have h2 : (X a : ℝ) * ∏ i, (((((fun i => (X i : ℤ)) - e a) i).toNat.factorial : ℕ) : ℝ) =
        ∏ i, ((X i).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ a), ← Finset.mul_prod_erase univ (fun i => ((X i).factorial : ℝ)) (mem_univ a),
        ← mul_assoc]
      congr 1
      · simp only [Pi.sub_apply, e_same]
        have : ((X a : ℤ) - 1).toNat = X a - 1 := by omega
        rw [this]; exact_mod_cast Nat.mul_factorial_pred h
      · apply Finset.prod_congr rfl
        intro i hi
        simp [e_ne (Finset.ne_of_mem_erase hi)]
    rw [← h2]
    have h3 : (X a : ℝ) ≠ 0 := by exact_mod_cast h
    rw [mul_div_mul_left _ _ h3]

lemma M_rec (x : Fin 7 → ℤ) : M x = ∑ a, M (x - e a) + if x = 0 then 1 else 0 := by
  by_cases h : ∀ i, 0 ≤ x i
  · obtain ⟨X, rfl⟩ : ∃ X : Fin 7 → ℕ, x = fun i => (X i : ℤ) :=
      ⟨fun i => (x i).toNat, by funext i; simp [h i]⟩
    simp only [M_sub]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    unfold M
    rw [if_pos h]
    have h1 : (∑ i, (X i : ℤ)).toNat = ∑ i, X i := by rw [← Nat.cast_sum, Int.toNat_natCast]
    rw [h1]
    simp only [Int.toNat_natCast]
    by_cases hx : (fun i => (X i : ℤ)) = 0
    · have hX : ∀ i, X i = 0 := fun i => by simpa using congrFun hx i
      rw [if_pos hx]; simp [hX]
    · rw [if_neg hx, add_zero]
      have hs : ∑ i, X i ≠ 0 := by
        intro h0
        apply hx
        funext i
        have := (Finset.sum_eq_zero_iff.mp h0) i (mem_univ i)
        simp [this]
      rw [← Nat.cast_sum, ← Nat.cast_mul, Nat.mul_factorial_pred hs]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [M_neg i hi, if_neg (by rintro rfl; simp at hi)]
    rw [Finset.sum_eq_zero, add_zero]
    intro a _
    apply M_neg i
    have : 0 ≤ e a i := by unfold e; by_cases hh : i = a <;> simp [Pi.single_apply, hh]
    simp only [Pi.sub_apply]; omega

noncomputable def sg (σ : Equiv.Perm (Fin 7)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

noncomputable def G (l : Fin 7 → ℤ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 7), sg σ * M (fun i => l i - ((σ i : ℕ) : ℤ))

lemma G_neg {l : Fin 7 → ℤ} (i : Fin 7) (h : l i < 0) : G l = 0 := by
  unfold G
  apply Finset.sum_eq_zero
  intro σ _
  rw [M_neg i (by show l i - ((σ i : ℕ) : ℤ) < 0; omega), mul_zero]

lemma G_rec (l : Fin 7 → ℤ) : G l = ∑ a, G (l - e a) +
    ∑ σ : Equiv.Perm (Fin 7), sg σ * if l = (fun i => ((σ i : ℕ) : ℤ)) then 1 else 0 := by
  unfold G
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [M_rec, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    congr 2
    funext i
    simp only [Pi.sub_apply]; ring
  · congr 1
    apply if_congr _ rfl rfl
    constructor
    · intro h; funext i; have := congrFun h i; simp only [Pi.zero_apply] at this; omega
    · intro h; funext i; have := congrFun h i; simp only [Pi.zero_apply]; omega

lemma M_perm (x : Fin 7 → ℤ) (s : Equiv.Perm (Fin 7)) : M (x ∘ s) = M x := by
  unfold M
  have h1 : (∀ i, 0 ≤ (x ∘ s) i) ↔ ∀ i, 0 ≤ x i :=
    ⟨fun h i => by simpa using h (s.symm i), fun h i => h _⟩
  have h2 : ∑ i, (x ∘ s) i = ∑ i, x i := Equiv.sum_comp s x
  have h3 : ∏ i, (((x ∘ s) i).toNat.factorial : ℝ) = ∏ i, ((x i).toNat.factorial : ℝ) :=
    Equiv.prod_comp s (fun i => ((x i).toNat.factorial : ℝ))
  simp only [h1, h2, h3]

lemma G_swap (l : Fin 7 → ℤ) {a b : Fin 7} (h : a ≠ b) : G (l ∘ Equiv.swap a b) = - G l := by
  unfold G
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have h1 : sg ((Equiv.mulRight (Equiv.swap a b)) σ) = - sg σ := by
    simp [sg, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]
  rw [h1, neg_mul, ← M_perm (fun i => l i - ((σ i : ℕ) : ℤ)) (Equiv.swap a b)]
  rfl

noncomputable def C : ℕ → ℤ → ℝ
  | 0, z => if z = 0 then 1 else 0
  | a + 1, z => if 0 ≤ z then ((z.toNat + a).choose a : ℝ) else 0

lemma C_neg (a : ℕ) (z : ℤ) (h : z < 0) : C a z = 0 := by
  cases a with
  | zero => simp [C, h.ne]
  | succ a => simp [C, h]

lemma C_diff (a : ℕ) (z : ℤ) : C (a + 1) z - C (a + 1) (z - 1) = C a z := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [C_neg _ _ h, C_neg _ _ (by omega : z - 1 < 0), C_neg _ _ h]; simp
  · subst h
    rw [C_neg _ (0 - 1) (by omega)]
    cases a <;> simp [C]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have p1 : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
    have p2 : (m : ℤ) + 1 ≠ 0 := by omega
    cases a with
    | zero => simp [C, p1, p2]
    | succ a =>
      simp only [C, p1, if_true, e1, add_sub_cancel_right, Int.toNat_natCast, Nat.cast_nonneg]
      have : (m + 1 + (a + 1)).choose (a + 1) = (m + (a + 1)).choose (a + 1) + (m + 1 + a).choose a := by
        rw [show m + 1 + (a + 1) = (m + 1 + a) + 1 by ring, Nat.choose_succ_succ,
          show m + (a + 1) = m + 1 + a by ring]; ring
      rw [this]; push_cast; ring

noncomputable def H (c : Fin 7 → ℤ → ℝ) (l : Fin 7 → ℤ) : ℝ :=
  ∑' y : Fin 7 → ℤ, (∏ i, c i (l i - y i)) * G y

lemma H_summable (c : Fin 7 → ℤ → ℝ) (hc : ∀ i z, z < 0 → c i z = 0) (l : Fin 7 → ℤ) :
    Summable (fun y : Fin 7 → ℤ => (∏ i, c i (l i - y i)) * G y) := by
  apply summable_of_finite_support
  apply (Set.finite_Icc (0 : Fin 7 → ℤ) l).subset
  intro y hy
  rw [Function.mem_support] at hy
  constructor
  · intro i
    by_contra h
    apply hy
    rw [G_neg i (by simpa using h), mul_zero]
  · intro i
    by_contra h
    apply hy
    rw [Finset.prod_eq_zero (mem_univ i) (hc i _ (sub_neg.mpr (not_le.mp h))), zero_mul]

lemma H_zero (c : Fin 7 → ℤ → ℝ) (l : Fin 7 → ℤ) {a b : Fin 7} (h : a ≠ b)
    (h1 : c a = c b) (h2 : l a = l b) : H c l = 0 := by
  have key : H c l = - H c l := by
    conv_lhs => unfold H
    rw [← Equiv.tsum_eq (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl ℤ))]
    unfold H
    rw [← tsum_neg]
    apply tsum_congr
    intro y
    have e1 : (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl ℤ)) y = y ∘ Equiv.swap a b := by
      funext i; simp [Equiv.arrowCongr]
    rw [e1, G_swap y h, mul_neg]
    congr 2
    rw [← Equiv.prod_comp (Equiv.swap a b)]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp, Equiv.swap_apply_self]
    by_cases ha : i = a
    · subst ha; rw [Equiv.swap_apply_left, h1, h2]
    · by_cases hb : i = b
      · subst hb; rw [Equiv.swap_apply_right, h1, h2]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  linarith

lemma H_rec (c : Fin 7 → ℤ → ℝ) (hc : ∀ i z, z < 0 → c i z = 0) (l : Fin 7 → ℤ) :
    H c l = ∑ a, H c (l - e a) +
      ∑ σ : Equiv.Perm (Fin 7), sg σ * ∏ i, c i (l i - ((σ i : ℕ) : ℤ)) := by
  have hs : ∀ a, HasSum (fun y : Fin 7 → ℤ => (∏ i, c i (l i - y i)) * G (y - e a)) (H c (l - e a)) := by
    intro a
    have := (H_summable c hc (l - e a)).hasSum
    rw [← (Equiv.subRight (e a)).hasSum_iff] at this
    change HasSum _ (H c (l - e a)) at this
    convert this using 1
    funext y
    simp only [Function.comp, Equiv.subRight_apply, Pi.sub_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1; ring
  have hd : ∀ σ : Equiv.Perm (Fin 7), HasSum (fun y : Fin 7 → ℤ => (∏ i, c i (l i - y i)) *
      (sg σ * if y = (fun i => ((σ i : ℕ) : ℤ)) then 1 else 0))
      (sg σ * ∏ i, c i (l i - ((σ i : ℕ) : ℤ))) := by
    intro σ
    have := hasSum_ite_eq (fun i => ((σ i : ℕ) : ℤ)) (sg σ * ∏ i, c i (l i - ((σ i : ℕ) : ℤ)))
    convert this using 1
    funext y
    by_cases hy : y = (fun i => ((σ i : ℕ) : ℤ))
    · subst hy; simp [mul_comm]
    · simp [hy]
  have := (hasSum_sum (s := univ) fun a _ => hs a).add (hasSum_sum (s := univ) fun σ _ => hd σ)
  rw [← this.tsum_eq]
  unfold H
  apply tsum_congr
  intro y
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← G_rec]

noncomputable def cc (i : Fin 7) : ℤ → ℝ := C (6 - (i : ℕ))

lemma cc_neg (i : Fin 7) (z : ℤ) (h : z < 0) : cc i z = 0 := C_neg _ _ h

noncomputable def F (k : Fin 7 → ℤ) : ℝ := H cc (fun i => k i + ((i : ℕ) : ℤ))

lemma F_bd (k : Fin 7 → ℤ) (a b : Fin 7) (hab : (b : ℕ) = a + 1) (h : k b = k a - 1) :
    F k = F (k - e a) := by
  have hne : a ≠ b := by rintro rfl; omega
  rw [← sub_eq_zero]
  have := H_zero (Function.update cc a (cc b)) (fun i => k i + ((i : ℕ) : ℤ)) hne
    (by rw [Function.update_self, Function.update_of_ne hne.symm]) (by simp only [h, hab]; push_cast; ring)
  rw [← this]
  unfold F H
  rw [← (H_summable cc cc_neg _).tsum_sub (H_summable cc cc_neg _)]
  apply tsum_congr
  intro y
  rw [← sub_mul]
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase univ (fun i => cc i ((k - e a) i + ((i : ℕ) : ℤ) - y i)) (mem_univ a),
    ← Finset.mul_prod_erase univ (fun i => Function.update cc a (cc b) i (k i + ((i : ℕ) : ℤ) - y i)) (mem_univ a)]
  have e1 : ∏ x ∈ univ.erase a, cc x ((k - e a) x + ((x : ℕ) : ℤ) - y x) =
      ∏ x ∈ univ.erase a, cc x (k x + ((x : ℕ) : ℤ) - y x) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [e_ne (Finset.ne_of_mem_erase hi)]
  have e2 : ∏ x ∈ univ.erase a, Function.update cc a (cc b) x (k x + ((x : ℕ) : ℤ) - y x) =
      ∏ x ∈ univ.erase a, cc x (k x + ((x : ℕ) : ℤ) - y x) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e1, e2, ← sub_mul, Function.update_self]
  congr 1
  have hb := b.2
  have e3 : 6 - (a : ℕ) = (6 - (b : ℕ)) + 1 := by omega
  unfold cc
  rw [e3, ← C_diff (6 - (b : ℕ)) (k a + ((a : ℕ) : ℤ) - y a)]
  simp only [Pi.sub_apply, e_same]
  congr 2; ring

lemma F_neg (k : Fin 7 → ℤ) (h : k 0 < 0) : F k = 0 := by
  unfold F H
  rw [← tsum_zero (α := ℝ) (β := Fin 7 → ℤ)]
  apply tsum_congr
  intro y
  by_cases hy : y 0 < 0
  · rw [G_neg 0 hy, mul_zero]
  · rw [Finset.prod_eq_zero (mem_univ (0 : Fin 7)), zero_mul]
    apply cc_neg
    simp; omega

/-- lowering a whole block. -/
lemma F_block (k : Fin 7 → ℤ) (i : Fin 7) (d : ℕ) (hd : d ≤ i)
    (h : ∀ j : Fin 7, (i : ℕ) - d ≤ j → j ≤ i → k j = k i) :
    F (k - e i) = F (fun j => k j - if (i : ℕ) - d ≤ j ∧ j ≤ i then 1 else 0) := by
  induction d with
  | zero =>
    congr 1
    funext j
    simp only [Pi.sub_apply]
    by_cases hj : j = i
    · subst hj; simp [e_same]
    · rw [e_ne hj, if_neg]; intro hh; apply hj; apply Fin.ext; have := hh.1; have := Fin.le_def.mp hh.2; omega
  | succ d ih =>
    rw [ih (by omega) (fun j h1 h2 => h j (by omega) h2)]
    have hi := i.2
    let a : Fin 7 := ⟨i - (d + 1), by omega⟩
    let b : Fin 7 := ⟨i - d, by omega⟩
    have hb : k b = k i := h b (by simp [b]; omega) (Fin.le_def.mpr (by simp [b]))
    have ha : k a = k i := h a (by simp [a]) (Fin.le_def.mpr (by simp [a]))
    rw [F_bd _ a b (by simp only [a, b]; omega)]
    · congr 1
      funext j
      simp only [Pi.sub_apply]
      by_cases hj : j = a
      · subst hj
        rw [e_same, if_neg, if_pos]
        · ring
        · exact ⟨le_refl _, Fin.le_def.mpr (by simp [a])⟩
        · intro hh; have := hh.1; simp only [a] at this; omega
      · rw [e_ne hj, sub_zero]
        congr 1
        apply if_congr _ rfl rfl
        have : (j : ℕ) ≠ i - (d + 1) := fun hh => hj (Fin.ext hh)
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    · rw [if_pos, if_neg, hb, ha]
      · ring
      · intro hh; have := hh.1; simp only [a] at this; omega
      · exact ⟨le_refl _, Fin.le_def.mpr (by simp [b])⟩

lemma perm_le_id (σ : Equiv.Perm (Fin 7)) (h : ∀ i, σ i ≤ i) : σ = 1 := by
  apply Equiv.ext
  have key : ∀ n : ℕ, ∀ i : Fin 7, (i : ℕ) = n → σ i = i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_contra hne
      have hlt : σ i < i := lt_of_le_of_ne (h i) hne
      have := ih (σ i) (by rw [← hi]; exact hlt) (σ i) rfl
      exact hne (σ.injective this)
  exact fun i => key _ i rfl

lemma F_rec (k : Fin 7 → ℤ) (h0 : ∀ i, 0 ≤ k i) (hm : ∀ i, k i ≤ k 6) (hk : k ≠ 0) :
    F k = ∑ a, F (k - e a) := by
  have h6 : 0 < k 6 := by
    by_contra h
    apply hk
    funext i
    have := h0 i; have := hm i
    simp only [Pi.zero_apply]; omega
  unfold F
  rw [H_rec cc cc_neg]
  rw [Finset.sum_eq_zero (s := (univ : Finset (Equiv.Perm (Fin 7)))), add_zero]
  · apply Finset.sum_congr rfl
    intro a _
    congr 1
    funext i
    simp only [Pi.sub_apply]; ring
  · intro σ _
    rw [Finset.prod_eq_zero (mem_univ (6 : Fin 7)), mul_zero]
    have := (σ 6).2
    have e : ((6 : Fin 7) : ℕ) = 6 := rfl
    simp only [cc, C, e, Nat.sub_self]
    rw [if_neg]; push_cast; omega

lemma F_zero : F 0 = 1 := by
  have h1 : ∀ a : Fin 7, F (0 - e a) = 0 := by
    intro a
    rw [F_block 0 a a le_rfl (fun _ _ _ => rfl)]
    apply F_neg
    simp
  unfold F at h1 ⊢
  rw [H_rec cc cc_neg]
  rw [Finset.sum_eq_zero (s := (univ : Finset (Fin 7))), zero_add]
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
    · have : ∀ i : Fin 7, cc i 0 = 1 := by
        intro i; unfold cc
        cases (6 - (i : ℕ)) <;> simp [C]
      simp [sg, this]
    · intro σ _ hσ
      have : ∃ i, i < σ i := by
        by_contra hh
        push Not at hh
        exact hσ (perm_le_id σ hh)
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (mem_univ i), mul_zero]
      apply cc_neg
      have := Fin.lt_def.mp hi
      simp only [Pi.zero_apply]; omega
    · simp
  · intro a _
    rw [← h1 a]
    congr 1
    funext i
    simp only [Pi.sub_apply]; ring

/-! combinatorics -/
open OMA.S_oeis_a227604_asymptotic

def K {n : ℕ} (v : Fin n → ℕ) (i : Fin 7) : ℤ := ∑ j, if 7 ≤ v j + i then 1 else 0

lemma K_nonneg {n : ℕ} (v : Fin n → ℕ) (i : Fin 7) : 0 ≤ K v i :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> simp

lemma K_mono {n : ℕ} (v : Fin n → ℕ) {i i' : Fin 7} (h : i ≤ i') : K v i ≤ K v i' := by
  apply Finset.sum_le_sum
  intro j _
  have := Fin.le_def.mp h
  split_ifs <;> omega

def W {n : ℕ} (v : Fin n → ℕ) (i : Fin 7) (u : Fin n → ℕ) : Prop :=
  ∃ j, 7 ≤ v j + i ∧ (∀ j' < j, v j' + i < 7) ∧ u = Function.update v j (6 - i)

lemma W_exists {n : ℕ} (v : Fin n → ℕ) (i : Fin 7) (h : 0 < K v i) : ∃ u, W v i u := by
  have h1 : (univ.filter fun j => 7 ≤ v j + i).Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hh
    have : K v i = 0 := Finset.sum_eq_zero fun j hj => by rw [if_neg (hh hj)]
    omega
  refine ⟨_, (univ.filter fun j => 7 ≤ v j + i).min' h1, ?_, ?_, rfl⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h1)).2
  · intro j' hj'
    by_contra hh
    have := Finset.min'_le (univ.filter fun j => 7 ≤ v j + i) j' (by simp; omega)
    exact absurd hj' (not_lt.mpr this)

lemma W_pos {n : ℕ} {v u : Fin n → ℕ} {i : Fin 7} (h : W v i u) : 0 < K v i := by
  obtain ⟨j, h1, -, -⟩ := h
  have := Finset.single_le_sum (f := fun j => if 7 ≤ v j + i then (1 : ℤ) else 0)
    (fun j _ => by split_ifs <;> simp) (mem_univ j)
  simp only [h1, if_true] at this
  exact this

lemma W_step {n : ℕ} {v u : Fin n → ℕ} {i : Fin 7} (h : W v i u) : Step v u := by
  obtain ⟨j, h1, -, rfl⟩ := h
  refine ⟨j, ?_, fun j' hj' => Function.update_of_ne hj' _ _⟩
  rw [Function.update_self]; omega

lemma W_mono {n : ℕ} {v u : Fin n → ℕ} {i : Fin 7} (hv : Monotone v) (h : W v i u) : Monotone u := by
  obtain ⟨j, h1, h2, rfl⟩ := h
  intro x y hxy
  have h3 := hv hxy
  by_cases hx : x = j
  · by_cases hy : y = j
    · subst hx; subst hy; simp
    · subst hx; rw [Function.update_self, Function.update_of_ne hy]; omega
  · by_cases hy : y = j
    · subst hy; rw [Function.update_self, Function.update_of_ne hx]
      have := h2 x (lt_of_le_of_ne hxy hx); omega
    · rw [Function.update_of_ne hx, Function.update_of_ne hy]; exact h3

lemma W_le {n : ℕ} {v u : Fin n → ℕ} {i : Fin 7} (h : W v i u) (j : Fin n) : u j ≤ v j := by
  obtain ⟨j', h1, h2⟩ := W_step h
  by_cases hj : j = j'
  · subst hj; exact h1.le
  · exact (h2 j hj).le

lemma W_sum {n : ℕ} {v u : Fin n → ℕ} {i : Fin 7} (h : W v i u) : ∑ j, u j < ∑ j, v j := by
  obtain ⟨j', h1, _⟩ := W_step h
  exact Finset.sum_lt_sum (fun j _ => W_le h j) ⟨j', mem_univ _, h1⟩

lemma W_inj {n : ℕ} {v u : Fin n → ℕ} {i i' : Fin 7} (h : W v i u) (h' : W v i' u) : i = i' := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨j', h1', h2', h3'⟩ := h'
  have e1 : u j = 6 - i := by rw [h3, Function.update_self]
  have e2 : u j' = 6 - i' := by rw [h3', Function.update_self]
  have hj : j = j' := by
    by_contra hne
    have : u j = v j := by rw [h3', Function.update_of_ne hne]
    omega
  subst hj
  apply Fin.ext
  have := i.2; have := i'.2; omega

lemma W_of_step {n : ℕ} {v u : Fin n → ℕ} (hv7 : ∀ j, v j ≤ 7) (hu : Monotone u)
    (h : Step v u) : ∃ i, W v i u := by
  obtain ⟨j, h1, h2⟩ := h
  have := hv7 j
  refine ⟨⟨6 - u j, by omega⟩, j, by simp only; omega, ?_, ?_⟩
  · intro j' hj'
    have h3 := hu hj'.le
    rw [h2 j' hj'.ne] at h3
    simp only; omega
  · funext x
    by_cases hx : x = j
    · subst hx; rw [Function.update_self]; simp only; omega
    · rw [Function.update_of_ne hx, h2 x hx]

lemma W_F {n : ℕ} {v u : Fin n → ℕ} (hv7 : ∀ j, v j ≤ 7) (hv : Monotone v) {i : Fin 7}
    (h : W v i u) : F (K v - e i) = F (K u) := by
  obtain ⟨j, h1, h2, rfl⟩ := h
  have h7 := hv7 j
  have hi := i.2
  rw [F_block (K v) i (i - (7 - v j)) (by omega)]
  · congr 1
    funext x
    unfold K
    rw [← Finset.add_sum_erase univ _ (mem_univ j),
      ← Finset.add_sum_erase univ (fun j_1 => if 7 ≤ Function.update v j (6 - (i : ℕ)) j_1 + (x : ℕ) then (1 : ℤ) else 0) (mem_univ j)]
    have : ∑ y ∈ univ.erase j, (if 7 ≤ Function.update v j (6 - (i : ℕ)) y + (x : ℕ) then (1 : ℤ) else 0)
        = ∑ y ∈ univ.erase j, (if 7 ≤ v y + (x : ℕ) then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [this, Function.update_self]
    simp only [Fin.le_def]
    split_ifs <;> omega
  · intro x hx1 hx2
    have := Fin.le_def.mp hx2
    unfold K
    apply Finset.sum_congr rfl
    intro y _
    apply if_congr _ rfl rfl
    constructor
    · intro; omega
    · intro hy
      have hjy : j ≤ y := by
        by_contra hh
        have := h2 y (not_le.mp hh); omega
      have := hv hjy
      omega

lemma F_K_zero {n : ℕ} (v : Fin n → ℕ) (i : Fin 7) (h : ¬ 0 < K v i) : F (K v - e i) = 0 := by
  have h0 : ∀ j ≤ i, K v j = 0 := fun j hj => by
    have := K_mono v hj; have := K_nonneg v j; omega
  rw [F_block (K v) i i le_rfl (fun j _ hj => by rw [h0 j hj, h0 i le_rfl])]
  apply F_neg
  rw [h0 0 (Fin.zero_le _)]
  simp

def Good {n : ℕ} (v : Fin n → ℕ) (l : List (Fin n → ℕ)) : Prop :=
  l.head? = some v ∧ l.getLast? = some (fun _ => 0) ∧ (∀ u ∈ l, Monotone u) ∧ l.IsChain Step

lemma count {n : ℕ} (s : ℕ) : ∀ v : Fin n → ℕ, Monotone v → (∀ j, v j ≤ 7) → ∑ j, v j = s →
    ∃ T : Finset (List (Fin n → ℕ)), (∀ l, l ∈ T ↔ Good v l) ∧ (T.card : ℝ) = F (K v) := by
  classical
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro v hv hv7 hs
  by_cases h0 : v = fun _ => 0
  · refine ⟨{[v]}, ?_, ?_⟩
    · intro l
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨rfl, by simp [h0], ?_, List.isChain_singleton _⟩
        intro u hu
        rw [List.mem_singleton] at hu
        rw [hu]; exact hv
      · rintro ⟨h1, -, -, h4⟩
        match l, h1, h4 with
        | [x], h1, _ => simpa using h1
        | x :: y :: r, h1, h4 =>
          exfalso
          have hx : x = v := by simpa using h1
          subst hx
          obtain ⟨j, hj, -⟩ := (List.isChain_cons_cons.mp h4).1
          rw [h0] at hj
          exact absurd hj (Nat.not_lt_zero _)
    · have : K v = 0 := by
        funext i
        unfold K
        rw [h0]
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]; have := i.2; show ¬ (7 ≤ 0 + (i : ℕ)); omega
      rw [this, F_zero]; simp
  · have hw : ∀ i, ∃ u, 0 < K v i → W v i u := by
      intro i
      by_cases h : 0 < K v i
      · obtain ⟨u, hu⟩ := W_exists v i h; exact ⟨u, fun _ => hu⟩
      · exact ⟨v, fun hh => absurd hh h⟩
    choose w hw using hw
    have hT : ∀ i, ∃ T : Finset (List (Fin n → ℕ)), 0 < K v i →
        (∀ l, l ∈ T ↔ Good (w i) l) ∧ (T.card : ℝ) = F (K (w i)) := by
      intro i
      by_cases h : 0 < K v i
      · have hWi := hw i h
        obtain ⟨T, hT⟩ := ih _ (by rw [← hs]; exact W_sum hWi) (w i) (W_mono hv hWi)
          (fun j => (W_le hWi j).trans (hv7 j)) rfl
        exact ⟨T, fun _ => hT⟩
      · exact ⟨∅, fun hh => absurd hh h⟩
    choose T hT using hT
    refine ⟨(univ.filter fun i => 0 < K v i).biUnion fun i => (T i).image (List.cons v), ?_, ?_⟩
    · intro l
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, l', hl', rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := ((hT i hi).1 l').mp hl'
        match l', h1, h2, h3, h4 with
        | x :: r, h1, h2, h3, h4 =>
          have hx : x = w i := by simpa using h1
          refine ⟨rfl, ?_, ?_, ?_⟩
          · rw [List.getLast?_cons_cons]; exact h2
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hv
            · exact h3 u hu
          · rw [List.isChain_cons_cons]
            exact ⟨by rw [hx]; exact W_step (hw i hi), h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        match l, h1, h2, h3, h4 with
        | [x], h1, h2, _, _ =>
          exfalso
          have hx : x = v := by simpa using h1
          have hx' : x = fun _ => 0 := by simpa using h2
          exact h0 (hx ▸ hx')
        | x :: y :: r, h1, h2, h3, h4 =>
          have hx : x = v := by simpa using h1
          subst hx
          rw [List.isChain_cons_cons] at h4
          obtain ⟨i, hi⟩ := W_of_step hv7 (h3 y (by simp)) h4.1
          have hpos := W_pos hi
          have hy : y = w i := by
            obtain ⟨j, a1, a2, a3⟩ := hi
            obtain ⟨j', b1, b2, b3⟩ := hw i hpos
            have : j = j' := by
              rcases lt_trichotomy j j' with hh | hh | hh
              · have := b2 j hh; omega
              · exact hh
              · have := a2 j' hh; omega
            rw [a3, b3, this]
          refine ⟨i, hpos, y :: r, ?_, rfl⟩
          rw [(hT i hpos).1]
          refine ⟨by rw [hy]; rfl, ?_, fun u hu => h3 u (List.mem_cons_of_mem _ hu), h4.2⟩
          rw [List.getLast?_cons_cons] at h2; exact h2
    · rw [Finset.card_biUnion]
      · push_cast
        rw [F_rec (K v) (K_nonneg v) (fun i => K_mono v (Fin.le_last i))]
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs with hi
          · rw [Finset.card_image_of_injective _ (List.cons_injective), (hT i hi).2, W_F hv7 hv (hw i hi)]
          · rw [F_K_zero v i hi]
        · intro hK
          apply h0
          funext j
          by_contra hj
          have h7 : (0 : ℤ) < K v 6 := by
            have := Finset.single_le_sum (f := fun j => if 7 ≤ v j + ((6 : Fin 7) : ℕ) then (1 : ℤ) else 0)
              (fun j _ => by split_ifs <;> simp) (mem_univ j)
            have e6 : ((6 : Fin 7) : ℕ) = 6 := rfl
            rw [if_pos (by omega)] at this
            exact this
          rw [congrFun hK 6] at h7
          exact lt_irrefl _ h7
      · intro i hi i' hi' hne
        rw [Finset.mem_coe, Finset.mem_filter] at hi hi'
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl hl'
        rw [Finset.mem_image] at hl hl'
        obtain ⟨l1, h1, rfl⟩ := hl
        obtain ⟨l2, h2, h3⟩ := hl'
        have : l2 = l1 := List.cons_injective h3
        subst this
        have g1 := (((hT i hi.2).1 _).mp h1).1
        have g2 := (((hT i' hi'.2).1 _).mp h2).1
        have : w i = w i' := by rw [g1] at g2; simpa using g2
        exact hne (W_inj (hw i hi.2) (this ▸ hw i' hi'.2))

theorem a_eq (n : ℕ) : (a n : ℝ) = F (fun _ => (n : ℤ)) := by
  obtain ⟨T, h1, h2⟩ := count _ (fun _ : Fin n => 7) monotone_const (fun _ => le_rfl) rfl
  have hK : K (fun _ : Fin n => 7) = fun _ => (n : ℤ) := by
    funext i; simp [K]
  rw [hK] at h2
  rw [← h2]
  unfold a
  congr 1
  have h3 : Nat.card {l // l ∈ T} = T.card := by simp
  rw [← h3]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun l => (h1 l).symm)

end OMA.P

namespace OMA.P
open Finset Filter Asymptotics Topology

/-! general lemmas -/

lemma pi_sum (n : ℕ) : ∀ f : Fin n → ℕ → ℝ, (∀ i, Summable (fun m => ‖f i m‖)) →
    Summable (fun μ : Fin n → ℕ => ‖∏ i, f i (μ i)‖) ∧
      ∑' μ : Fin n → ℕ, ∏ i, f i (μ i) = ∏ i, ∑' m, f i m := by
  induction n with
  | zero =>
    intro f _
    constructor
    · exact (hasSum_fintype _).summable
    · simp
  | succ n ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h3 := (hf 0).mul_norm h1
    have e1 : ∀ x : ℕ × (Fin n → ℕ), ∏ i, f i ((Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)) x i) =
        f 0 x.1 * ∏ i, f i.succ (x.2 i) := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv]
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).summable_iff]
      refine h3.congr fun x => ?_
      simp only [Function.comp, e1]
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
      simp only [e1]
      rw [← tsum_mul_tsum_of_summable_norm (hf 0) h1, h2, Fin.prod_univ_succ]

noncomputable def V (x : Fin 7 → ℝ) : ℝ := ∏ i, ∏ j ∈ Ioi i, (x j - x i)

lemma V_poly (x : Fin 7 → ℝ) (p : ℕ → Polynomial ℝ) (h1 : ∀ i, (p i).natDegree = i)
    (h2 : ∀ i, (p i).Monic) :
    V x = ∑ σ : Equiv.Perm (Fin 7), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (p (σ i : ℕ)).eval (x i) := by
  unfold V
  rw [← Matrix.det_vandermonde, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun i => p i)
    (fun i => h1 i) (fun i => h2 i), ← Matrix.det_transpose, Matrix.det_apply']
  rfl

lemma V_neg (z : Fin 7 → ℝ) : V (fun i => 6 - z i) = (∏ i : Fin 7, ∏ _j ∈ Ioi i, (-1 : ℝ)) * V z := by
  unfold V
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

lemma V_bound (x : Fin 7 → ℝ) (B : ℝ) (h : ∀ i j, |x j - x i| ≤ B) : |V x| ≤ B ^ 21 := by
  unfold V
  rw [Finset.abs_prod]
  have : B ^ 21 = ∏ i : Fin 7, B ^ (Ioi i).card := by
    rw [Finset.prod_pow_eq_pow_sum]; congr 1
  rw [this]
  apply Finset.prod_le_prod
  · intro i _; exact abs_nonneg _
  · intro i _
    rw [Finset.abs_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h i j)

lemma V0 : V (fun i => ((i : ℕ) : ℝ)) = 24883200 := by
  have : V (fun i => ((i : ℕ) : ℝ)) =
      ((∏ i : Fin 7, ∏ j ∈ Ioi i, (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) : ℤ) : ℝ) := by
    unfold V; push_cast; rfl
  rw [this]
  have h : (∏ i : Fin 7, ∏ j ∈ Ioi i, (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) : ℤ) = 24883200 := by
    decide +kernel
  rw [h]; norm_num

lemma desc_lim (A b : ℕ) (hA : 1 ≤ A) (k : ℕ) :
    Tendsto (fun n : ℕ => ((A * n + b).descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 ((A : ℝ) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Tendsto (fun n : ℕ => (A : ℝ) + ((b : ℝ) - k) / (n : ℝ)) atTop (𝓝 ((A : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at h1
    have h2 := h1.mul ih
    rw [pow_succ']
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hk : k ≤ A * n + b := by nlinarith
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk]
    have : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                             exact_mod_cast this
    push_cast
    field_simp
    ring

lemma B1 (L k : ℕ) : ∀ μ : Fin 7 → ℕ, ∑ i, μ i = k →
    7 ^ k * ∏ i, L.descFactorial (μ i) ≤ (7 * L + 6).descFactorial k := by
  induction k with
  | zero =>
    intro μ h
    have : ∀ i, μ i = 0 := fun i => (Finset.sum_eq_zero_iff.mp h) i (mem_univ i)
    simp [this]
  | succ k ih =>
    intro μ h
    obtain ⟨i, hi⟩ : ∃ i, k + 1 ≤ 7 * μ i := by
      by_contra hh
      have h0 : ∀ i, 7 * μ i < k + 1 := fun i => not_le.mp fun h' => hh ⟨i, h'⟩
      have := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 7))) ⟨0, mem_univ _⟩ (fun i _ => h0 i)
      rw [← Finset.mul_sum, h] at this
      simp at this
    obtain ⟨m, hm⟩ : ∃ m, μ i = m + 1 := ⟨μ i - 1, by omega⟩
    have hs : ∑ j, Function.update μ i m j = k := by
      rw [← Finset.add_sum_erase univ _ (mem_univ i)] at h ⊢
      rw [Function.update_self]
      have : ∑ x ∈ univ.erase i, Function.update μ i m x = ∑ x ∈ univ.erase i, μ x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      rw [this]; omega
    have h1 := ih _ hs
    have h2 : ∏ j, L.descFactorial (μ j) = (L - m) * ∏ j, L.descFactorial (Function.update μ i m j) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i),
        ← Finset.mul_prod_erase univ (fun j => L.descFactorial (Function.update μ i m j)) (mem_univ i)]
      have : ∏ x ∈ univ.erase i, L.descFactorial (Function.update μ i m x) =
          ∏ x ∈ univ.erase i, L.descFactorial (μ x) :=
        Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [this, Function.update_self, hm, Nat.descFactorial_succ, mul_assoc]
    rw [h2, Nat.descFactorial_succ]
    calc 7 ^ (k + 1) * ((L - m) * ∏ j, L.descFactorial (Function.update μ i m j))
        = (7 * (L - m)) * (7 ^ k * ∏ j, L.descFactorial (Function.update μ i m j)) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) h1

lemma B2 (A k : ℕ) (hk : k ≤ A) (b : ℕ) :
    (A + b).descFactorial k ≤ (1 + k) ^ b * A.descFactorial k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := Nat.succ_descFactorial (A + b) k
    obtain ⟨t, ht⟩ : ∃ t, A + b + 1 = t + 1 + k := ⟨A + b - k, by omega⟩
    have h2 : A + b + 1 - k = t + 1 := by omega
    rw [h2] at h1
    have h3 : (t + 1) * (A + b + 1).descFactorial k ≤ (t + 1) * ((1 + k) * (A + b).descFactorial k) := by
      rw [h1, ← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [ht]; nlinarith
    have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
    calc (A + (b + 1)).descFactorial k ≤ (1 + k) * (A + b).descFactorial k := h4
      _ ≤ (1 + k) * ((1 + k) ^ b * A.descFactorial k) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

noncomputable def Q (n : ℕ) (μ : Fin 7 → ℕ) : ℝ :=
  (∏ i : Fin 7, ((n + (i : ℕ)).descFactorial (μ i) : ℝ)) / ((7 * n).descFactorial (∑ i, μ i) : ℝ)

lemma Q_nonneg (n : ℕ) (μ : Fin 7 → ℕ) : 0 ≤ Q n μ := by unfold Q; positivity

lemma Q_lim (μ : Fin 7 → ℕ) : Tendsto (fun n => Q n μ) atTop (𝓝 ((1 / 7 : ℝ) ^ (∑ i, μ i))) := by
  have h1 : Tendsto (fun n : ℕ => ∏ i : Fin 7, (((1 * n + (i : ℕ)).descFactorial (μ i) : ℝ) / (n : ℝ) ^ (μ i)))
      atTop (𝓝 (∏ i : Fin 7, (((1 : ℕ) : ℝ) ^ (μ i)))) :=
    tendsto_finset_prod _ fun i _ => desc_lim 1 i le_rfl (μ i)
  have h2 := desc_lim 7 0 (by norm_num) (∑ i, μ i)
  have h3 := h1.div h2 (by positivity)
  have e1 : (∏ i : Fin 7, (((1 : ℕ) : ℝ) ^ (μ i))) / (((7 : ℕ) : ℝ) ^ (∑ i, μ i)) = (1 / 7 : ℝ) ^ (∑ i, μ i) := by
    simp
  rw [e1] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Pi.div_apply]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, div_div_div_cancel_right₀ (pow_ne_zero _ hn')]
  simp only [one_mul, add_zero]
  rfl

lemma Q_bound (n : ℕ) (μ : Fin 7 → ℕ) :
    Q n μ ≤ (1 + ((∑ i, μ i : ℕ) : ℝ)) ^ 48 * (1 / 7) ^ (∑ i, μ i) := by
  set k := ∑ i, μ i with hk
  by_cases h : k ≤ 7 * n
  · have h1 := B1 (n + 6) k μ hk.symm
    have h2 := B2 (7 * n) k h 48
    have h3 : ∏ i : Fin 7, (n + (i : ℕ)).descFactorial (μ i) ≤ ∏ i, (n + 6).descFactorial (μ i) :=
      Finset.prod_le_prod' fun i _ => Nat.descFactorial_le _ (by have := i.2; omega)
    have h4 : 7 ^ k * ∏ i : Fin 7, (n + (i : ℕ)).descFactorial (μ i) ≤ (1 + k) ^ 48 * (7 * n).descFactorial k :=
      (Nat.mul_le_mul_left _ h3).trans (h1.trans (by rw [show 7 * (n + 6) + 6 = 7 * n + 48 by ring]; exact h2))
    have h5 : (0 : ℝ) < ((7 * n).descFactorial k : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 => absurd (Nat.descFactorial_eq_zero_iff_lt.mp h0) (not_lt.mpr h))
    unfold Q
    rw [← hk, div_le_iff₀ h5]
    have h6 : (7 : ℝ) ^ k * ∏ i : Fin 7, ((n + (i : ℕ)).descFactorial (μ i) : ℝ) ≤
        (1 + (k : ℝ)) ^ 48 * ((7 * n).descFactorial k : ℝ) := by exact_mod_cast h4
    have h7 : (0 : ℝ) < 7 ^ k := by positivity
    rw [one_div, inv_pow]
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h7]
    linarith
  · unfold Q
    rw [← hk, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h)]
    simp only [Nat.cast_zero, div_zero]
    positivity

/-- one dimensional weights -/
noncomputable def CN : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | a + 1, m => ((m + a).choose a : ℝ)

lemma CN_nonneg (a m : ℕ) : 0 ≤ CN a m := by
  cases a with
  | zero => simp only [CN]; split_ifs <;> norm_num
  | succ a => unfold CN; positivity

lemma CN_bound (a m B : ℕ) (ha : a ≤ 6) (hB : m + 7 ≤ B) : CN a m ≤ (B : ℝ) ^ 6 := by
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  cases a with
  | zero =>
    have : (1 : ℝ) ≤ (B : ℝ) ^ 6 := one_le_pow₀ h1
    simp only [CN]; split_ifs <;> linarith
  | succ a =>
    unfold CN
    have h2 : (m + a).choose a ≤ B ^ a :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    calc ((m + a).choose a : ℝ) ≤ (B : ℝ) ^ a := by exact_mod_cast h2
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

lemma oneD (a j : ℕ) : HasSum (fun m : ℕ => CN a m * (1 / 7) ^ m *
    (ascPochhammer ℝ j).eval ((m : ℝ) + a)) ((ascPochhammer ℝ j).eval (a : ℝ) * (7 / 6) ^ (a + j)) := by
  cases a with
  | zero =>
    have : (ascPochhammer ℝ j).eval ((0 : ℕ) : ℝ) * (7 / 6) ^ (0 + j) =
        (fun m : ℕ => CN 0 m * (1 / 7 : ℝ) ^ m * (ascPochhammer ℝ j).eval ((m : ℝ) + ((0 : ℕ) : ℝ))) 0 := by
      simp only [CN, Nat.cast_zero, add_zero, if_true, pow_zero, one_mul, zero_add, ascPochhammer_eval_zero]
      by_cases h : j = 0 <;> simp [h]
    rw [this]
    apply hasSum_single
    intro m hm
    simp [CN, hm]
  | succ a =>
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (a + j) (r := 1 / 7) (by norm_num)).mul_left
      ((ascPochhammer ℝ j).eval ((a + 1 : ℕ) : ℝ))
    have e2 : (1 : ℝ) / (1 - 1 / 7) ^ (a + j + 1) = (7 / 6) ^ (a + 1 + j) := by
      rw [show a + 1 + j = a + j + 1 by ring, one_div, ← inv_pow]; norm_num
    rw [e2] at h
    refine (congrArg (fun g : ℕ → ℝ => HasSum g _) (funext fun m => ?_)).mpr h
    have key : (m + a).choose a * (m + a + 1).ascFactorial j =
        (a + 1).ascFactorial j * (m + (a + j)).choose (a + j) := by
      have c1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ m + a by omega)
      have c2 := Nat.choose_mul_factorial_mul_factorial (show a + j ≤ m + (a + j) by omega)
      have c3 := Nat.factorial_mul_ascFactorial (m + a) j
      have c4 := Nat.factorial_mul_ascFactorial a j
      rw [show m + a - a = m by omega] at c1
      rw [show m + (a + j) - (a + j) = m by omega] at c2
      have hp : 0 < a.factorial * m.factorial := Nat.mul_pos a.factorial_pos m.factorial_pos
      apply Nat.eq_of_mul_eq_mul_left hp
      calc a.factorial * m.factorial * ((m + a).choose a * (m + a + 1).ascFactorial j)
          = ((m + a).choose a * a.factorial * m.factorial) * (m + a + 1).ascFactorial j := by ring
        _ = (m + (a + j)).factorial := by rw [c1, c3, add_assoc]
        _ = _ := by rw [← c2, ← c4]; ring
    have p1 : (ascPochhammer ℝ j).eval ((m : ℝ) + ((a + 1 : ℕ) : ℝ)) = ((m + a + 1).ascFactorial j : ℝ) := by
      rw [← ascPochhammer_nat_eq_ascFactorial, ascPochhammer_eval_cast]; congr 1; push_cast; ring
    have p2 : (ascPochhammer ℝ j).eval ((a + 1 : ℕ) : ℝ) = ((a + 1).ascFactorial j : ℝ) := by
      rw [← ascPochhammer_nat_eq_ascFactorial, ascPochhammer_eval_cast]
    rw [p1, p2]
    have key' : ((m + a).choose a : ℝ) * ((m + a + 1).ascFactorial j : ℝ) =
        ((a + 1).ascFactorial j : ℝ) * ((m + (a + j)).choose (a + j) : ℝ) := by exact_mod_cast key
    simp only [CN]
    linear_combination (1 / 7 : ℝ) ^ m * key'

lemma asc_nonneg (j N : ℕ) (x : ℝ) (h : x = (N : ℝ)) : 0 ≤ (ascPochhammer ℝ j).eval x := by
  rw [h, ← ascPochhammer_eval_cast]; positivity

lemma sum_rev : ∑ i : Fin 7, (6 - (i : ℕ)) = 21 := by decide
lemma sum_id : ∑ i : Fin 7, (i : ℕ) = 21 := by decide

/-- weights product -/
noncomputable def P (μ : Fin 7 → ℕ) : ℝ := ∏ i : Fin 7, CN (6 - (i : ℕ)) (μ i)

lemma P_nonneg (μ : Fin 7 → ℕ) : 0 ≤ P μ := Finset.prod_nonneg fun _ _ => CN_nonneg _ _

lemma limit_sum : ∑' μ : Fin 7 → ℕ, P μ * (1 / 7) ^ (∑ i, μ i) * V (fun i => ((i : ℕ) : ℝ) - μ i) =
    24883200 * (7 / 6) ^ 42 := by
  have e1 : ∀ μ : Fin 7 → ℕ, V (fun i => ((i : ℕ) : ℝ) - μ i) =
      (∏ i : Fin 7, ∏ _j ∈ Ioi i, (-1 : ℝ)) * V (fun i => (μ i : ℝ) + ((6 - (i : ℕ) : ℕ) : ℝ)) := by
    intro μ
    rw [← V_neg]
    congr 1
    funext i
    rw [Nat.cast_sub (by have := i.2; omega)]; push_cast; ring
  have e0 := e1 (fun _ => 0)
  simp only [Nat.cast_zero, sub_zero, zero_add] at e0
  rw [V0] at e0
  set s := (∏ i : Fin 7, ∏ _j ∈ Ioi i, (-1 : ℝ))
  rw [e0]
  let p : ℕ → Polynomial ℝ := fun j => ascPochhammer ℝ j
  have hV := fun x => V_poly x p (fun i => ascPochhammer_natDegree ℝ i) (fun i => monic_ascPochhammer ℝ i)
  let f : Equiv.Perm (Fin 7) → Fin 7 → ℕ → ℝ := fun σ i m =>
    CN (6 - (i : ℕ)) m * (1 / 7) ^ m * (p (σ i : ℕ)).eval ((m : ℝ) + ((6 - (i : ℕ) : ℕ) : ℝ))
  have hf : ∀ σ i, Summable (fun m => ‖f σ i m‖) := by
    intro σ i
    refine (oneD (6 - (i : ℕ)) (σ i)).summable.congr fun m => ?_
    rw [Real.norm_of_nonneg]
    exact mul_nonneg (mul_nonneg (CN_nonneg _ _) (by positivity))
      (asc_nonneg _ (m + (6 - (i : ℕ))) _ (by push_cast; ring))
  have h2 : ∀ μ : Fin 7 → ℕ, P μ * (1 / 7) ^ (∑ i, μ i) * V (fun i => ((i : ℕ) : ℝ) - μ i) =
      ∑ σ : Equiv.Perm (Fin 7), s * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f σ i (μ i) := by
    intro μ
    rw [e1, hV, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [f, P, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  simp only [h2]
  rw [Summable.tsum_finsetSum]
  · rw [hV, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [tsum_mul_left, (pi_sum 7 (f σ) (hf σ)).2]
    have : ∀ i, ∑' m, f σ i m = (p (σ i : ℕ)).eval ((6 - (i : ℕ) : ℕ) : ℝ) * (7 / 6) ^ ((6 - (i : ℕ)) + (σ i : ℕ)) :=
      fun i => (oneD (6 - (i : ℕ)) (σ i)).tsum_eq
    simp only [this]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_rev,
      Equiv.sum_comp σ (fun i => (i : ℕ)), sum_id]
    ring
  · intro σ _
    exact ((pi_sum 7 (f σ) (hf σ)).1.of_norm).mul_left _

lemma poly_geom : ∃ K : ℝ, ∀ k : ℕ, ((k : ℝ) + 7) ^ 111 * (1 / 7) ^ k ≤ K * (1 / 2) ^ k := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 111 (r := (2 / 7 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := h.bddAbove_range
  refine ⟨K * (7 / 2) ^ 7, fun k => ?_⟩
  have h1 := hK (Set.mem_range_self (k + 7))
  have e1 : ((k : ℝ) + 7) ^ 111 * (1 / 7) ^ k =
      ((((k + 7 : ℕ) : ℝ)) ^ 111 * (2 / 7) ^ (k + 7)) * ((7 / 2) ^ 7 * (1 / 2) ^ k) := by
    have : (1 / 7 : ℝ) ^ k = (2 / 7) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    rw [this, pow_add]; push_cast; ring
  rw [e1, mul_assoc K]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma main_lim : Tendsto (fun n : ℕ => ∑' μ : Fin 7 → ℕ, P μ * Q n μ * V (fun i => ((i : ℕ) : ℝ) - μ i))
    atTop (𝓝 (24883200 * (7 / 6) ^ 42)) := by
  rw [← limit_sum]
  obtain ⟨K, hK⟩ := poly_geom
  apply tendsto_tsum_of_dominated_convergence (bound := fun μ : Fin 7 → ℕ => K * ∏ i, (1 / 2 : ℝ) ^ (μ i))
  · apply Summable.mul_left
    refine (pi_sum 7 (fun _ m => (1 / 2 : ℝ) ^ m) (fun _ => ?_)).1.of_norm
    refine (summable_geometric_two).congr fun m => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  · intro μ
    exact ((Q_lim μ).const_mul _).mul_const _
  · refine Eventually.of_forall fun n μ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine le_trans ?_ (hK _)
    set k := ∑ i, μ i with hk
    have hle : ∀ i, μ i ≤ k := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hV : |V (fun i => ((i : ℕ) : ℝ) - μ i)| ≤ ((k : ℝ) + 7) ^ 21 := by
      apply V_bound
      intro i j
      have a1 : (μ i : ℝ) ≤ k := by exact_mod_cast hle i
      have a2 : (μ j : ℝ) ≤ k := by exact_mod_cast hle j
      have a3 : (0 : ℝ) ≤ μ i := by positivity
      have a4 : (0 : ℝ) ≤ μ j := by positivity
      have a5 : ((i : ℕ) : ℝ) ≤ 7 := by exact_mod_cast i.2.le
      have a6 : ((j : ℕ) : ℝ) ≤ 7 := by exact_mod_cast j.2.le
      have a7 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
      have a8 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hP : P μ ≤ ((k : ℝ) + 7) ^ 42 := by
      calc P μ ≤ ∏ _i : Fin 7, ((k : ℝ) + 7) ^ 6 := by
            apply Finset.prod_le_prod (fun i _ => CN_nonneg _ _)
            intro i _
            have := CN_bound (6 - (i : ℕ)) (μ i) (k + 7) (by omega) (by have := hle i; omega)
            push_cast at this; exact this
        _ = _ := by rw [Finset.prod_const, ← pow_mul]; simp
    have hQ : Q n μ ≤ ((k : ℝ) + 7) ^ 48 * (1 / 7) ^ k := by
      refine (Q_bound n μ).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P_nonneg μ), abs_of_nonneg (Q_nonneg n μ)]
    calc P μ * Q n μ * |V (fun i => ((i : ℕ) : ℝ) - μ i)|
        ≤ ((k : ℝ) + 7) ^ 42 * (((k : ℝ) + 7) ^ 48 * (1 / 7) ^ k) * ((k : ℝ) + 7) ^ 21 :=
          mul_le_mul (mul_le_mul hP hQ (Q_nonneg n μ) (by positivity)) hV (abs_nonneg _) (by positivity)
      _ = _ := by ring

noncomputable def T (n : ℕ) : ℝ := ((7 * n).factorial : ℝ) / ∏ i : Fin 7, ((n + (i : ℕ)).factorial : ℝ)

lemma T_equiv : T ~[atTop] fun n : ℕ =>
    (Real.sqrt (2 * ((7 * n : ℕ) : ℝ) * Real.pi) * (((7 * n : ℕ) : ℝ) / Real.exp 1) ^ (7 * n)) /
      ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7 * (n : ℝ) ^ 21) := by
  have S := Stirling.factorial_isEquivalent_stirling
  have h7 : Tendsto (fun n : ℕ => 7 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have h1 := S.comp_tendsto h7
  have h2 : (fun n : ℕ => ∏ i : Fin 7, ((n + (i : ℕ)).factorial : ℝ)) ~[atTop]
      fun n : ℕ => (n.factorial : ℝ) ^ 7 * (n : ℝ) ^ 21 := by
    apply isEquivalent_of_tendsto_one
    have h3 : Tendsto (fun n : ℕ => ∏ i : Fin 7, (((1 * n + (i : ℕ)).descFactorial i : ℝ) / (n : ℝ) ^ (i : ℕ)))
        atTop (𝓝 (∏ i : Fin 7, (((1 : ℕ) : ℝ) ^ (i : ℕ)))) :=
      tendsto_finset_prod _ fun i _ => desc_lim 1 i le_rfl i
    simp only [Nat.cast_one, one_pow, Finset.prod_const_one] at h3
    refine h3.congr fun n => ?_
    have h4 : ∏ i : Fin 7, ((n + (i : ℕ)).factorial : ℝ) =
        (n.factorial : ℝ) ^ 7 * ∏ i : Fin 7, ((1 * n + (i : ℕ)).descFactorial i : ℝ) := by
      have : (n.factorial : ℝ) ^ 7 = ∏ _i : Fin 7, (n.factorial : ℝ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have := Nat.factorial_mul_descFactorial (show (i : ℕ) ≤ n + i by omega)
      rw [Nat.add_sub_cancel] at this
      rw [one_mul, ← this]; push_cast; ring
    simp only [Pi.div_apply]
    rw [h4, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_id]
    have : (n.factorial : ℝ) ^ 7 ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ this]
  exact h1.div (h2.trans ((S.pow 7).mul IsEquivalent.refl))

lemma final_eq (n : ℕ) (hn : 0 < n) :
    (Real.sqrt (2 * ((7 * n : ℕ) : ℝ) * Real.pi) * (((7 * n : ℕ) : ℝ) / Real.exp 1) ^ (7 * n)) /
      ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7 * (n : ℝ) ^ 21) *
      (24883200 * (7 / 6) ^ 42) =
    2 ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) / (6 ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have e1 : (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) = 7 ^ (7 * n) * 7 ^ 42 * Real.sqrt 7 := by
    rw [show 7 * (n : ℝ) + 85 / 2 = ((7 * n : ℕ) : ℝ) + ((42 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  have e2 : Real.sqrt (2 * ((7 * n : ℕ) : ℝ) * Real.pi) = Real.sqrt 7 * Real.sqrt (2 * (n : ℝ) * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
  have e3 : (((7 * n : ℕ) : ℝ) / Real.exp 1) ^ (7 * n) = 7 ^ (7 * n) * (((n : ℝ) / Real.exp 1) ^ n) ^ 7 := by
    rw [← pow_mul, mul_comm n 7, ← mul_pow]; congr 1; push_cast; ring
  rw [e1, e2, e3]
  have hs : Real.sqrt (2 * (n : ℝ) * Real.pi) ^ 2 = 2 * n * Real.pi := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (2 * (n : ℝ) * Real.pi) := by positivity
  have hE : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  generalize Real.sqrt (2 * (n : ℝ) * Real.pi) = s at *
  generalize ((n : ℝ) / Real.exp 1) ^ n = E at *
  generalize (7 : ℝ) ^ (7 * n) = S at *
  generalize Real.sqrt 7 = q at *
  have e4 : (s * E) ^ 7 = s * (2 * n * Real.pi) ^ 3 * E ^ 7 := by rw [← hs]; ring
  rw [e4]
  field_simp
  ring

lemma M_shift (X s : Fin 7 → ℕ) (hs : ∑ i, s i = 21) (hX : 21 ≤ ∑ i, X i) :
    M (fun i => (X i : ℤ) - (s i : ℤ)) =
      ((∑ i, X i - 21).factorial : ℝ) / (∏ i, ((X i).factorial : ℝ)) * ∏ i, ((X i).descFactorial (s i) : ℝ) := by
  by_cases h : ∃ i, X i < s i
  · obtain ⟨i, hi⟩ := h
    have h0 : ∏ i, ((X i).descFactorial (s i) : ℝ) = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]; simp
    rw [M_neg i (by show (X i : ℤ) - (s i : ℤ) < 0; omega), h0, mul_zero]
  · have h' : ∀ i, s i ≤ X i := fun i => not_lt.mp fun hh => h ⟨i, hh⟩
    unfold M
    rw [if_pos (fun i => by have := h' i; show 0 ≤ (X i : ℤ) - (s i : ℤ); omega)]
    have e1 : (∑ i, ((X i : ℤ) - (s i : ℤ))).toNat = ∑ i, X i - 21 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hs]; omega
    have e2 : ∏ i, ((X i).factorial : ℝ) =
        (∏ i, ((((X i : ℤ) - (s i : ℤ)).toNat.factorial : ℕ) : ℝ)) * ∏ i, ((X i).descFactorial (s i) : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have : ((X i : ℤ) - (s i : ℤ)).toNat = X i - s i := by have := h' i; omega
      rw [this]; exact_mod_cast (Nat.factorial_mul_descFactorial (h' i)).symm
    have e3 : ∏ i, ((X i).descFactorial (s i) : ℝ) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have : (X i).descFactorial (s i) ≠ 0 := fun h0 =>
        absurd (Nat.descFactorial_eq_zero_iff_lt.mp h0) (not_lt.mpr (h' i))
      exact_mod_cast this
    have e4 : (∏ i, ((((X i : ℤ) - (s i : ℤ)).toNat.factorial : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
    rw [e1, e2]
    field_simp

lemma G_formula (X : Fin 7 → ℕ) (hX : 21 ≤ ∑ i, X i) :
    G (fun i => (X i : ℤ)) =
      ((∑ i, X i - 21).factorial : ℝ) / (∏ i, ((X i).factorial : ℝ)) * V (fun i => (X i : ℝ)) := by
  rw [V_poly _ (fun j => descPochhammer ℝ j) (fun i => descPochhammer_natDegree ℝ i)
    (fun i => monic_descPochhammer ℝ i), Finset.mul_sum]
  unfold G
  apply Finset.sum_congr rfl
  intro σ _
  rw [M_shift X (fun i => (σ i : ℕ)) (by rw [Equiv.sum_comp σ (fun i => (i : ℕ)), sum_id]) hX]
  simp only [descPochhammer_eval_eq_descFactorial, sg]
  ring

lemma G_small (X : Fin 7 → ℕ) (hX : ∑ i, X i < 21) : G (fun i => (X i : ℤ)) = 0 := by
  unfold G
  apply Finset.sum_eq_zero
  intro σ _
  have hs : ∑ i, (σ i : ℕ) = 21 := by rw [Equiv.sum_comp σ (fun i => (i : ℕ)), sum_id]
  obtain ⟨i, hi⟩ : ∃ i, X i < (σ i : ℕ) := by
    by_contra hh
    have h0 : ∀ i, (σ i : ℕ) ≤ X i := fun i => not_lt.mp fun h' => hh ⟨i, h'⟩
    have := Finset.sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => h0 i)
    omega
  rw [M_neg i (by show (X i : ℤ) - ((σ i : ℕ) : ℤ) < 0; omega), mul_zero]

lemma G_term (n : ℕ) (μ : Fin 7 → ℕ) :
    G (fun i => (n : ℤ) + ((i : ℕ) : ℤ) - (μ i : ℤ)) =
      T n * (Q n μ * V (fun i => ((i : ℕ) : ℝ) - μ i)) := by
  by_cases h : ∃ i : Fin 7, n + (i : ℕ) < μ i
  · obtain ⟨i, hi⟩ := h
    rw [G_neg i (by show (n : ℤ) + ((i : ℕ) : ℤ) - (μ i : ℤ) < 0; omega)]
    have : Q n μ = 0 := by
      unfold Q
      rw [Finset.prod_eq_zero (mem_univ i), zero_div]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]; simp
    rw [this]; simp
  · have h' : ∀ i : Fin 7, μ i ≤ n + (i : ℕ) := fun i => not_lt.mp fun hh => h ⟨i, hh⟩
    obtain ⟨X, hX⟩ : ∃ X : Fin 7 → ℕ, ∀ i, X i + μ i = n + (i : ℕ) :=
      ⟨fun i => n + (i : ℕ) - μ i, fun i => Nat.sub_add_cancel (h' i)⟩
    have e1 : (fun i : Fin 7 => (n : ℤ) + ((i : ℕ) : ℤ) - (μ i : ℤ)) = fun i => (X i : ℤ) := by
      funext i; have := hX i; omega
    have e2 : ∑ i, X i + ∑ i, μ i = 7 * n + 21 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hX i), Finset.sum_add_distrib, sum_id]
      simp
    rw [e1]
    by_cases hk : ∑ i, μ i ≤ 7 * n
    · rw [G_formula X (by omega)]
      have e3 : V (fun i => (X i : ℝ)) = V (fun i => ((i : ℕ) : ℝ) - μ i) := by
        have hr : ∀ i, (X i : ℝ) = n + ((i : ℕ) : ℝ) - μ i := fun i => by
          have : (X i : ℝ) + μ i = n + ((i : ℕ) : ℝ) := by exact_mod_cast hX i
          linarith
        unfold V
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        beta_reduce
        rw [hr i, hr j]; ring
      rw [e3, ← mul_assoc]
      congr 1
      have e4 : ∑ i, X i - 21 = 7 * n - ∑ i, μ i := by omega
      have e5 : ((7 * n).factorial : ℝ) = ((7 * n - ∑ i, μ i).factorial : ℝ) * ((7 * n).descFactorial (∑ i, μ i) : ℝ) := by
        exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
      have e6 : ∏ i : Fin 7, ((n + (i : ℕ)).factorial : ℝ) =
          (∏ i, ((X i).factorial : ℝ)) * ∏ i : Fin 7, ((n + (i : ℕ)).descFactorial (μ i) : ℝ) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have : X i = n + (i : ℕ) - μ i := by have := hX i; omega
        rw [this]; exact_mod_cast (Nat.factorial_mul_descFactorial (h' i)).symm
      have n1 : ((7 * n).descFactorial (∑ i, μ i) : ℝ) ≠ 0 := by
        have : (7 * n).descFactorial (∑ i, μ i) ≠ 0 := fun h0 =>
          absurd (Nat.descFactorial_eq_zero_iff_lt.mp h0) (not_lt.mpr hk)
        exact_mod_cast this
      have n2 : ∏ i : Fin 7, ((n + (i : ℕ)).descFactorial (μ i) : ℝ) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        have : (n + (i : ℕ)).descFactorial (μ i) ≠ 0 := fun h0 =>
          absurd (Nat.descFactorial_eq_zero_iff_lt.mp h0) (not_lt.mpr (h' i))
        exact_mod_cast this
      have n3 : ∏ i, ((X i).factorial : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
      unfold T Q
      rw [e4, e5, e6]
      field_simp
    · rw [G_small X (by omega)]
      have : Q n μ = 0 := by
        unfold Q
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hk)]; simp
      rw [this]; simp

lemma cc_eq (i : Fin 7) (m : ℕ) : cc i (m : ℤ) = CN (6 - (i : ℕ)) m := by
  unfold cc
  cases 6 - (i : ℕ) with
  | zero => simp [C, CN]
  | succ a => simp [C, CN]

lemma F_eq (n : ℕ) : F (fun _ => (n : ℤ)) =
    T n * ∑' μ : Fin 7 → ℕ, P μ * Q n μ * V (fun i => ((i : ℕ) : ℝ) - μ i) := by
  unfold F H
  rw [← (Equiv.subLeft (fun i : Fin 7 => (n : ℤ) + ((i : ℕ) : ℤ))).tsum_eq]
  let g : (Fin 7 → ℕ) → (Fin 7 → ℤ) := fun μ i => (μ i : ℤ)
  have hg : Function.Injective g := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    simpa [g] using this
  rw [← hg.tsum_eq]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro μ
    have e1 : (Equiv.subLeft (fun i : Fin 7 => (n : ℤ) + ((i : ℕ) : ℤ))) (g μ) =
        fun i : Fin 7 => (n : ℤ) + ((i : ℕ) : ℤ) - (μ i : ℤ) := rfl
    rw [e1, G_term]
    have e2 : ∏ i : Fin 7, cc i ((n : ℤ) + ((i : ℕ) : ℤ) - ((n : ℤ) + ((i : ℕ) : ℤ) - (μ i : ℤ))) = P μ := by
      unfold P
      apply Finset.prod_congr rfl
      intro i _
      rw [sub_sub_cancel, cc_eq]
    rw [e2]; ring
  · intro y hy
    rw [Function.mem_support] at hy
    have : ∀ i, 0 ≤ y i := by
      intro i
      by_contra hi
      apply hy
      rw [Finset.prod_eq_zero (mem_univ i), zero_mul]
      apply cc_neg
      simp only [Equiv.subLeft_apply, Pi.sub_apply]
      omega
    exact ⟨fun i => (y i).toNat, by funext i; simp [g, this i]⟩

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a227604_asymptotic.main := by
  have h1 : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ∑' μ : Fin 7 → ℕ, OMA.P.P μ * OMA.P.Q n μ * OMA.P.V (fun i => ((i : ℕ) : ℝ) - μ i))
      (Function.const ℕ (24883200 * (7 / 6) ^ 42 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto (by norm_num)).mpr OMA.P.main_lim
  have h2 := OMA.P.T_equiv.mul h1
  have h3 : (fun n : ℕ => (OMA.S_oeis_a227604_asymptotic.a n : ℝ)) = OMA.P.T * (fun n : ℕ =>
      ∑' μ : Fin 7 → ℕ, OMA.P.P μ * OMA.P.Q n μ * OMA.P.V (fun i => ((i : ℕ) : ℝ) - μ i)) := by
    funext n
    rw [OMA.P.a_eq, OMA.P.F_eq]; rfl
  rw [h3]
  refine h2.congr_right ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact OMA.P.final_eq n hn
