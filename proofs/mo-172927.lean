import OMAStatements.S_mo_172927
import Mathlib

-- Problem: mo-172927
-- Upstream: https://mathoverflow.net/questions/172927
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_172927
open OMA.S_mo_172927 Finset

lemma splitSum {j : ℕ} {s : Fin j → Finset ℕ} (hs : Successive s) (x : ℕ → ℝ) :
    ∑ i ∈ familyUnion s, x i = ∑ t, ∑ i ∈ s t, x i := by
  apply sum_biUnion
  intro t _ u _ h
  apply disjoint_left.mpr
  intro i hi hu
  rcases lt_or_gt_of_ne h with h | h
  · exact lt_irrefl i (hs t u h i hi i hu)
  · exact lt_irrefl i (hs u t h i hu i hi)

variable {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ}

lemma addTest (h : Norming s f) (x y : ℕ → ℝ) :
    f (x + y) = f x + f y := by
  induction h with
  | empty => simp
  | leaf => rfl
  | branch s f _ _ _ ih =>
    simp only [ih, sum_add_distrib, add_div]

lemma basic (h : Norming s f) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    f x ≤ ∑ i ∈ s, x i := by
  induction h with
  | empty => simp
  | leaf => simp
  | branch s f hs _ _ ih =>
    rw [splitSum hs]
    have h₁ := sum_le_sum (s := univ) (fun t _ => ih t)
    have h₂ : 0 ≤ ∑ t, ∑ i ∈ s t, x i :=
      sum_nonneg fun _ _ => sum_nonneg fun i _ => hx i
    linarith

def Bound (x : ℕ → ℝ) (a e : ℝ) : Prop :=
  ∀ s f, Norming s f → f x ≤ a * (∑ i ∈ s, x i) + e

lemma combine {x y : ℕ → ℝ} {a e r : ℝ} {B : ℕ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (xz : ∀ i, B ≤ i → x i = 0) (yz : ∀ i, i < B → y i = 0)
    (ha : 0 ≤ a) (hr : 0 < r)
    (mass : ∀ t : Finset ℕ, ∑ i ∈ t, y i ≤ e)
    (bx : Bound x (a / 2) e) (by' : Bound y a (r / (B + 1))) :
    Bound (x + y) (a / 2) (e + r) := by
  intro t g hg
  rw [addTest hg]
  simp only [Pi.add_apply, sum_add_distrib]
  have ny := mul_nonneg (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ ∑ i ∈ t, y i from sum_nonneg fun i _ => hy i)
  by_cases z : ∀ i ∈ t, B ≤ i
  · have zx := basic hg hx
    rw [sum_eq_zero (fun i hi => xz i (z i hi))] at zx ⊢
    linarith [basic hg hy, mass t]
  have old := bx t g hg
  suffices g y ≤ a / 2 * (∑ i ∈ t, y i) + r by linarith
  cases hg with
  | empty => simp [hr.le]
  | leaf i =>
    have hi : i < B := by simpa using z
    simp [yz i hi, hr.le]
  | @branch j s f hs had hf =>
    push Not at z
    obtain ⟨i, hi, hlt⟩ := z
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hi
    have hj : (j : ℝ) ≤ B + 1 := by
      exact_mod_cast (show j ≤ B + 1 by have := had u i hu; omega)
    have hsum := sum_le_sum (s := univ) (fun t _ => by' _ _ (hf t))
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hdiv : (j : ℝ) * (r / (B + 1)) ≤ r := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [splitSum hs]
    linarith

def Build (n : ℕ → ℕ) (L : ℕ) (M a e : ℝ) : Prop :=
  ∃ (x : ℕ → ℝ) (B : ℕ), L ≤ B ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, i < L → x i = 0) ∧ (∀ i, B ≤ i → x i = 0) ∧
    (∀ t : Finset ℕ, ∑ i ∈ t, x i ≤ M) ∧
    M ≤ (∑ k ∈ range B, x (n k)) ∧ Bound x a e

lemma construct (n : ℕ → ℕ) (hn : StrictMono n) (d : ℕ) :
    ∀ (L : ℕ) (M e : ℝ), 0 < M → 0 < e → Build n L M ((1/2)^d) e := by
  induction d with
  | zero =>
    intro L M e hM he
    let x := fun i => if i = n L then M else (0 : ℝ)
    have hx : ∀ i, 0 ≤ x i := by intro i; unfold x; split <;> positivity
    have hl : L ≤ n L := hn.id_le L
    refine ⟨x, n L + 1, by omega, hx, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp [x, show i ≠ n L by omega]
    · intro i hi
      simp [x, show i ≠ n L by omega]
    · intro t
      simp [x]
      split <;> first | exact le_rfl | exact hM.le
    · exact le_trans (by simp [x] : M ≤ x (n L))
        (single_le_sum (f := fun k => x (n k)) (fun k _ => hx _)
          (mem_range.mpr (by omega : L < n L + 1)))
    · intro t g hg
      simpa using (basic hg hx).trans (le_add_of_nonneg_right he.le)
  | succ d ih =>
    intro L M e hM he
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / e)
    have hk : (0 : ℝ) < K := lt_trans (by positivity) hK
    let b := M / K
    let r := e / 2 / K
    have hb : 0 < b := by unfold b; positivity
    have hr : 0 < r := by unfold r; positivity
    let a : ℝ := (1/2)^d
    have ha : 0 ≤ a := by unfold a; positivity
    have many (m : ℕ) : Build n L (m * b) (a / 2) (b + m * r) := by
      induction m with
      | zero =>
        refine ⟨0, L, le_rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl,
          by simp, by simp, ?_⟩
        intro t g hg
        have h := basic hg (x := 0) (fun _ => le_rfl)
        simp only [Pi.zero_apply, sum_const_zero] at h
        simpa using h.trans hb.le
      | succ m hm =>
        obtain ⟨x, B, hB, hx, xl, xz, mx, px, bx⟩ := hm
        obtain ⟨y, D, hD, hy, yz, yd, my, py, by'⟩ :=
          ih B b (r / (B + 1)) hb (by positivity)
        refine ⟨x + y, D, hB.trans hD, fun i => add_nonneg (hx i) (hy i),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp [xl i hi, yz i (hi.trans_le hB)]
        · intro i hi
          simp [xz i (hD.trans hi), yd i hi]
        · intro t
          simp only [Pi.add_apply, sum_add_distrib, Nat.cast_succ]
          linarith [mx t, my t]
        · have p := px.trans (sum_le_sum_of_subset_of_nonneg
            (range_mono hD) (fun i _ _ => hx (n i)))
          simp only [Pi.add_apply, sum_add_distrib, Nat.cast_succ]
          linarith
        · rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
          exact combine hx hy xz yz ha hr
            (fun t => (my t).trans (le_add_of_nonneg_right (by positivity))) bx by'
    have hkb : K * b = M := mul_div_cancel₀ _ hk.ne'
    have hkr : K * r = e / 2 := mul_div_cancel₀ _ hk.ne'
    have hbe : b ≤ e / 2 := by
      apply (div_le_iff₀ hk).mpr
      linarith [(div_lt_iff₀ he).mp hK]
    have h := many K
    rw [hkb, hkr] at h
    obtain ⟨x, B, hB, hx, xl, xz, mx, px, bx⟩ := h
    refine ⟨x, B, hB, hx, xl, xz, mx, px, ?_⟩
    intro t g hg
    rw [pow_succ]
    change g x ≤ a * (1/2) * _ + e
    linarith [bx t g hg]

end OMA.Aux_mo_172927

open OMA.S_mo_172927 OMA.Aux_mo_172927 Finset

theorem OMA.solution : type_of% @OMA.S_mo_172927.main := by
  intro C hC n hn
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < (1/2 : ℝ) / C) (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨x, B, hB, hx, _, _, mx, px, bx⟩ :=
    construct n hn d 1 C (1/2) hC (by norm_num)
  have ball : InUnitBall x := by
    intro t g hg
    simp only [abs_of_nonneg (hx _)]
    have h := mul_le_mul_of_nonneg_left (mx t)
      (by positivity : 0 ≤ (1/2 : ℝ)^d)
    linarith [bx t g hg, (lt_div_iff₀ hC).mp hd]
  refine ⟨B, hB, px.trans ((le_abs_self _).trans ?_)⟩
  unfold dualIndicator
  apply le_csSup
  · refine ⟨(B : ℝ), ?_⟩
    rintro z ⟨y, hy, rfl⟩
    calc
      _ ≤ ∑ k ∈ range B, |y (n k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range B, (1 : ℝ) := sum_le_sum fun k _ => hy _ _ (.leaf (n k))
      _ = _ := by simp
  · exact ⟨x, ball, rfl⟩
