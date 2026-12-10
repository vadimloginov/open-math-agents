import OMAStatements.S_mo_387337
import Mathlib

-- Problem: mo-387337
-- Upstream: https://mathoverflow.net/questions/387337
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_387337
open OMA.S_mo_387337

theorem chooseNat_eq : ∀ n k : Nat, chooseNat n k = n.choose k
  | _, 0 => by simp [chooseNat]
  | 0, k + 1 => by simp [chooseNat]
  | n + 1, k + 1 => by
    rw [chooseNat, chooseNat_eq n k, chooseNat_eq n (k + 1), Nat.choose_succ_succ]

theorem prodBinom_eq : ∀ (r : Nat) (a b : Fin r → Nat),
    prodBinom r a b = ∏ i, (a i + b i).choose (a i)
  | 0, a, b => by simp [prodBinom]
  | r + 1, a, b => by
    rw [prodBinom, prodBinom_eq r, Fin.prod_univ_castSucc, chooseNat_eq]
    rfl

theorem isZero_iff : ∀ (r : Nat) (a : Fin r → Nat), isZeroMulti r a = true ↔ a = 0
  | 0, a => by simp [isZeroMulti]; funext i; exact i.elim0
  | r + 1, a => by
    rw [isZeroMulti, Bool.and_eq_true, isZero_iff r, beq_iff_eq, funext_iff, funext_iff,
      Fin.forall_fin_succ']
    rfl

theorem lucasPow (p : Nat) [Fact p.Prime] : ∀ (v m : Nat), ¬ p ∣ m → ¬ p ∣ (p ^ v * m).choose (p ^ v)
  | 0, m, hm => by simpa using hm
  | v + 1, m, hm => by
    intro h
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have L := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (v + 1) * m)
      (k := p ^ (v + 1)) (p := p)
    have e1 : p ^ (v + 1) * m = p * (p ^ v * m) := by ring
    have e2 : p ^ (v + 1) = p * p ^ v := by ring
    rw [e1, e2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right, one_mul] at L
    rw [e1, e2] at h
    exact lucasPow p v m hm ((Nat.ModEq.dvd_iff L (dvd_refl p)).mp h)

end OMA.Aux_mo_387337

theorem OMA.solution : type_of% @OMA.S_mo_387337.main := by
  open OMA.S_mo_387337 OMA.Aux_mo_387337 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro p r hp f hred
    have hP : p.Prime := Nat.prime_iff.mpr ⟨by have := hp.1; omega,
      by rw [Nat.isUnit_iff]; have := hp.1; omega, hp.2⟩
    have : Fact p.Prime := ⟨hP⟩
    have hz : ∀ a : Fin r → Nat, isZeroMulti r a = true ↔ a = 0 := isZero_iff r
    unfold IsPrimitive deltaCoeff sumCoeff
    simp only [prodBinom_eq, hz]
    constructor
    · intro hprim e he
      have f0 : f 0 = 0 := by
        have h := hprim 0 0
        simp only [Pi.zero_apply, add_zero, Nat.choose_self, Finset.prod_const_one, mul_one,
          if_true] at h
        have h0 := hred 0
        have hpos : 0 < p := hP.pos
        have e0 : (fun i : Fin r => (0 : Nat)) = 0 := rfl
        rw [e0, Nat.mod_eq_of_lt h0] at h
        by_cases hlt : f 0 + f 0 < p
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      have e0 : e ≠ 0 := fun h => he (h ▸ f0)
      by_contra hpure
      have key : ∃ a b : Fin r → Nat, (fun i => a i + b i) = e ∧ a ≠ 0 ∧ b ≠ 0 ∧
          ¬ p ∣ ∏ i, (a i + b i).choose (a i) := by
        obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
          by_contra hc
          push Not at hc
          exact e0 (funext hc)
        by_cases hother : ∃ j, j ≠ i ∧ e j ≠ 0
        · obtain ⟨j, hji, hj⟩ := hother
          refine ⟨fun l => if l = i then e i else 0, fun l => if l = i then 0 else e l, ?_, ?_, ?_, ?_⟩
          · funext l
            show (if l = i then e i else 0) + (if l = i then 0 else e l) = e l
            split_ifs with h
            · subst h; simp
            · simp
          · intro h; have := congrFun h i; simp at this; exact hi this
          · intro h; have := congrFun h j; simp [hji] at this; exact hj this
          · rw [Finset.prod_eq_one]
            · intro h'; exact hP.one_lt.ne' (Nat.dvd_one.mp h')
            · intro l _
              show ((if l = i then e i else 0) + (if l = i then 0 else e l)).choose
                (if l = i then e i else 0) = 1
              split_ifs <;> simp
        · push Not at hother
          obtain ⟨v, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi p hP.ne_one
          have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
          have hm1 : m ≠ 1 := by
            rintro rfl
            exact hpure ⟨i, v, by rw [hn, mul_one], hother⟩
          have hpv : 0 < p ^ v := pow_pos hP.pos v
          have hle : p ^ v < e i := by
            rw [hn]
            have : 2 ≤ m := by omega
            nlinarith
          refine ⟨fun l => if l = i then p ^ v else 0, fun l => if l = i then e i - p ^ v else 0,
            ?_, ?_, ?_, ?_⟩
          · funext l
            show (if l = i then p ^ v else 0) + (if l = i then e i - p ^ v else 0) = e l
            split_ifs with h
            · subst h; omega
            · simp [hother l h]
          · intro h; have := congrFun h i; simp only [if_true, Pi.zero_apply] at this; omega
          · intro h; have := congrFun h i; simp only [if_true, Pi.zero_apply] at this; omega
          · rw [Finset.prod_eq_single i]
            · simp only [if_true]
              rw [Nat.add_sub_cancel' hle.le, hn]
              exact lucasPow p v m hm
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ i) h
      obtain ⟨a, b, hab, ha, hb, hnd⟩ := key
      have h := hprim a b
      rw [hab] at h
      simp only [hb, ha, if_false, add_zero, Nat.zero_mod] at h
      have hd : p ∣ f e * ∏ i, (a i + b i).choose (a i) := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.Prime.dvd_mul hP).mp hd with h1 | h1
      · exact he (Nat.eq_zero_of_dvd_of_lt h1 (hred e))
      · exact hnd h1
    · intro hpure a b
      have f0 : f 0 = 0 := by
        by_contra h
        obtain ⟨i, k, hk, _⟩ := hpure 0 h
        have : 0 < p ^ k := pow_pos hP.pos k
        simp at hk; omega
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha hb
        simp only [Pi.zero_apply, add_zero, if_true]
        rw [show (fun i : Fin r => (0 : ℕ)) = 0 from rfl, f0]
        simp
      · subst ha; simp [hb]
      · subst hb; simp [ha]
      · simp only [ha, hb, if_false, add_zero, Nat.zero_mod]
        by_cases hf : f (fun i => a i + b i) = 0
        · rw [hf, zero_mul, Nat.zero_mod]
        obtain ⟨i, k, hk, hzero⟩ := hpure _ hf
        simp only at hk hzero
        have hai : a i ≠ 0 := by
          intro h0; apply ha; funext j
          by_cases hj : j = i
          · subst hj; exact h0
          · have := hzero j hj; simp; omega
        have hbi : b i ≠ 0 := by
          intro h0; apply hb; funext j
          by_cases hj : j = i
          · subst hj; exact h0
          · have := hzero j hj; simp; omega
        have hdc : p ∣ (a i + b i).choose (a i) := by
          rw [hk]; exact hP.dvd_choose_pow hai (by omega)
        apply Nat.mod_eq_zero_of_dvd
        exact Dvd.dvd.mul_left (dvd_trans hdc (Finset.dvd_prod_of_mem (fun j => (a j + b j).choose (a j)) (Finset.mem_univ i))) _
  · intro m hm I hadm hexc k
    have inv : ∀ k, (Admissible (iterSqFrob m I k) ∧
        ∀ b rest, iterSqFrob m I k = b :: rest → 2 * b ≤ m + seqDeg (iterSqFrob m I k)) ∧
        m + seqDeg (iterSqFrob m I k) = (m + seqDeg I) * 2 ^ k := by
      intro k
      induction k with
      | zero =>
        refine ⟨⟨hadm, fun b rest h => ?_⟩, by simp [iterSqFrob]⟩
        simp only [iterSqFrob] at h ⊢
        subst h
        simp only [excess, seqDeg] at hexc ⊢
        omega
      | succ k ih =>
        obtain ⟨⟨hA, hH⟩, hD⟩ := ih
        refine ⟨⟨?_, fun b rest h => ?_⟩, ?_⟩
        · simp only [iterSqFrob]
          generalize hJ : iterSqFrob m I k = J at hA hH ⊢
          cases J with
          | nil => simp [Admissible, seqDeg]; omega
          | cons b rest =>
            exact ⟨hH b rest rfl, hA⟩
        · simp only [iterSqFrob] at h ⊢
          simp only [List.cons.injEq] at h
          obtain ⟨hb, _⟩ := h
          subst hb
          simp only [seqDeg]
          omega
        · simp only [iterSqFrob, seqDeg]
          rw [pow_succ]
          nlinarith [hD]
    exact ⟨(inv k).1.1, (inv k).2⟩
  · intro I _
    cases I with
    | nil => simp [excess, seqDeg]
    | cons a rest => simp only [excess, seqDeg]; omega
  · intro k terms hterms I
    have : unstableRestrict (k + 1) terms = terms := by
      unfold unstableRestrict
      rw [List.filter_eq_self]
      intro x hx
      have ⟨_, hdeg⟩ := hterms x hx
      have hle : excess x ≤ seqDeg x := by
        cases x with
        | nil => simp [excess, seqDeg]
        | cons a rest => simp only [excess, seqDeg]; omega
      simp only [decide_eq_true_eq]
      omega
    rw [this]
  · refine ⟨fun n x y => by simp [adamsPsi2, mul_add], ?_, ?_⟩
    · rintro ⟨ψ, h0, h⟩
      have h1 := h (-1)
      simp only [adamsPsi2, pow_zero, Int.ofNat_eq_natCast, Nat.cast_one, mul_one] at h0
      rw [show (-1 : Int) + 1 = 0 by norm_num, h0] at h1
      omega
    · rintro ⟨θ, h1, h2⟩
      simp only [adamsPsi2] at h1 h2
      rw [h1] at h2
      norm_num at h2
