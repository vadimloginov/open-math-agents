import OMAStatements.S_mo_65841
import Mathlib

-- Problem: mo-65841
-- Upstream: https://mathoverflow.net/questions/65841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_65841
open OMA.S_mo_65841

def S (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, j.factorial

theorem S_succ (n : ℕ) : S (n + 1) = S n + n.factorial := Finset.sum_range_succ _ _

theorem S_dvd (d m n : ℕ) (hmn : m ≤ n) (hd : ∀ j, m ≤ j → d ∣ j.factorial) :
    (d : ℤ) ∣ (S m : ℤ) - S n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [S_succ]; push_cast
    have h1 := Int.natCast_dvd_natCast.mpr (hd n hn)
    have h2 := dvd_sub ih h1
    have h3 : (S m : ℤ) - ((S n : ℤ) + (n.factorial : ℤ)) = (S m - S n) - n.factorial := by ring
    rw [h3]; exact h2

theorem S_le (M : ℕ) : S (M + 1) ≤ 2 * M.factorial := by
  induction M with
  | zero => simp [S]
  | succ M ih =>
    rw [S_succ, Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [S]
    · have h3 : M.factorial ≤ M * M.factorial := Nat.le_mul_of_pos_left _ hM
      nlinarith [h3]

theorem numlemma (a b : ℤ)
    (h : ∀ M : ℕ, ((M.factorial : ℕ) : ℤ) ∣ b - (S M : ℤ) * a) : a = 0 := by
  set K : ℕ := (2 * |a| + |b| + 1).toNat with hKdef
  have hK : (K : ℤ) = 2 * |a| + |b| + 1 := Int.toNat_of_nonneg (by positivity)
  have hz : ∀ M : ℕ, K ≤ M → b - (S (M + 1) : ℤ) * a = 0 := by
    intro M hM
    apply Int.eq_zero_of_abs_lt_dvd (h (M + 1))
    have hs : ((S (M + 1) : ℕ) : ℤ) ≤ 2 * (M.factorial : ℕ) := by exact_mod_cast S_le M
    have hF : (1 : ℤ) ≤ (M.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos M
    have hM' : (K : ℤ) ≤ M := by exact_mod_cast hM
    have hM'' : 2 * |a| + |b| + 1 ≤ (M : ℤ) := by rw [← hK]; exact hM'
    have e : (((M + 1).factorial : ℕ) : ℤ) = ((M : ℤ) + 1) * (M.factorial : ℕ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [e]
    have habs : |b - (S (M + 1) : ℤ) * a| ≤ |b| + (S (M + 1) : ℤ) * |a| := by
      calc |b - (S (M + 1) : ℤ) * a| ≤ |b| + |(S (M + 1) : ℤ) * a| := abs_sub _ _
        _ = |b| + (S (M + 1) : ℤ) * |a| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (S (M + 1) : ℤ))]
    have hA := abs_nonneg a
    have hB := abs_nonneg b
    nlinarith [mul_le_mul_of_nonneg_right hs hA,
      mul_nonneg (sub_nonneg.mpr hM'') (by linarith : (0 : ℤ) ≤ (M.factorial : ℕ)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ |b| + 2) (sub_nonneg.mpr hF)]
  have h1 := hz K le_rfl
  have h2 := hz (K + 1) (Nat.le_succ _)
  rw [S_succ] at h2; push_cast at h2
  have h3 : (((K + 1).factorial : ℕ) : ℤ) * a = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (by exact_mod_cast (Nat.factorial_pos (K + 1)).ne')
  · exact h4

theorem memI (c : ℕ+ → ℤ)
    (hc : ∀ (m n : ℕ+), (m : ℕ) ∣ (n : ℕ) → ((m : ℕ) : ℤ) ∣ c m - c n) :
    (fun n : ℕ+ => ((c n : ℤ) : ZMod n)) ∈ ZHat := by
  change ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)),
    ZMod.castHom h (ZMod m) (((c n : ℤ) : ZMod n)) = ((c m : ℤ) : ZMod m)
  intro m n h
  rw [map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact hc m n h

theorem valI (c : ℤ) (N : ℕ+) : ((N : ℕ) : ℤ) ∣ (((c : ZMod N).val : ℕ) : ℤ) - c := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  simp

theorem valmod (x : ZHat) (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)) :
    (((x.1 n).val : ℕ) : ZMod m) = x.1 m := by
  have h1 : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)), ZMod.castHom h (ZMod m) (x.1 n) = x.1 m := x.2
  rw [← h1 m n h, ZMod.castHom_apply, ZMod.natCast_val]

theorem div (x : ZHat) (N : ℕ+) (h0 : x.1 N = 0) : ∃ y : ZHat, (N : ℕ) • y = x := by
  have hXN : ∀ m : ℕ+, (N : ℕ) ∣ (x.1 (m * N)).val := by
    intro m
    have h1 := valmod x N (m * N) (Dvd.intro_left _ rfl)
    rw [h0] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hmem : (fun m : ℕ+ => ((((x.1 (m * N)).val / N : ℕ) : ℤ) : ZMod m)) ∈ ZHat := by
    apply memI (fun m : ℕ+ => (((x.1 (m * N)).val / N : ℕ) : ℤ))
    intro m n hmn
    have h1 : (x.1 (n * N)).val ≡ (x.1 (m * N)).val [MOD (m : ℕ) * (N : ℕ)] := by
      have h2 := valmod x (m * N) (n * N) (mul_dvd_mul_right hmn N)
      rw [← ZMod.natCast_zmod_val (x.1 (m * N))] at h2
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
    obtain ⟨q1, hq1⟩ := hXN m
    obtain ⟨q2, hq2⟩ := hXN n
    rw [hq1, hq2, mul_comm (m : ℕ)] at h1
    have h3 := Nat.ModEq.mul_left_cancel' N.ne_zero h1
    show ((m : ℕ) : ℤ) ∣ (((x.1 (m * N)).val / N : ℕ) : ℤ) - (((x.1 (n * N)).val / N : ℕ) : ℤ)
    rw [hq1, hq2, Nat.mul_div_cancel_left _ N.pos, Nat.mul_div_cancel_left _ N.pos]
    exact Nat.modEq_iff_dvd.mp h3
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  funext m
  show (N : ℕ) • ((((x.1 (m * N)).val / N : ℕ) : ℤ) : ZMod m) = x.1 m
  rw [← valmod x m (m * N) (Dvd.intro _ rfl)]
  obtain ⟨q, hq⟩ := hXN m
  rw [hq, Nat.mul_div_cancel_left _ N.pos]
  simp

def one : ZHat := ⟨fun n : ℕ+ => (((1 : ℤ)) : ZMod n), memI (fun _ => 1) (by simp)⟩

def sS : ZHat := ⟨fun n : ℕ+ => (((S n : ℕ) : ℤ) : ZMod n), memI (fun n => ((S n : ℕ) : ℤ)) (by
  intro m n h
  exact S_dvd m m n (Nat.le_of_dvd n.pos h) (fun j hj => Nat.dvd_factorial m.pos hj))⟩

theorem rel (φ : ZHat →+ ℤ) (x : ZHat) (N : ℕ+) :
    ((N : ℕ) : ℤ) ∣ φ x - ((x.1 N).val : ℤ) * φ one := by
  obtain ⟨y, hy⟩ := div (x - (x.1 N).val • one) N (by
    show x.1 N - (x.1 N).val • (((1 : ℤ)) : ZMod N) = 0
    simp)
  have h1 := congrArg φ hy
  rw [map_nsmul, map_sub, map_nsmul] at h1
  exact ⟨φ y, by simpa [nsmul_eq_mul] using h1.symm⟩

end OMA.Aux_mo_65841

theorem OMA.solution : type_of% @OMA.S_mo_65841.main := by
  intro φ
  have ha : φ OMA.Aux_mo_65841.one = 0 := by
    apply OMA.Aux_mo_65841.numlemma _ (φ OMA.Aux_mo_65841.sS)
    intro M
    have h1 : ((M.factorial : ℕ) : ℤ) ∣ φ OMA.Aux_mo_65841.sS -
        (((OMA.Aux_mo_65841.sS).1 ⟨M.factorial, Nat.factorial_pos M⟩).val : ℤ) *
          φ OMA.Aux_mo_65841.one :=
      OMA.Aux_mo_65841.rel φ OMA.Aux_mo_65841.sS ⟨M.factorial, Nat.factorial_pos M⟩
    have h2 : ((M.factorial : ℕ) : ℤ) ∣
        (((OMA.Aux_mo_65841.sS).1 ⟨M.factorial, Nat.factorial_pos M⟩).val : ℤ) -
          ((OMA.Aux_mo_65841.S M.factorial : ℕ) : ℤ) :=
      OMA.Aux_mo_65841.valI ((OMA.Aux_mo_65841.S M.factorial : ℕ) : ℤ)
        ⟨M.factorial, Nat.factorial_pos M⟩
    have h3 := OMA.Aux_mo_65841.S_dvd M.factorial M M.factorial (Nat.self_le_factorial M)
      (fun j hj => Nat.factorial_dvd_factorial hj)
    generalize (((OMA.Aux_mo_65841.sS).1 ⟨M.factorial, Nat.factorial_pos M⟩).val : ℤ) = v
      at h1 h2
    have h4 := dvd_add h1 (Dvd.dvd.mul_right (dvd_add h2 (dvd_neg.mpr h3)) (φ OMA.Aux_mo_65841.one))
    have h5 : φ OMA.Aux_mo_65841.sS - (OMA.Aux_mo_65841.S M : ℤ) * φ OMA.Aux_mo_65841.one =
        φ OMA.Aux_mo_65841.sS - v * φ OMA.Aux_mo_65841.one +
          (v - ((OMA.Aux_mo_65841.S M.factorial : ℕ) : ℤ) +
            -(((OMA.Aux_mo_65841.S M : ℕ) : ℤ) - ((OMA.Aux_mo_65841.S M.factorial : ℕ) : ℤ))) *
          φ OMA.Aux_mo_65841.one := by ring
    rw [h5]; exact h4
  apply AddMonoidHom.ext
  intro x
  have h1 := OMA.Aux_mo_65841.rel φ x ⟨(φ x).natAbs + 1, Nat.succ_pos _⟩
  rw [ha, mul_zero, sub_zero] at h1
  apply Int.eq_zero_of_abs_lt_dvd h1
  simp only [PNat.mk_coe]
  push_cast
  linarith
