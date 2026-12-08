import OMAStatements.S_mo_369865
import Mathlib

-- Problem: mo-369865
-- Upstream: https://mathoverflow.net/questions/369865
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux369865
open Real Finset Filter Asymptotics

lemma key_ineq (n : ℝ) (hn : 1 ≤ n) : √n / (n * (n+1)) ≤ 2 * (1/√n - 1/√(n+1)) := by
  have hs : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have ht : 0 < √(n+1) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  have ht2 : √(n+1) ^ 2 = n+1 := Real.sq_sqrt (by linarith)
  have hst : √n ≤ √(n+1) := Real.sqrt_le_sqrt (by linarith)
  have e1 : n * (n+1) = √n ^ 2 * √(n+1) ^ 2 := by rw [hs2, ht2]
  rw [e1]
  set s := √n
  set t := √(n+1)
  have e2 : 2 * (1/s - 1/t) = 2 * s * t * (t - s) / (s ^ 2 * t ^ 2) := by
    field_simp
  rw [e2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : t ^ 2 - s ^ 2 = 1 := by rw [hs2, ht2]; ring
  nlinarith [mul_nonneg hs.le (sq_nonneg (t - s))]

lemma tail_aux (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ N : ℕ, 1 ≤ N → ∑ d ∈ Icc 1 N, |a d| ≤ C * √N) (M : ℕ) (hM : 1 ≤ M)
    (N : ℕ) (hMN : M ≤ N) :
    ∑ d ∈ Ioc M N, |a d| / d ≤ (∑ d ∈ Ioc M N, |a d|) / N + 2 * C * (1/√M - 1/√N) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [sum_Ioc_succ_top hMN, sum_Ioc_succ_top hMN]
    have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans hM hMN
    have hS : ∑ d ∈ Ioc M N, |a d| ≤ C * √N :=
      le_trans (sum_le_sum_of_subset_of_nonneg (by intro d; simp; omega)
        (fun _ _ _ => abs_nonneg _)) (hA N (by omega))
    have key := mul_le_mul_of_nonneg_left (key_ineq N hN) hC
    push_cast
    set S := ∑ d ∈ Ioc M N, |a d|
    set T := ∑ d ∈ Ioc M N, |a d| / (d:ℝ)
    have hN0 : (0:ℝ) < N := by linarith
    have h1 : S / N - S / (N+1) = S / (N * (N+1)) := by field_simp; ring
    have h2 : S / (N * (N+1)) ≤ C * (√N / (N * (N+1))) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hS (by positivity)
    have h3 : (S + |a (N+1)|) / (N+1) = S / (N+1) + |a (N+1)| / (N+1) := add_div _ _ _
    have h4 : C * (2 * (1/√N - 1/√(N+1))) = 2 * C * (1/√N) - 2 * C * (1/√(N+1)) := by ring
    have h5 : 2 * C * (1/√M - 1/√N) = 2 * C * (1/√M) - 2 * C * (1/√N) := by ring
    have h6 : 2 * C * (1/√M - 1/√(N+1)) = 2 * C * (1/√M) - 2 * C * (1/√(N+1)) := by ring
    rw [h3, h6]
    rw [h5] at ih
    linarith

lemma tail (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ N : ℕ, 1 ≤ N → ∑ d ∈ Icc 1 N, |a d| ≤ C * √N) (M : ℕ) (hM : 1 ≤ M)
    (N : ℕ) (hMN : M ≤ N) :
    ∑ d ∈ Ioc M N, |a d| / d ≤ 2 * C / √M := by
  have h := tail_aux a C hC hA M hM N hMN
  have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans hM hMN
  have hS : ∑ d ∈ Ioc M N, |a d| ≤ C * √N :=
    le_trans (sum_le_sum_of_subset_of_nonneg (by intro d; simp; omega)
      (fun _ _ _ => abs_nonneg _)) (hA N (by omega))
  have h2 : (∑ d ∈ Ioc M N, |a d|) / N ≤ C * (1 / √N) := by
    rw [← Real.sqrt_div_self', mul_div_assoc']
    exact div_le_div_of_nonneg_right hS (by linarith)
  have h3 : 2 * C * (1/√M - 1/√N) = 2 * C * (1/√M) - 2 * C * (1/√N) := by ring
  have h4 : 0 ≤ C * (1 / √N) := by positivity
  have h5 : 2 * C / √M = 2 * C * (1 / √M) := by ring
  rw [h5]
  linarith

lemma Fpt (F : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (C2 B : ℝ)
    (hF : ∀ N : ℝ, 2 ≤ N → |F N| ≤ C2 * N / (Real.log N) ^ c)
    (hB : ∀ N : ℝ, 1 ≤ N → N < 2 → |F N| ≤ B) (hB0 : 0 ≤ B) (hC2 : 0 ≤ C2) :
    ∀ y, 1 ≤ y → |F y| ≤ max B (C2 / (Real.log 2) ^ c) * y := by
  intro y hy
  rcases lt_or_ge y 2 with h | h
  · calc |F y| ≤ B := hB y hy h
      _ ≤ B * y := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hp : (Real.log 2) ^ c ≤ (Real.log y) ^ c :=
      rpow_le_rpow hl2.le (Real.log_le_log (by norm_num) h) hc.le
    have hp0 : 0 < (Real.log 2) ^ c := rpow_pos_of_pos hl2 c
    calc |F y| ≤ C2 * y / (Real.log y) ^ c := hF y h
      _ ≤ C2 * y / (Real.log 2) ^ c :=
          div_le_div_of_nonneg_left (mul_nonneg hC2 (by linarith)) hp0 hp
      _ = C2 / (Real.log 2) ^ c * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

lemma Fsmall (F : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (C2 : ℝ) (hC2 : 0 ≤ C2)
    (hF : ∀ N : ℝ, 2 ≤ N → |F N| ≤ C2 * N / (Real.log N) ^ c) :
    ∀ x, 4 ≤ x → ∀ y, √x ≤ y → |F y| ≤ C2 * 2 ^ c * y / (Real.log x) ^ c := by
  intro x hx y hy
  have hsx : 2 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hy2 : 2 ≤ y := le_trans hsx hy
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x / 2 ≤ Real.log y := by
    have : Real.log √x = Real.log x / 2 := by rw [Real.log_sqrt (by linarith)]
    rw [← this]; exact Real.log_le_log (by linarith) hy
  have hp : (Real.log x / 2) ^ c ≤ (Real.log y) ^ c := rpow_le_rpow (by positivity) hlog hc.le
  have hp0 : 0 < (Real.log x / 2) ^ c := rpow_pos_of_pos (by positivity) c
  calc |F y| ≤ C2 * y / (Real.log y) ^ c := hF y hy2
    _ ≤ C2 * y / (Real.log x / 2) ^ c :=
        div_le_div_of_nonneg_left (mul_nonneg hC2 (by linarith)) hp0 hp
    _ = C2 * 2 ^ c * y / (Real.log x) ^ c := by
        rw [div_rpow hlx.le (by norm_num), div_div_eq_mul_div]; ring

lemma part1 (c : ℝ) (hc : 1 < c) (a : ℕ → ℝ) (F : ℝ → ℝ) (C C2 B : ℝ)
    (hA : ∀ N : ℕ, 1 ≤ N → ∑ d ∈ Finset.Icc 1 N, |a d| ≤ C * Real.sqrt N)
    (hF : ∀ N : ℝ, 2 ≤ N → |F N| ≤ C2 * N / (Real.log N) ^ c)
    (hB : ∀ N : ℝ, 1 ≤ N → N < 2 → |F N| ≤ B) :
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * F (x / d)| ≤ K * x / (Real.log x) ^ c := by
  have hc0 : 0 < c := by linarith
  have ha1 : |a 1| ≤ C := by
    have := hA 1 le_rfl; simpa using this
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ha1
  have hC2 : 0 ≤ C2 := by
    have hpos : 0 < (Real.log 2) ^ c := rpow_pos_of_pos (Real.log_pos one_lt_two) c
    have := le_trans (abs_nonneg _) (hF 2 le_rfl)
    rw [le_div_iff₀ hpos] at this; linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1 le_rfl one_lt_two)
  set C1 := max B (C2 / (Real.log 2) ^ c) with hC1
  have hC10 : 0 ≤ C1 := le_trans hB0 (le_max_left _ _)
  have hpt := Fpt F c hc0 C2 B hF hB hB0 hC2
  have hsm := Fsmall F c hc0 C2 hC2 hF
  have hIcc : ∀ N, Icc 1 N = Ioc 0 N := by intro N; ext; simp; omega
  have hsum : ∀ M : ℕ, 1 ≤ M → ∑ d ∈ Ioc 0 M, |a d| / d ≤ 3 * C := by
    intro M hM
    rw [← sum_Ioc_consecutive _ (zero_le_one) hM]
    have := tail a C hC hA 1 le_rfl M hM
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at this
    have h01 : ∑ i ∈ Ioc 0 1, |a i| / (i:ℝ) = |a 1| := by
      rw [show Ioc 0 1 = ({1} : Finset ℕ) by rfl]; simp
    rw [h01]
    linarith
  have hev : ∀ᶠ x in atTop, (Real.log x) ^ c ≤ x ^ ((1:ℝ)/4) ∧ 4 ≤ x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop c (by norm_num : (0:ℝ) < 1/4)).bound one_pos,
      eventually_ge_atTop 4] with x h hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg (Real.log_nonneg (by linarith)) _),
      abs_of_nonneg (rpow_nonneg (by linarith) _), one_mul] at h
    exact ⟨h, hx⟩
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 hev
  refine ⟨C2 * 2 ^ c * (3 * C) + C1 * (2 * C) * 2, x1, fun x hx => ?_⟩
  obtain ⟨hL, hx4⟩ := hx1 x hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hL0 : 0 < (Real.log x) ^ c := rpow_pos_of_pos hlx c
  have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hsx2 : 2 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hsxx : √x ≤ x := by nlinarith
  have hq2 : (x ^ ((1:ℝ)/4)) ^ 2 = √x := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), Real.sqrt_eq_rpow]; norm_num
  have hq0 : 0 ≤ x ^ ((1:ℝ)/4) := rpow_nonneg (by linarith) _
  set L := (Real.log x) ^ c with hLdef
  set q := x ^ ((1:ℝ)/4)
  set n := ⌊x⌋₊ with hn
  set M := ⌊√x⌋₊ with hMdef
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMn : M ≤ n := Nat.floor_le_floor hsxx
  have hMle : (M:ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg _)
  have hMlt : √x < M + 1 := Nat.lt_floor_add_one _
  have hnle : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  rw [hIcc, ← sum_Ioc_consecutive _ (Nat.zero_le M) hMn]
  have hsmall : |∑ d ∈ Ioc 0 M, a d * F (x / d)| ≤ C2 * 2 ^ c * (3 * C) * x / L := by
    calc _ ≤ ∑ d ∈ Ioc 0 M, |a d * F (x / d)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 M, (C2 * 2 ^ c * x / L) * (|a d| / d) := by
        apply sum_le_sum; intro d hd
        simp only [mem_Ioc] at hd
        have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
        have hdM : (d:ℝ) ≤ √x := le_trans (by exact_mod_cast hd.2) hMle
        have hy : √x ≤ x / d := by
          rw [le_div_iff₀ hd0]; nlinarith [Real.sqrt_nonneg x]
        rw [abs_mul]
        calc |a d| * |F (x / d)| ≤ |a d| * (C2 * 2 ^ c * (x / d) / L) :=
              mul_le_mul_of_nonneg_left (hsm x hx4 _ hy) (abs_nonneg _)
          _ = _ := by ring
      _ = (C2 * 2 ^ c * x / L) * ∑ d ∈ Ioc 0 M, |a d| / d := by rw [mul_sum]
      _ ≤ (C2 * 2 ^ c * x / L) * (3 * C) :=
          mul_le_mul_of_nonneg_left (hsum M hM1)
            (div_nonneg (mul_nonneg (mul_nonneg hC2 (by positivity)) (by linarith)) hL0.le)
      _ = _ := by ring
  have hlarge : |∑ d ∈ Ioc M n, a d * F (x / d)| ≤ C1 * (2 * C) * 2 * x / L := by
    calc _ ≤ ∑ d ∈ Ioc M n, |a d * F (x / d)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc M n, (C1 * x) * (|a d| / d) := by
        apply sum_le_sum; intro d hd
        simp only [mem_Ioc] at hd
        have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hy : 1 ≤ x / d := by
          rw [le_div_iff₀ hd0, one_mul]; exact le_trans (by exact_mod_cast hd.2) hnle
        rw [abs_mul]
        calc |a d| * |F (x / d)| ≤ |a d| * (C1 * (x / d)) :=
              mul_le_mul_of_nonneg_left (hpt _ hy) (abs_nonneg _)
          _ = _ := by ring
      _ = (C1 * x) * ∑ d ∈ Ioc M n, |a d| / d := by rw [mul_sum]
      _ ≤ (C1 * x) * (2 * C / √M) :=
          mul_le_mul_of_nonneg_left (tail a C hC hA M hM1 n hMn) (mul_nonneg hC10 (by linarith))
      _ ≤ (C1 * x) * (2 * C * 2 / L) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC10 (by linarith))
        have hr : 0 < √(M:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM1)
        have hr2 : √(M:ℝ) ^ 2 = M := Real.sq_sqrt (by positivity)
        have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
        have hqr : q ≤ 2 * √(M:ℝ) := by
          by_contra hh
          push Not at hh
          nlinarith
        rw [div_le_div_iff₀ hr hL0]
        nlinarith
      _ = _ := by ring
  calc _ ≤ |∑ d ∈ Ioc 0 M, a d * F (x / d)| + |∑ d ∈ Ioc M n, a d * F (x / d)| := abs_add_le _ _
    _ ≤ C2 * 2 ^ c * (3 * C) * x / L + C1 * (2 * C) * 2 * x / L := add_le_add hsmall hlarge
    _ = _ := by ring

end OMA.Aux369865

theorem OMA.solution : type_of% @OMA.S_mo_369865.main := by
  intro c hc
  refine ⟨?_, ?_⟩
  · rintro a F ⟨C, hA⟩ ⟨C2, hF⟩ ⟨B, hB⟩
    exact OMA.Aux369865.part1 c hc a F C C2 B hA hF hB
  · refine ⟨fun d => if d = 1 then 1 else 0,
      fun y => if 2 ≤ y then y / (Real.log y) ^ c else 0, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨0, ?_⟩, ?_⟩
    · intro N hN
      rw [Finset.sum_eq_single_of_mem 1 (by simp; omega) (fun b _ hb => by simp [hb])]
      have : (1:ℝ) ≤ Real.sqrt N := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ N)
      simpa using this
    · intro N hN
      have hl : 0 < Real.log N := Real.log_pos (by linarith)
      have : 0 ≤ N / (Real.log N) ^ c := div_nonneg (by linarith) (Real.rpow_nonneg hl.le _)
      simp only [hN, if_true, one_mul]
      rw [abs_of_nonneg this]
    · intro N _ hN2
      simp [not_le.2 hN2]
    · intro x hx
      have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, h1⟩) (fun b _ hb => by simp [hb])]
      simp [hx]
