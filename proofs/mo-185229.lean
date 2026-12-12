import OMAStatements.S_mo_185229
import Mathlib

-- Problem: mo-185229
-- Upstream: https://mathoverflow.net/questions/185229
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.X185229.dv (x t d : ℤ) (hd : d ≠ 0) (h : x = d * t) : x / d = t := by
  subst h; exact Int.mul_ediv_cancel_left t hd

theorem OMA.X185229.ind (P : ℤ → Prop) (h0 : P 0) (hs : ∀ i, P i → P (i + 1))
    (hp : ∀ i, P i → P (i - 1)) (n : ℤ) : P n := by
  have a : ∀ i : ℕ, P (i : ℤ) ∧ P (-(i : ℤ)) := by
    intro i
    induction i with
    | zero => exact ⟨h0, h0⟩
    | succ i ih =>
      refine ⟨?_, ?_⟩
      · have := hs _ ih.1
        rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega]
        exact this
      · have := hp _ ih.2
        rw [show (-((i + 1 : ℕ) : ℤ)) = -(i : ℤ) - 1 by omega]
        exact this
  rcases Int.eq_nat_or_neg n with ⟨i, h | h⟩
  · rw [h]; exact (a i).1
  · rw [h]; exact (a i).2

theorem OMA.X185229.d2 (n : ℤ) : ∃ t : ℤ, n * (n + 1) = 2 * t := by
  refine OMA.X185229.ind (fun n => ∃ t : ℤ, n * (n + 1) = 2 * t) ⟨0, by decide⟩ ?_ ?_ n
  · intro i ⟨t, ht⟩
    exact ⟨t + i + 1, by grind⟩
  · intro i ⟨t, ht⟩
    exact ⟨t - i, by grind⟩

theorem OMA.X185229.d2' (n : ℤ) : ∃ t : ℤ, n * (n - 1) = 2 * t := by
  obtain ⟨t, ht⟩ := OMA.X185229.d2 (n - 1)
  exact ⟨t, by grind⟩

theorem OMA.X185229.d3 (n : ℤ) : ∃ t : ℤ, (n - 1) * n * (n + 1) = 6 * t := by
  refine OMA.X185229.ind (fun n => ∃ t : ℤ, (n - 1) * n * (n + 1) = 6 * t) ⟨0, by decide⟩ ?_ ?_ n
  · intro i ⟨t, ht⟩
    obtain ⟨s, hs⟩ := OMA.X185229.d2 i
    exact ⟨t + s, by grind⟩
  · intro i ⟨t, ht⟩
    obtain ⟨s, hs⟩ := OMA.X185229.d2 (i - 1)
    exact ⟨t - s, by grind⟩

theorem OMA.X185229.d4 (n : ℤ) : ∃ t : ℤ, (n - 1) * n * (n + 1) * (n + 2) = 24 * t := by
  refine OMA.X185229.ind (fun n => ∃ t : ℤ, (n - 1) * n * (n + 1) * (n + 2) = 24 * t)
    ⟨0, by decide⟩ ?_ ?_ n
  · intro i ⟨t, ht⟩
    obtain ⟨s, hs⟩ := OMA.X185229.d3 (i + 1)
    exact ⟨t + s, by grind⟩
  · intro i ⟨t, ht⟩
    obtain ⟨s, hs⟩ := OMA.X185229.d3 i
    exact ⟨t - s, by grind⟩

theorem OMA.X185229.nc (r : ℕ) : (((r : ℤ)) : ℚ) = (r : ℚ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    push_cast
    grind

theorem OMA.X185229.d5 (n : ℤ) : ∃ t : ℤ, n * n * (n * n - 5) = 4 * t := by
  obtain ⟨t, ht⟩ := OMA.X185229.d4 n
  obtain ⟨s, hs⟩ := OMA.X185229.d3 n
  exact ⟨6 * t - 3 * s - n * n, by grind⟩

theorem OMA.X185229.hc (x : ℤ) : (((x * (x + 1)) / 2 : ℤ) : ℚ) = (x : ℚ) * ((x : ℚ) + 1) / 2 := by
  obtain ⟨t, ht⟩ := OMA.X185229.d2 x
  rw [OMA.X185229.dv _ _ 2 (by decide) ht]
  have q : ((x * (x + 1) : ℤ) : ℚ) = ((2 * t : ℤ) : ℚ) := by rw [ht]
  push_cast at q
  grind

theorem OMA.X185229.hc' (x : ℤ) : (((x * (x - 1)) / 2 : ℤ) : ℚ) = (x : ℚ) * ((x : ℚ) - 1) / 2 := by
  obtain ⟨t, ht⟩ := OMA.X185229.d2' x
  rw [OMA.X185229.dv _ _ 2 (by decide) ht]
  have q : ((x * (x - 1) : ℤ) : ℚ) = ((2 * t : ℤ) : ℚ) := by rw [ht]
  push_cast at q
  grind

open OMA.S_mo_185229 in
theorem OMA.X185229.cl (S : SurfaceHRRData) : ∃ m : ℤ, S.L2 - S.LK = 2 * m ∧ chiL S = m + S.chiO := by
  obtain ⟨m, hm⟩ := S.wu_parity
  exact ⟨m, hm, by unfold chiL; omega⟩

open OMA.S_mo_185229 in
theorem OMA.X185229.qc (S : SurfaceHRRData) (n : ℤ) :
    ((universalChi S n : ℤ) : ℚ) = ((chiL S : ℚ) * ((chiL S : ℚ) + 1)) / 2
      - (n : ℚ) * n * (((S.L2 : ℚ) - S.LK) / 2)
      + ((n : ℚ) - 1) * n * (n + 1) / 6 * S.LK
      - ((n : ℚ) - 1) * n * (n + 1) * (n + 2) / 24 * S.K2
      + (n : ℚ) * n * (n * n - 5) / 4 * S.chiO := by
  obtain ⟨m, hm⟩ := S.wu_parity
  obtain ⟨t1, h1⟩ := OMA.X185229.d2 (chiL S)
  obtain ⟨t3, h3⟩ := OMA.X185229.d3 n
  obtain ⟨t4, h4⟩ := OMA.X185229.d4 n
  obtain ⟨t5, h5⟩ := OMA.X185229.d5 n
  have e : universalChi S n = t1 - n * n * m + t3 * S.LK - t4 * S.K2 + t5 * S.chiO := by
    unfold universalChi
    rw [OMA.X185229.dv _ _ 2 (by decide) h1, OMA.X185229.dv _ _ 2 (by decide) hm,
      OMA.X185229.dv _ _ 24 (by decide) h4, OMA.X185229.dv _ _ 6 (by decide) h3,
      OMA.X185229.dv _ _ 4 (by decide) h5]
  have q1 : ((chiL S * (chiL S + 1) : ℤ) : ℚ) = ((2 * t1 : ℤ) : ℚ) := by rw [h1]
  have q3 : (((n - 1) * n * (n + 1) : ℤ) : ℚ) = ((6 * t3 : ℤ) : ℚ) := by rw [h3]
  have q4 : (((n - 1) * n * (n + 1) * (n + 2) : ℤ) : ℚ) = ((24 * t4 : ℤ) : ℚ) := by rw [h4]
  have q5 : ((n * n * (n * n - 5) : ℤ) : ℚ) = ((4 * t5 : ℤ) : ℚ) := by rw [h5]
  have qm : ((S.L2 - S.LK : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by rw [hm]
  push_cast at q1 q3 q4 q5 qm
  rw [e]
  push_cast
  rw [q1, q4, q3, q5, qm]
  grind

theorem OMA.X185229.sA (n : ℕ) : OMA.S_mo_185229.sumNat n (fun _ => (1 : ℚ)) = n := by
  induction n with
  | zero => simp [OMA.S_mo_185229.sumNat]
  | succ n ih =>
    simp only [OMA.S_mo_185229.sumNat]
    rw [ih]
    push_cast
    grind

theorem OMA.X185229.sB (n : ℕ) : OMA.S_mo_185229.sumNat n (fun j => (j : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp [OMA.S_mo_185229.sumNat] <;> grind
  | succ n ih =>
    simp only [OMA.S_mo_185229.sumNat]
    rw [ih]
    push_cast
    grind

theorem OMA.X185229.sC (X Y : ℚ) (r : ℕ) : ∀ n : ℕ, n ≤ r + 1 →
    OMA.S_mo_185229.sumNat n (fun j => ((j : ℚ) * (j : ℚ) * X + 2 * (j : ℚ) * ((r - j : ℕ) : ℚ) * Y) / 2)
      = (X - 2 * Y) * ((n : ℚ) - 1) * n * (2 * n - 1) / 12 + (r : ℚ) * Y * n * (n - 1) / 2 := by
  intro n
  induction n with
  | zero => intro _; simp [OMA.S_mo_185229.sumNat] <;> grind
  | succ n ih =>
    intro h
    have e : ((r - n : ℕ) : ℚ) = (r : ℚ) - n := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n ≤ r by omega)
      rw [hd, show n + d - n = d by omega]
      push_cast
      grind
    simp only [OMA.S_mo_185229.sumNat]
    rw [ih (by omega), e]
    push_cast
    grind

open OMA.S_mo_185229 in
theorem OMA.X185229.sym (S : SurfaceHRRData) (r : ℕ) :
    (chSymOmega S r).rk = (r : ℚ) + 1 ∧ (chSymOmega S r).c1L = 0 ∧
    (chSymOmega S r).c1K = ((r : ℚ) + 1) * r / 2 ∧
    (chSymOmega S r).ch2 = ((S.K2 : ℚ) - 4 * S.c2) * (r : ℚ) * (r + 1) * (2 * r + 1) / 12
      + (r : ℚ) * S.c2 * (r + 1) * r / 2 := by
  have hC := OMA.X185229.sC ((S.K2 : ℚ) - 2 * (S.c2 : ℚ)) (S.c2 : ℚ) r (r + 1) (Nat.le_refl _)
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp only [chSymOmega]
    rw [OMA.X185229.sA]
    push_cast
    rfl
  · simp only [chSymOmega]
    rw [OMA.X185229.sB]
    push_cast
    grind
  · simp only [chSymOmega]
    rw [hC]
    push_cast
    grind

open OMA.S_mo_185229 in
theorem OMA.X185229.jump (S : SurfaceHRRData) (k : ℤ) :
    ((universalChi S k - universalChi S (k - 2) : ℤ) : ℚ) = chiExcep S k := by
  obtain ⟨m, hm, hc⟩ := OMA.X185229.cl S
  have hmq : ((S.L2 - S.LK : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by rw [hm]
  have hcq : ((chiL S : ℤ) : ℚ) = ((m + S.chiO : ℤ) : ℚ) := by rw [hc]
  have hn : ((S.K2 + S.c2 : ℤ) : ℚ) = ((12 * S.chiO : ℤ) : ℚ) := by rw [S.noether]
  push_cast at hmq hcq hn
  push_cast
  rw [OMA.X185229.qc, OMA.X185229.qc]
  unfold chiExcep
  by_cases h0 : k ≤ 0
  · rw [if_pos h0]
    obtain ⟨h1, h2, h3, h4⟩ := OMA.X185229.sym S (-k).toNat
    have hr : (((-k).toNat : ℕ) : ℚ) = -(k : ℚ) := by
      have e : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      rw [← OMA.X185229.nc, e]
      first | rfl | (push_cast; rfl) | push_cast
    simp only [hrrSurface, chMul, chLine, tdSurface, h1, h2, h3, h4, hr]
    push_cast
    grind
  · rw [if_neg h0]
    by_cases h1 : k = 1
    · rw [if_pos h1]
      subst h1
      push_cast
      grind
    · rw [if_neg h1]
      obtain ⟨g1, g2, g3, g4⟩ := OMA.X185229.sym S (k - 2).toNat
      have hr : (((k - 2).toNat : ℕ) : ℚ) = (k : ℚ) - 2 := by
        have e : (((k - 2).toNat : ℕ) : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
        rw [← OMA.X185229.nc, e]
        first | rfl | (push_cast; rfl) | push_cast
      simp only [hrrSurface, chMul, chLine, tdSurface, g1, g2, g3, g4, hr]
      push_cast
      grind

theorem OMA.X185229.uniq (f : ℤ → ℤ) (h0 : f 0 = 0) (h1 : f (-1) = 0)
    (hs : ∀ k, f k = f (k - 2)) (n : ℤ) : f n = 0 := by
  have h1' : f (0 - 1) = 0 := by rw [show (0 : ℤ) - 1 = -1 by decide]; exact h1
  have := OMA.X185229.ind (fun i => f i = 0 ∧ f (i - 1) = 0) ⟨h0, h1'⟩ ?_ ?_ n
  · exact this.1
  · intro i ⟨a, b⟩
    refine ⟨?_, ?_⟩
    · rw [hs (i + 1), show i + 1 - 2 = i - 1 by omega]; exact b
    · rw [show i + 1 - 1 = i by omega]; exact a
  · intro i ⟨a, b⟩
    refine ⟨b, ?_⟩
    rw [show i - 1 - 1 = i - 2 by omega, ← hs i]; exact a

open OMA.S_mo_185229 in
theorem OMA.X185229.cq (S : SurfaceHRRData) :
    ((chiL S : ℤ) : ℚ) = ((S.L2 : ℚ) - S.LK) / 2 + S.chiO := by
  obtain ⟨m, hm, hc⟩ := OMA.X185229.cl S
  have hmq : ((S.L2 - S.LK : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by rw [hm]
  have hcq : ((chiL S : ℤ) : ℚ) = ((m + S.chiO : ℤ) : ℚ) := by rw [hc]
  push_cast at hmq hcq
  grind

open OMA.S_mo_185229 in
theorem OMA.X185229.uniqH (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    H.chiHilb n = universalChi S n := by
  have hs : ∀ k, H.chiHilb k - universalChi S k = H.chiHilb (k - 2) - universalChi S (k - 2) := by
    intro k
    have a := H.equiv_jump k
    rw [← OMA.X185229.jump] at a
    have b := Rat.intCast_injective a
    omega
  have hcq := OMA.X185229.cq S
  have h0 : H.chiHilb 0 - universalChi S 0 = 0 := by
    have a : ((H.chiHilb 0 : ℤ) : ℚ) = ((universalChi S 0 : ℤ) : ℚ) := by
      rw [H.chi_zero, OMA.X185229.hc, OMA.X185229.qc]
      push_cast
      grind
    have b := Rat.intCast_injective a
    omega
  have h1 : H.chiHilb (-1) - universalChi S (-1) = 0 := by
    have a : ((H.chiHilb (-1) : ℤ) : ℚ) = ((universalChi S (-1) : ℤ) : ℚ) := by
      rw [H.chi_neg_one, OMA.X185229.hc', OMA.X185229.qc]
      push_cast
      grind
    have b := Rat.intCast_injective a
    omega
  have := OMA.X185229.uniq (fun k => H.chiHilb k - universalChi S k) h0 h1 hs n
  omega

open OMA.S_mo_185229 in
theorem OMA.X185229.hq (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    ((H.chiHilb n : ℤ) : ℚ) =
      ((((S.L2 : ℚ) - S.LK) / 2 + S.chiO) * ((((S.L2 : ℚ) - S.LK) / 2 + S.chiO) + 1)) / 2
      - (n : ℚ) * n * (((S.L2 : ℚ) - S.LK) / 2)
      + ((n : ℚ) - 1) * n * (n + 1) / 6 * S.LK
      - ((n : ℚ) - 1) * n * (n + 1) * (n + 2) / 24 * S.K2
      + (n : ℚ) * n * (n * n - 5) / 4 * S.chiO := by
  rw [OMA.X185229.uniqH, OMA.X185229.qc, OMA.X185229.cq]

open OMA.S_mo_185229 in
theorem OMA.X185229.f24 (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    24 * H.chiHilb n =
          12 * chiL S * (chiL S + 1)
          - 12 * n * n * (S.L2 - S.LK)
          + 4 * n * (n * n - 1) * S.LK
          - (n - 1) * n * (n + 1) * (n + 2) * S.K2
          + 6 * n * n * (n * n - 5) * S.chiO := by
  apply Rat.intCast_injective
  push_cast
  rw [OMA.X185229.hq, OMA.X185229.cq]
  grind

open OMA.S_mo_185229 in
theorem OMA.solution : type_of% @OMA.S_mo_185229.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    dsimp only
    obtain ⟨t1, h1⟩ := OMA.X185229.d2 (a : ℤ)
    obtain ⟨t2, h2⟩ := OMA.X185229.d2' (b : ℤ)
    obtain ⟨t3, h3⟩ := OMA.X185229.d2' (a : ℤ)
    obtain ⟨t4, h4⟩ := OMA.X185229.d2 (b : ℤ)
    obtain ⟨t5, h5⟩ := OMA.X185229.d2 ((a : ℤ) - b)
    obtain ⟨t6, h6⟩ := OMA.X185229.d2' ((a : ℤ) - b)
    rw [OMA.X185229.dv _ _ 2 (by decide) h1, OMA.X185229.dv _ _ 2 (by decide) h2,
      OMA.X185229.dv _ _ 2 (by decide) h3, OMA.X185229.dv _ _ 2 (by decide) h4,
      OMA.X185229.dv _ _ 2 (by decide) h5, OMA.X185229.dv _ _ 2 (by decide) h6]
    refine ⟨?_, ?_, ?_⟩
    · apply Rat.intCast_injective
      have q1 : (((a : ℤ) * ((a : ℤ) + 1) : ℤ) : ℚ) = ((2 * t1 : ℤ) : ℚ) := by rw [h1]
      have q2 : (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℚ) = ((2 * t2 : ℤ) : ℚ) := by rw [h2]
      have q5 : ((((a : ℤ) - b) * ((a : ℤ) - b + 1) : ℤ) : ℚ) = ((2 * t5 : ℤ) : ℚ) := by rw [h5]
      push_cast at q1 q2 q5 ⊢
      grind
    · apply Rat.intCast_injective
      have q3 : (((a : ℤ) * ((a : ℤ) - 1) : ℤ) : ℚ) = ((2 * t3 : ℤ) : ℚ) := by rw [h3]
      have q4 : (((b : ℤ) * ((b : ℤ) + 1) : ℤ) : ℚ) = ((2 * t4 : ℤ) : ℚ) := by rw [h4]
      have q6 : ((((a : ℤ) - b) * ((a : ℤ) - b - 1) : ℤ) : ℚ) = ((2 * t6 : ℤ) : ℚ) := by rw [h6]
      push_cast at q3 q4 q6 ⊢
      grind
    · apply Rat.intCast_injective
      have q1 : (((a : ℤ) * ((a : ℤ) + 1) : ℤ) : ℚ) = ((2 * t1 : ℤ) : ℚ) := by rw [h1]
      have q2 : (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℚ) = ((2 * t2 : ℤ) : ℚ) := by rw [h2]
      have q3 : (((a : ℤ) * ((a : ℤ) - 1) : ℤ) : ℚ) = ((2 * t3 : ℤ) : ℚ) := by rw [h3]
      have q4 : (((b : ℤ) * ((b : ℤ) + 1) : ℤ) : ℚ) = ((2 * t4 : ℤ) : ℚ) := by rw [h4]
      push_cast at q1 q2 q3 q4 ⊢
      grind
  · intro S
    have hcq := OMA.X185229.cq S
    refine ⟨⟨HilbertTwoSystem.mk (universalChi S) ?_ ?_ (fun k => OMA.X185229.jump S k)⟩, ?_⟩
    · apply Rat.intCast_injective
      rw [OMA.X185229.hc, OMA.X185229.qc]
      push_cast
      grind
    · apply Rat.intCast_injective
      rw [OMA.X185229.hc', OMA.X185229.qc]
      push_cast
      grind
    · intro H n
      exact ⟨OMA.X185229.uniqH S H n, OMA.X185229.f24 S H n⟩
  · intro S
    obtain ⟨m, hm, hc⟩ := OMA.X185229.cl S
    refine ⟨⟨SurfaceHRRData.mk S.chiO S.K2 S.c2 S.noether (S.K2 - 2 * S.LK + S.L2)
      (S.K2 - S.LK) ⟨m, by omega⟩, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro H
      have a := H.equiv_jump 1
      have z : chiExcep S 1 = 0 := by
        unfold chiExcep
        rw [if_neg (by decide), if_pos rfl]
      have b : ((H.chiHilb 1 - H.chiHilb (1 - 2) : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
        rw [a, z]; simp
      have c := Rat.intCast_injective b
      rw [show (1 : ℤ) - 2 = -1 by decide] at c
      omega
    · intro T H HT h1 h2 h3 h4 n
      apply Rat.intCast_injective
      rw [OMA.X185229.hq S H n, OMA.X185229.hq T HT (-n)]
      rw [h1, h2, h3, h4]
      push_cast
      grind
  · refine ⟨?_, ?_⟩
    · intro S H dS n h1 h2
      rw [OMA.X185229.f24 S H n, h1, h2]
      grind
    · intro d
      refine ⟨?_, ?_⟩
      · obtain ⟨t, ht⟩ := OMA.X185229.d2 d
        exact ⟨SurfaceHRRData.mk 1 9 3 (by decide) (d * d) (-3 * d) ⟨t + d, by grind⟩,
          rfl, rfl, rfl, rfl⟩
      · intro S H h1 h2 h3 h4
        have h8 : ∀ n : ℤ, 8 * H.chiHilb n =
            (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
          intro n
          apply Rat.intCast_injective
          push_cast
          rw [OMA.X185229.hq, h1, h2, h3, h4]
          push_cast
          grind
        refine ⟨h8, ?_, ?_, ?_⟩
        · obtain ⟨t, ht⟩ := OMA.X185229.d2 (d + 1)
          have ht' : (d + 1) * (d + 2) = 2 * t := by grind
          rw [OMA.X185229.dv _ _ 2 (by decide) ht']
          have e : 8 * H.chiHilb (-d) = 8 * t := by rw [h8]; grind
          omega
        · have e : 8 * H.chiHilb (-d - 1) = 0 := by rw [h8]; grind
          omega
        · have e : 8 * H.chiHilb (-d - 2) = 0 := by rw [h8]; grind
          omega
  · refine ⟨?_, ?_⟩
    · intro S H n h1 h2 h3
      dsimp only
      obtain ⟨m, hm, hc⟩ := OMA.X185229.cl S
      have e8 : 8 * H.chiHilb n = (S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) := by
        apply Rat.intCast_injective
        push_cast
        rw [OMA.X185229.hq, h1, h2, h3]
        push_cast
        grind
      refine ⟨e8, ?_⟩
      rw [h3] at hm
      have hL : S.L2 = 2 * m := by omega
      have eq : (S.L2 - 2 * n * n) / 2 = m - n * n := by
        rw [hL, show 2 * m - 2 * n * n = 2 * (m - n * n) by grind]
        exact OMA.X185229.dv _ _ 2 (by decide) rfl
      rw [eq]
      obtain ⟨t, ht⟩ := OMA.X185229.d2 (m - n * n + 2)
      have ht' : (m - n * n + 3) * (m - n * n + 2) = 2 * t := by grind
      rw [OMA.X185229.dv _ _ 2 (by decide) ht']
      have e : 8 * H.chiHilb n = 8 * t := by rw [e8, hL]; grind
      omega
    · intro S H n h1 h2 h3
      apply Rat.intCast_injective
      push_cast
      rw [OMA.X185229.hq, h1, h2, h3]
      push_cast
      grind
