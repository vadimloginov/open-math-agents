import OMAReductions.R_OeisA120424_conjecture1_R3
import Mathlib

-- Step OeisA120424.conjecture1.R3.H1: hypothesis H1 of reduction OeisA120424.conjecture1.R3 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA120424 (a f)
open Filter Finset
open scoped Topology


namespace OMA.AuxStep

noncomputable def ms : ℕ → List ℝ
  | 0 => [0]
  | n + 1 =>
    (ms n).map (fun z => -z / 2) ++
    (ms n).map (fun z => (2 - z) / (16 + z))

noncomputable def mm (n : ℕ) : ℝ :=
  ((ms n).map (fun z => Real.log ((16 + z) / 6))).sum / (2 : ℝ) ^ n

noncomputable def avg (n : ℕ) (h : ℝ → ℝ) : ℝ := ((ms n).map h).sum / (2 : ℝ) ^ n

noncomputable def T (h : ℝ → ℝ) (z : ℝ) : ℝ := (h (-z / 2) + h ((2 - z) / (16 + z))) / 2

theorem sum_avg2 (l : List ℝ) (p q : ℝ → ℝ) :
    (l.map (fun z => (p z + q z) / 2)).sum = ((l.map p).sum + (l.map q).sum) / 2 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem avg_succ (n : ℕ) (h : ℝ → ℝ) : avg (n + 1) h = avg n (T h) := by
  unfold avg T
  rw [ms, List.map_append, List.sum_append, List.map_map, List.map_map, sum_avg2]
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  rfl

theorem avg_zero_iter (n : ℕ) : ∀ h : ℝ → ℝ, avg n h = (T^[n] h) 0 := by
  induction n with
  | zero => intro h; simp [avg, ms]
  | succ n ih => intro h; rw [avg_succ, ih, Function.iterate_succ_apply]

theorem avg_add (m n : ℕ) : ∀ h : ℝ → ℝ, avg (m + n) h = avg m (T^[n] h) := by
  induction m with
  | zero => intro h; rw [zero_add, avg_zero_iter, avg_zero_iter]; rfl
  | succ m ih =>
    intro h
    rw [show m + 1 + n = (m + n) + 1 by omega, avg_succ, ih, avg_succ,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem g1mem (z : ℝ) (h1 : -1/2 ≤ z) (h2 : z ≤ 1/2) : -1/2 ≤ -z/2 ∧ -z/2 ≤ 1/2 := by
  constructor <;> linarith

theorem g2mem (z : ℝ) (h1 : -1/2 ≤ z) (h2 : z ≤ 1/2) :
    -1/2 ≤ (2 - z)/(16 + z) ∧ (2 - z)/(16 + z) ≤ 1/2 := by
  have hp : 0 < 16 + z := by linarith
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith

theorem ms_mem (n : ℕ) : ∀ z ∈ ms n, -1/2 ≤ z ∧ z ≤ 1/2 := by
  induction n with
  | zero => intro z hz; simp [ms] at hz; subst hz; norm_num
  | succ n ih =>
    intro z hz
    rw [ms, List.mem_append, List.mem_map, List.mem_map] at hz
    rcases hz with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact g1mem a (ih a ha).1 (ih a ha).2
    · exact g2mem a (ih a ha).1 (ih a ha).2

theorem ms_len (n : ℕ) : (ms n).length = 2 ^ n := by
  induction n with
  | zero => simp [ms]
  | succ n ih => rw [ms]; simp [ih, pow_succ]; ring

theorem g2lip (z w : ℝ) (hz1 : -1/2 ≤ z) (hz2 : z ≤ 1/2) (hw1 : -1/2 ≤ w) (hw2 : w ≤ 1/2) :
    |(2 - z)/(16 + z) - (2 - w)/(16 + w)| ≤ |z - w| / 2 := by
  have hpz : 0 < 16 + z := by linarith
  have hpw : 0 < 16 + w := by linarith
  have e : (2 - z)/(16 + z) - (2 - w)/(16 + w) = 18 * (w - z) / ((16 + z) * (16 + w)) := by
    field_simp; ring
  have hp : 36 ≤ (16 + z) * (16 + w) := by nlinarith
  have hpos : 0 < (16 + z) * (16 + w) := by positivity
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_sub_comm w z]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 18)]
  nlinarith [mul_nonneg (abs_nonneg (z - w)) (sub_nonneg.2 hp)]

theorem logdiff (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log x - Real.log y ≤ |x - y| := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hx0.ne' hy0.ne'] at h1
  have h2 : x / y - 1 = (x - y) / y := by field_simp
  rw [h2] at h1
  have h3 : (x - y) / y ≤ |x - y| := by
    rw [div_le_iff₀ hy0]
    nlinarith [le_abs_self (x - y), abs_nonneg (x - y)]
  linarith

theorem Flip (z w : ℝ) (hz1 : -1/2 ≤ z) (hz2 : z ≤ 1/2) (hw1 : -1/2 ≤ w) (hw2 : w ≤ 1/2) :
    |Real.log ((16 + z) / 6) - Real.log ((16 + w) / 6)| ≤ 1 * |z - w| := by
  have hz0 : 0 < 16 + z := by linarith
  have hw0 : 0 < 16 + w := by linarith
  rw [Real.log_div hz0.ne' (by norm_num), Real.log_div hw0.ne' (by norm_num)]
  have a := logdiff (16 + z) (16 + w) (by linarith) (by linarith)
  have b := logdiff (16 + w) (16 + z) (by linarith) (by linarith)
  have e1 : |16 + z - (16 + w)| = |z - w| := by congr 1; ring
  have e2 : |16 + w - (16 + z)| = |z - w| := by rw [abs_sub_comm]; congr 1
  rw [abs_le]
  constructor <;> linarith

theorem Tlip (h : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hh : ∀ z w : ℝ, -1/2 ≤ z → z ≤ 1/2 → -1/2 ≤ w → w ≤ 1/2 → |h z - h w| ≤ L * |z - w|) :
    ∀ z w : ℝ, -1/2 ≤ z → z ≤ 1/2 → -1/2 ≤ w → w ≤ 1/2 →
      |T h z - T h w| ≤ (L / 2) * |z - w| := by
  intro z w hz1 hz2 hw1 hw2
  have m1 := g1mem z hz1 hz2
  have m2 := g2mem z hz1 hz2
  have n1 := g1mem w hw1 hw2
  have n2 := g2mem w hw1 hw2
  have A := hh _ _ m1.1 m1.2 n1.1 n1.2
  have B := hh _ _ m2.1 m2.2 n2.1 n2.2
  have C := g2lip z w hz1 hz2 hw1 hw2
  have D : |-z / 2 - -w / 2| = |z - w| / 2 := by
    rw [show -z / 2 - -w / 2 = -(z - w) / 2 by ring, abs_div, abs_neg]; norm_num
  rw [D] at A
  have B' : L * |(2 - z)/(16 + z) - (2 - w)/(16 + w)| ≤ L * (|z - w| / 2) :=
    mul_le_mul_of_nonneg_left C hL
  have e : T h z - T h w = ((h (-z / 2) - h (-w / 2)) + (h ((2 - z) / (16 + z)) - h ((2 - w) / (16 + w)))) / 2 := by
    unfold T; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have := abs_add_le (h (-z / 2) - h (-w / 2)) (h ((2 - z) / (16 + z)) - h ((2 - w) / (16 + w)))
  nlinarith

theorem iter_lip (m : ℕ) : ∀ z w : ℝ, -1/2 ≤ z → z ≤ 1/2 → -1/2 ≤ w → w ≤ 1/2 →
    |(T^[m] (fun z => Real.log ((16 + z) / 6))) z - (T^[m] (fun z => Real.log ((16 + z) / 6))) w|
      ≤ (1 / 2) ^ m * |z - w| := by
  induction m with
  | zero => intro z w a b c d; simpa using Flip z w a b c d
  | succ m ih =>
    rw [Function.iterate_succ']
    intro z w a b c d
    have := Tlip _ ((1/2)^m) (by positivity) ih z w a b c d
    have e : (1 / 2 : ℝ) ^ (m + 1) = (1/2)^m / 2 := by rw [pow_succ]; ring
    rw [e]; exact this

theorem list_bound (l : List ℝ) (k : ℝ → ℝ) (B : ℝ) (hB : ∀ z ∈ l, |k z - k 0| ≤ B) :
    |(l.map k).sum - l.length * k 0| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hB x (by simp)
    have h2 := ih (fun z hz => hB z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have : k x + (l.map k).sum - ((l.length : ℝ) + 1) * k 0 = (k x - k 0) + ((l.map k).sum - l.length * k 0) := by ring
    rw [this]
    have := abs_add_le (k x - k 0) ((l.map k).sum - l.length * k 0)
    nlinarith

theorem avg_close (n m : ℕ) :
    |avg (n + m) (fun z => Real.log ((16 + z) / 6)) - avg m (fun z => Real.log ((16 + z) / 6))|
      ≤ (1 / 2) ^ m := by
  rw [avg_add, avg_zero_iter m]
  set k := T^[m] (fun z => Real.log ((16 + z) / 6)) with hk
  have hb := list_bound (ms n) k ((1/2)^m * (1/2)) (by
    intro z hz
    have := iter_lip m z 0 (ms_mem n z hz).1 (ms_mem n z hz).2 (by norm_num) (by norm_num)
    have h0 : |z - 0| ≤ 1/2 := by
      rw [sub_zero, abs_le]; constructor <;> linarith [(ms_mem n z hz).1, (ms_mem n z hz).2]
    calc |k z - k 0| ≤ (1/2)^m * |z - 0| := this
      _ ≤ (1/2)^m * (1/2) := by gcongr)
  rw [ms_len] at hb
  have hp : (0:ℝ) < 2 ^ n := by positivity
  unfold avg
  have e : ((ms n).map k).sum / 2 ^ n - k 0 = (((ms n).map k).sum - (2 : ℝ) ^ n * k 0) / 2 ^ n := by
    field_simp
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  push_cast at hb
  have : (1 / 2 : ℝ) ^ m * (1 / 2) * 2 ^ n ≤ (1 / 2) ^ m * 2 ^ n := by
    have : (0:ℝ) ≤ (1/2)^m * 2^n := by positivity
    nlinarith
  linarith

theorem mm_eq (n : ℕ) : mm n = avg n (fun z => Real.log ((16 + z) / 6)) := rfl

theorem avg_lower (n : ℕ) : Real.log (15.5 / 6) ≤ avg n (fun z => Real.log ((16 + z) / 6)) := by
  unfold avg
  have hp : (0:ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ hp]
  have : ∀ l : List ℝ, (∀ z ∈ l, -1/2 ≤ z) →
      (l.length : ℝ) * Real.log (15.5 / 6) ≤ (l.map (fun z => Real.log ((16 + z) / 6))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have h1 := h x (by simp)
      have h2 := ih (fun z hz => h z (by simp [hz]))
      have : Real.log (15.5 / 6) ≤ Real.log ((16 + x) / 6) :=
        Real.log_le_log (by norm_num) (by linarith)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have := this (ms n) (fun z hz => (ms_mem n z hz).1)
  rw [ms_len] at this
  push_cast at this
  linarith

theorem main_aux : ∃ γ : ℝ, 0 < γ ∧ Filter.Tendsto mm Filter.atTop (nhds γ) := by
  have hc : CauchySeq mm := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq, mm_eq, mm_eq, add_comm]
    calc _ ≤ (1/2:ℝ)^N := by
          have := avg_close k N
          exact (by simpa [abs_sub_comm] using this)
      _ < ε := hN
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨γ, ?_, hγ⟩
  have hlow : Real.log (15.5 / 6) ≤ γ :=
    ge_of_tendsto hγ (Filter.Eventually.of_forall (fun n => by rw [mm_eq]; exact avg_lower n))
  have : 0 < Real.log (15.5 / 6) := Real.log_pos (by norm_num)
  linarith

theorem main_gen (S : ℕ → List ℝ) (h0 : S 0 = [0])
    (hs : ∀ n, S (n + 1) = (S n).map (fun z => -z / 2) ++
      (S n).map (fun z => (2 - z) / (16 + z))) :
    ∃ γ : ℝ, 0 < γ ∧ Filter.Tendsto
      (fun n : ℕ => ((S n).map (fun z => Real.log ((16 + z) / 6))).sum / (2 : ℝ) ^ n)
      Filter.atTop (nhds γ) := by
  have hS : S = ms := by
    funext n
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [hs, ih]; rfl
  subst hS
  exact main_aux

end OMA.AuxStep

theorem OMA.solution : OMA.R_OeisA120424_conjecture1_R3.H1 := by
  unfold OMA.R_OeisA120424_conjecture1_R3.H1
  exact OMA.AuxStep.main_gen _ rfl (fun n => rfl)
