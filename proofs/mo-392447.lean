import OMAStatements.S_mo_392447
import Mathlib

-- Problem: mo-392447
-- Upstream: https://mathoverflow.net/questions/392447
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Topology


namespace MO392447

noncomputable def g (c : ℕ) : ℝ := if Even c then -(2 / (c : ℝ)) else 0

def j (k : ℕ) : ℕ :=
  if k % 3 = 0 then 4 * (k / 3) + 1 else if k % 3 = 1 then 4 * (k / 3) + 3 else 2 * (k / 3) + 2

noncomputable def b (k : ℕ) : ℝ := g (j k) - g (j k + 1)

lemma j_pos (k : ℕ) : 0 < j k := by unfold j; split_ifs <;> omega

lemma j_inj : Function.Injective j := by
  intro p q h
  unfold j at h
  split_ifs at h <;> omega

lemma j_surj (c : ℕ) (hc : 0 < c) : ∃ k, j k = c := by
  rcases (by omega : c % 2 = 0 ∨ c % 4 = 1 ∨ c % 4 = 3) with h | h | h
  · refine ⟨3 * (c / 2 - 1) + 2, ?_⟩
    unfold j; split_ifs <;> omega
  · refine ⟨3 * (c / 4), ?_⟩
    unfold j; split_ifs <;> omega
  · refine ⟨3 * (c / 4) + 1, ?_⟩
    unfold j; split_ifs <;> omega

lemma g_even (m : ℕ) : g (2 * m) = -(1 / (m : ℝ)) := by
  unfold g
  rw [if_pos (even_two_mul m)]
  push_cast
  rw [← div_div, div_self (two_ne_zero)]

lemma g_odd (m : ℕ) : g (2 * m + 1) = 0 := by
  unfold g
  rw [if_neg]
  rw [Nat.not_even_iff_odd]
  exact ⟨m, rfl⟩

lemma d_ne (c : ℕ) (hc : 0 < c) : g c - g (c + 1) ≠ 0 := by
  rcases Nat.even_or_odd' c with ⟨m, h | h⟩
  · have hm : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    rw [h, g_even, g_odd]
    have : 0 < 1 / (m : ℝ) := by positivity
    intro h; linarith
  · rw [h, g_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, g_even]
    have : 0 < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    intro h; linarith

lemma b0 (n : ℕ) : b (3 * n) = 1 / (2 * n + 1 : ℝ) := by
  have : j (3 * n) = 2 * (2 * n) + 1 := by unfold j; split_ifs <;> omega
  rw [b, this, g_odd, show 2 * (2 * n) + 1 + 1 = 2 * (2 * n + 1) by ring, g_even]
  push_cast; ring

lemma b1 (n : ℕ) : b (3 * n + 1) = 1 / (2 * n + 2 : ℝ) := by
  have : j (3 * n + 1) = 2 * (2 * n + 1) + 1 := by unfold j; split_ifs <;> omega
  rw [b, this, g_odd, show 2 * (2 * n + 1) + 1 + 1 = 2 * (2 * n + 2) by ring, g_even]
  push_cast; ring

lemma b2 (n : ℕ) : b (3 * n + 2) = -(1 / (n + 1 : ℝ)) := by
  have : j (3 * n + 2) = 2 * (n + 1) := by unfold j; split_ifs <;> omega
  rw [b, this, g_odd, g_even]
  push_cast; ring

noncomputable def h (n : ℕ) : ℝ := (harmonic (2 * n) : ℝ) - (harmonic n : ℝ)

lemma sum3 (n : ℕ) : ∑ k ∈ Finset.range (3 * n), b k = h n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, b0, show 3 * n + 1 + 1 = 3 * n + 2 by ring, b1, b2]
    unfold h
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    have e : (2 * (n : ℝ) + 1 + 1) = 2 * n + 2 := by ring
    rw [e]
    simp only [one_div]
    ring

lemma h_lim : Tendsto h atTop (𝓝 (Real.log 2)) := by
  have t1 := Real.tendsto_harmonic_sub_log
  have t2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have t3 := ((t1.comp t2).sub t1).add_const (Real.log 2)
  rw [sub_self, zero_add] at t3
  refine t3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp, h]
  push_cast
  rw [Real.log_mul two_ne_zero hn']
  ring

lemma b_lim : Tendsto (fun N => ∑ k ∈ Finset.range N, b k) atTop (𝓝 (Real.log 2)) := by
  have d : Tendsto (fun N : ℕ => N / 3) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have l1 := h_lim.comp d
  have l2 : Tendsto (fun N : ℕ => h (N / 3) + 2 * (1 / (((N / 3 : ℕ) : ℝ) + 1))) atTop
      (𝓝 (Real.log 2)) := by
    have := l1.add (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp d).const_mul 2)
    simpa [Function.comp_def] using this
  have key : ∀ N : ℕ, h (N / 3) ≤ ∑ k ∈ Finset.range N, b k ∧
      ∑ k ∈ Finset.range N, b k ≤ h (N / 3) + 2 * (1 / (((N / 3 : ℕ) : ℝ) + 1)) := by
    intro N
    generalize hn : N / 3 = n
    have p0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have q0 : 0 < 1 / (2 * n + 1 : ℝ) := by positivity
    have q1 : 0 < 1 / (2 * n + 2 : ℝ) := by positivity
    have q2 : 1 / (2 * n + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have q3 : 1 / (2 * n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rcases (by omega : N = 3 * n ∨ N = 3 * n + 1 ∨ N = 3 * n + 1 + 1) with e | e | e
    · rw [e, sum3]; constructor <;> linarith
    · rw [e, Finset.sum_range_succ, sum3, b0]; constructor <;> linarith
    · rw [e, Finset.sum_range_succ, Finset.sum_range_succ, sum3, b0, b1]
      constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2 (fun N => (key N).1) (fun N => (key N).2)

lemma cut_lim (c : ℕ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, b k * (if c + 1 ≤ j k then (1 : ℝ) else 0))
    atTop (𝓝 (g (c + 1) + Real.log 2)) := by
  induction c with
  | zero =>
    have e : g (0 + 1) = 0 := g_odd 0
    rw [e, zero_add (Real.log 2)]
    refine b_lim.congr fun N => Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (by have := j_pos k; omega), mul_one]
  | succ c ih =>
    obtain ⟨m, hm⟩ := j_surj (c + 1) (Nat.succ_pos c)
    have s : HasSum (fun k => if k = m then b m else 0) (b m) := hasSum_ite_eq m (b m)
    have := ih.sub s.tendsto_sum_nat
    have e : g (c + 1) + Real.log 2 - b m = g (c + 1 + 1) + Real.log 2 := by
      rw [b, hm]; ring
    rw [e] at this
    refine this.congr fun N => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = m
    · subst hk
      rw [if_pos rfl, if_pos hm.ge, if_neg (by omega)]; ring
    · have : j k ≠ c + 1 := fun h' => hk (j_inj (h'.trans hm.symm))
      rw [if_neg hk]
      by_cases h2 : c + 1 ≤ j k
      · rw [if_pos h2, if_pos (by omega)]; ring
      · rw [if_neg h2, if_neg (by omega)]; ring

noncomputable def F (t : ℝ) : ℝ := g ⌈t⁻¹⌉₊

lemma F_nonpos {t : ℝ} (ht : t ≤ 0) : F t = 0 := by
  have : ⌈t⁻¹⌉₊ = 0 := Nat.ceil_eq_zero.2 (inv_nonpos.2 ht)
  simp [F, this, g]

lemma F_bound (t : ℝ) : |F t| ≤ 2 * |t| := by
  rcases le_or_gt t 0 with ht | ht
  · rw [F_nonpos ht, abs_zero]; positivity
  · unfold F g
    split_ifs
    · have h1 : t⁻¹ ≤ (⌈t⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have h0 : 0 < t⁻¹ := inv_pos.2 ht
      have h2 : ((⌈t⁻¹⌉₊ : ℝ))⁻¹ ≤ t := inv_le_of_inv_le₀ ht h1
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_pos ht, div_eq_mul_inv]
      linarith
    · rw [abs_zero]; positivity

lemma ceil_low {t : ℝ} (ht : 0 < t) : ((⌈t⁻¹⌉₊ - 1 : ℕ) : ℝ) < t⁻¹ := by
  have hc : 0 < ⌈t⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 ht)
  exact Nat.lt_ceil.1 (by omega)

lemma F_right {t : ℝ} (ht : 0 < t) : Tendsto F (𝓝[>] t) (𝓝 (F t)) := by
  have hc : ⌈t⁻¹⌉₊ ≠ 0 := (Nat.ceil_pos.2 (inv_pos.2 ht)).ne'
  have c1 : ∀ᶠ s in 𝓝[>] t, ((⌈t⁻¹⌉₊ - 1 : ℕ) : ℝ) < s⁻¹ :=
    ((continuousAt_inv₀ ht.ne').tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (ceil_low ht))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [c1, self_mem_nhdsWithin] with s h1 h2
  have h3 : s⁻¹ ≤ t⁻¹ := inv_anti₀ ht (le_of_lt h2)
  unfold F
  rw [(Nat.ceil_eq_iff hc).2 ⟨h1, h3.trans (Nat.le_ceil _)⟩]

lemma F_at (c : ℕ) : F ((c : ℝ)⁻¹) = g c := by
  unfold F; rw [inv_inv, Nat.ceil_natCast]

lemma F_left (c : ℕ) (hc : 0 < c) : Tendsto F (𝓝[<] ((c : ℝ)⁻¹)) (𝓝 (g (c + 1))) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hp : (0 : ℝ) < (c : ℝ)⁻¹ := inv_pos.2 hc'
  have c1 : ∀ᶠ s in 𝓝[<] ((c : ℝ)⁻¹), s⁻¹ < (c : ℝ) + 1 := by
    refine ((continuousAt_inv₀ hp.ne').tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds ?_)
    rw [inv_inv]; linarith
  have c2 : ∀ᶠ s in 𝓝[<] ((c : ℝ)⁻¹), 0 < s := nhdsWithin_le_nhds (lt_mem_nhds hp)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [c1, c2, self_mem_nhdsWithin] with s h1 h0 h2
  have h3 : (c : ℝ) < s⁻¹ := (lt_inv_comm₀ hc' h0).2 h2
  unfold F
  rw [(Nat.ceil_eq_iff (Nat.succ_ne_zero c)).2 ⟨by simpa using h3, by push_cast; exact h1.le⟩]

lemma F_cont {t : ℝ} (ht : t ∉ Set.range fun k => ((j k : ℕ) : ℝ)⁻¹) : ContinuousAt F t := by
  rcases lt_trichotomy t 0 with h0 | h0 | h0
  · refine (tendsto_const_nhds (x := F t)).congr' ?_
    filter_upwards [gt_mem_nhds h0] with s hs
    rw [F_nonpos h0.le, F_nonpos (le_of_lt hs)]
  · subst h0
    unfold ContinuousAt
    rw [F_nonpos le_rfl]
    refine squeeze_zero_norm (fun s => F_bound s) ?_
    have : Continuous fun s : ℝ => 2 * |s| := by fun_prop
    simpa using this.tendsto 0
  · have hc : 0 < ⌈t⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 h0)
    have hne : t⁻¹ ≠ (⌈t⁻¹⌉₊ : ℝ) := by
      intro h
      obtain ⟨k, hk⟩ := j_surj _ hc
      refine ht ⟨k, ?_⟩
      simp only
      rw [hk, ← h, inv_inv]
    have hlt : t⁻¹ < (⌈t⁻¹⌉₊ : ℝ) := lt_of_le_of_ne (Nat.le_ceil _) hne
    have ci := (continuousAt_inv₀ h0.ne').tendsto
    refine (tendsto_const_nhds (x := F t)).congr' ?_
    filter_upwards [ci.eventually (lt_mem_nhds (ceil_low h0)), ci.eventually (gt_mem_nhds hlt)]
      with s h1 h2
    unfold F
    rw [(Nat.ceil_eq_iff hc.ne').2 ⟨h1, h2.le⟩]

end MO392447

theorem OMA.solution : type_of% @OMA.S_mo_392447.main := by
  open MO392447 in
  refine ⟨fun k => ((j k : ℕ) : ℝ)⁻¹, b, F, ?_, ?_, fun t ht => F_cont ht, ?_⟩
  · intro p q h
    exact MO392447.j_inj (by exact_mod_cast inv_injective h)
  · intro k
    have hp : (0 : ℝ) < ((MO392447.j k : ℕ) : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast MO392447.j_pos k)
    refine ⟨hp, MO392447.d_ne _ (MO392447.j_pos k), ?_, MO392447.F_right hp⟩
    have e : MO392447.F (((MO392447.j k : ℕ) : ℝ)⁻¹) - MO392447.b k
        = MO392447.g (MO392447.j k + 1) := by
      rw [MO392447.F_at, MO392447.b]; ring
    simp only [e]
    exact MO392447.F_left _ (MO392447.j_pos k)
  · intro t
    rcases le_or_gt t 0 with ht | ht
    · rw [if_neg (not_lt.2 ht), MO392447.F_nonpos ht, add_zero]
      refine tendsto_const_nhds.congr fun N => ?_
      unfold OMA.S_mo_392447.partialSum
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      have hp : (0 : ℝ) < ((MO392447.j k : ℕ) : ℝ)⁻¹ :=
        inv_pos.2 (by exact_mod_cast MO392447.j_pos k)
      unfold OMA.S_mo_392447.heaviside
      rw [if_neg (by linarith), mul_zero]
    · rw [if_pos ht]
      have hc : 0 < ⌈t⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 ht)
      have := MO392447.cut_lim (⌈t⁻¹⌉₊ - 1)
      rw [Nat.sub_add_cancel hc] at this
      refine this.congr fun N => ?_
      unfold OMA.S_mo_392447.partialSum
      refine Finset.sum_congr rfl fun k _ => ?_
      have hp : (0 : ℝ) < ((MO392447.j k : ℕ) : ℝ) := by exact_mod_cast MO392447.j_pos k
      unfold OMA.S_mo_392447.heaviside
      congr 1
      refine if_congr ?_ rfl rfl
      rw [Nat.ceil_le, sub_nonneg, inv_le_comm₀ ht hp]
