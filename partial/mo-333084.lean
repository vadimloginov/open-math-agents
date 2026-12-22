import OMAStatements.S_mo_333084
import Mathlib
-- ID: mo-333084
-- UTC: 2026-12-22T15:35:54Z
-- SHA: e29217e28bd16c23bc6bea72da010b84897f3eb9
-- Model: unknown

open OMA.S_mo_333084
open scoped BigOperators
set_option maxHeartbeats 1000000

-- A maximal linear code covers the space by balls of radius d - 1.
theorem OMA.partial_1 (δ : ℝ) (hδ : 0 < δ) (hhalf : δ < 1 / 2) (n : ℕ) (hn : 0 < n) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      (1 - binEntropy δ) * n ≤ (Module.finrank (ZMod 2) C : ℝ) ∧
      ∀ c ∈ C, c ≠ 0 → ⌈δ * n⌉₊ ≤ OMA.S_mo_333084.hammingDist c 0 := by
  classical
  let V := Fin n → ZMod 2
  let D := ⌈δ * n⌉₊
  let S : Set (Submodule (ZMod 2) V) :=
    {C | ∀ c ∈ C, c ≠ 0 → D ≤ OMA.S_mo_333084.hammingDist c 0}
  obtain ⟨C, hC, hmax⟩ := (Set.toFinite S).exists_maximal
    ⟨⊥, by intro c hc h; exact (h (by simpa using hc)).elim⟩
  refine ⟨C, ?_, hC⟩
  let T := Finset.univ.filter (fun x : V => OMA.S_mo_333084.hammingDist x 0 < D)
  have hz : (0 : V) ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show OMA.S_mo_333084.hammingDist (0 : V) 0 = 0 by simp [OMA.S_mo_333084.hammingDist, V]]
    exact Nat.ceil_pos.mpr (by positivity)
  have cover : Function.Surjective (fun z : C × ↥T => z.2.val - z.1.val) := by
    intro x
    by_contra miss
    have hx : C ⊔ Submodule.span (ZMod 2) {x} ∈ S := by
      intro c hc hne
      obtain ⟨y, hy, z, hz', rfl⟩ := Submodule.mem_sup.mp hc
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz'
      rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a with rfl | rfl
      · simp only [zero_smul, add_zero] at *
        exact hC y hy hne
      · rw [one_smul]
        by_contra! h
        exact miss ⟨(⟨y, hy⟩, ⟨y + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩),
          show y + x - y = x by abel⟩
    have hxc : x ∈ C := hmax hx le_sup_left
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
    exact miss ⟨(⟨-x, C.neg_mem hxc⟩, ⟨0, hz⟩), show (0 : V) - -x = x by simp⟩
  have count := Fintype.card_le_of_surjective _ cover
  rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥C),
    Fintype.card_coe, ZMod.card] at count
  change Fintype.card (Fin n → ZMod 2) ≤ _ at count
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at count
  let w := fun (_ : Fin n) (x : ZMod 2) => if x ≠ 0 then δ else 1 - δ
  have hp (i : Fin n) (x : ZMod 2) : 0 < w i x := by unfold w; split <;> linarith
  have mass : (∑ x : V, ∏ i, w i (x i)) = 1 := by
    rw [← Fintype.prod_sum w]
    have hw (i : Fin n) : ∑ x, w i x = 1 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      simp [w]
    simp [hw]
  let L := δ * Real.log δ + (1 - δ) * Real.log (1 - δ)
  have vol : (T.card : ℝ) * Real.exp (n * L) ≤ 1 := by
    calc
      _ = ∑ _x ∈ T, Real.exp (n * L) := by simp
      _ ≤ ∑ x ∈ T, ∏ i, w i (x i) := by
        apply Finset.sum_le_sum
        intro x hx
        have hwt := Nat.lt_ceil.mp (Finset.mem_filter.mp hx).2
        rw [← Real.le_log_iff_exp_le (Finset.prod_pos fun i _ => hp i (x i)),
          Real.log_prod (fun i _ => (hp i (x i)).ne')]
        have hw (i : Fin n) : Real.log (w i (x i)) = Real.log (1 - δ) +
            (if x i ≠ 0 then (1 : ℝ) else 0) * (Real.log δ - Real.log (1 - δ)) := by
          unfold w; split <;> ring
        simp_rw [hw]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [OMA.S_mo_333084.hammingDist, Pi.zero_apply] at hwt
        unfold L
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hwt.le)
          (sub_nonpos.mpr (Real.log_le_log hδ (by linarith : δ ≤ 1 - δ)))]
      _ ≤ 1 := mass ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun x _ _ => (Finset.prod_pos fun i _ => hp i (x i)).le)
  let k := Module.finrank (ZMod 2) C
  have hc : (2 : ℝ)^n ≤ 2^k * (T.card : ℝ) := by exact_mod_cast count
  have hh : (2 : ℝ)^n * Real.exp (n * L) ≤ 2^k := by
    calc
      _ ≤ (2^k * (T.card : ℝ)) * Real.exp (n * L) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) vol
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    Real.log_pow] at hl
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  change (1 - binEntropy δ) * n ≤ (k : ℝ)
  rw [← mul_le_mul_iff_left₀ h2]
  unfold binEntropy
  unfold L at hl
  field_simp
  linarith

-- This yields one decoder for all block lengths. The choice of codes and
-- decoder does not yet provide a polynomial-time TM2 implementation.
theorem OMA.partial_2 (δ : ℝ) (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    ∃ (C : ∀ n : ℕ, Submodule (ZMod 2) (Fin n → ZMod 2)) (dec : List Bool → List Bool),
      ∀ n : ℕ, 0 < n →
        (1 - binEntropy δ) * n ≤ (Module.finrank (ZMod 2) (C n) : ℝ) ∧
        (∀ c ∈ C n, c ≠ 0 → ⌈δ * n⌉₊ ≤ OMA.S_mo_333084.hammingDist c 0) ∧
        (∀ c ∈ C n, ∀ y, 2 * OMA.S_mo_333084.hammingDist y c < ⌈δ * n⌉₊ →
          dec (encodeWord y) = encodeWord c) := by
  classical
  choose! C hC using OMA.partial_1 δ hδ hhalf
  let R (l k : List Bool) := ∃ n : ℕ, 0 < n ∧ ∃ c ∈ C n, ∃ y : Fin n → ZMod 2,
    2 * OMA.S_mo_333084.hammingDist y c < ⌈δ * n⌉₊ ∧ encodeWord y = l ∧ encodeWord c = k
  let dec := fun l => if h : ∃ k, R l k then h.choose else []
  refine ⟨C, dec, fun n hn => ⟨(hC n hn).1, (hC n hn).2, ?_⟩⟩
  intro c hc y hy
  have hex : ∃ k, R (encodeWord y) k := ⟨_, n, hn, c, hc, y, hy, rfl, rfl⟩
  have hr : R (encodeWord y) (dec (encodeWord y)) := by
    unfold dec
    rw [dif_pos hex]
    exact hex.choose_spec
  obtain ⟨m, _, b, hb, z, hz, he, hk⟩ := hr
  have hmn : m = n := by simpa [encodeWord] using congrArg List.length he
  subst m
  have hzy : z = y := by
    unfold encodeWord at he
    have hh := List.ofFn_injective he
    funext j
    exact (show ∀ u v : ZMod 2, decide (u = 1) = decide (v = 1) → u = v by decide)
      _ _ (congrFun hh j)
  subst z
  rw [← hk]
  congr 1
  by_contra hne
  have hd := (hC n hn).2 _ ((C n).sub_mem hb hc) (sub_ne_zero.mpr hne)
  have heq : OMA.S_mo_333084.hammingDist (b - c) 0 = _root_.hammingDist b c := by
    simp [OMA.S_mo_333084.hammingDist, _root_.hammingDist, sub_eq_zero]
  rw [heq] at hd
  change 2 * _root_.hammingDist y c < _ at hy
  change 2 * _root_.hammingDist y b < _ at hz
  have := hammingDist_triangle_left b c y
  omega

#print axioms OMA.partial_1
#print axioms OMA.partial_2
