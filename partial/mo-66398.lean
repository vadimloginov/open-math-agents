import OMAStatements.S_mo_66398
import Mathlib

-- ID: mo-66398
-- UTC: 2026-12-22T17:22:05Z
-- SHA: 7703972a9561b1d8e3ac2e6b805d1dbf4537de72
-- Model: unknown
-- It remains to construct a complete WLD space without c₀ with this norm geometry.
open Set OMA.S_mo_66398

theorem OMA.partial_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, ∃ p q : E →L[ℝ] ℝ, p ≠ q ∧ p x = ‖x‖ ∧ q x = ‖x‖ ∧
      ∀ y, p y ≤ ‖y‖ ∧ q y ≤ ‖y‖) : ¬ WeakAsplund E := by
  intro hw
  obtain ⟨D, _, _, hd, hs⟩ := hw univ (fun x => ‖x‖) isOpen_univ
    (convexOn_norm convex_univ) continuous_norm.continuousOn
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx, hD⟩ := mem_closure_iff.mp (hd (mem_univ a)) U ho ha
  obtain ⟨L, hL⟩ := hs x hD
  obtain ⟨p,q,hpq,hp,hq,hb⟩ := h x hx
  have uniq (f : E →L[ℝ] ℝ) (hf : f x = ‖x‖) (hb' : ∀ y, f y ≤ ‖y‖) : f = L := by
    ext v
    have hm : IsLocalMin (fun t : ℝ => ‖x + t • v‖ - (f x + t * f v)) 0 := by
      filter_upwards with t
      simp only [zero_smul, add_zero, zero_mul, hf, sub_self]
      have ht := hb' (x + t • v)
      rw [map_add, map_smul, smul_eq_mul, hf] at ht
      exact sub_nonneg.mpr ht
    have hv : HasDerivAt (fun t : ℝ => ‖x + t • v‖) (L v) 0 := hL v
    have hz := hm.hasDerivAt_eq_zero (hv.sub (((hasDerivAt_id' (0 : ℝ)).mul_const (f v)).const_add (f x)))
    simpa using (sub_eq_zero.mp hz).symm
  exact hpq ((uniq p hp fun y => (hb y).1).trans (uniq q hq fun y => (hb y).2).symm)
