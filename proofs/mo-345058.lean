import OMAStatements.S_mo_345058
import Mathlib

-- Problem: mo-345058
-- Upstream: https://mathoverflow.net/questions/345058
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_345058

namespace OMA.Aux_mo_345058

lemma inc {p : ℝ} (hp : 2 ≤ p) : StrictMono (flux p) := by
  have pos : ∀ a b : ℝ, 0 ≤ a → a < b → flux p a < flux p b := by
    intro a b ha hab
    have hb := ha.trans_lt hab
    unfold flux
    rw [abs_of_nonneg ha, abs_of_pos hb]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab.le (sub_nonneg.mpr hp)) ha)
      (mul_lt_mul_of_pos_left hab (Real.rpow_pos_of_pos hb _))
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact pos a b ha hab
  by_cases hb : b ≤ 0
  · simpa [flux] using pos (-b) (-a) (neg_nonneg.mpr hb) (neg_lt_neg hab)
  exact lt_trans (mul_neg_of_pos_of_neg
    (Real.rpow_pos_of_pos (abs_pos.mpr (lt_of_not_ge ha).ne) _) (lt_of_not_ge ha))
    (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (lt_of_not_ge hb).ne') _) (lt_of_not_ge hb))

lemma strict (p a b : ℝ) (hp : 2 ≤ p) (h : a ≠ b) :
    0 < (flux p a - flux p b) * (a - b) := by
  rcases h.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (inc hp h)) (sub_neg.mpr h)
  · exact mul_pos (sub_pos.mpr (inc hp h)) (sub_pos.mpr h)

lemma nn (p a b : ℝ) (hp : 2 ≤ p) :
    0 ≤ (flux p a - flux p b) * (a - b) := by
  by_cases h : a = b
  · simp [h]
  exact (strict p a b hp h).le

end OMA.Aux_mo_345058

open OMA.Aux_mo_345058

theorem OMA.solution : type_of% @OMA.S_mo_345058.main := by
  refine ⟨strict, ?_⟩
  intro Ω inst μ n p q u v f Du Dv hp hq hu hv eu ev
  have hi := hu.sub hv
  have hz := (integral_sub hu hv).trans (sub_eq_zero.mpr (eu.trans ev.symm))
  have hd (x : Ω) (i : Fin n) := nn (p i) (Du i x) (Dv i x) (hp i)
  have hs (x : Ω) := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hd x i)
  have ht (x : Ω) := nn q (u x) (v x) hq
  have he := (integral_eq_zero_iff_of_nonneg (by
    intro x
    simp only [Pi.zero_apply, Pi.sub_apply, add_sub_add_comm, ← Finset.sum_sub_distrib,
      ← sub_mul]
    exact add_nonneg (hs x) (ht x)) hi).mp hz
  have hall : ∀ᵐ x ∂μ, u x = v x ∧ ∀ i, Du i x = Dv i x := by
    filter_upwards [he] with x hx
    simp only [Pi.zero_apply, Pi.sub_apply, add_sub_add_comm, ← Finset.sum_sub_distrib,
      ← sub_mul] at hx
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hs x) (ht x)).mp hx
    constructor
    · exact by_contra fun h => (strict _ _ _ hq h).ne h2.symm
    intro i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hd x j)).mp h1 i
      (Finset.mem_univ i)
    exact by_contra fun h => (strict _ _ _ (hp i) h).ne hi0.symm
  exact ⟨hall.mono fun _ h => h.1, fun i => hall.mono fun _ h => h.2 i⟩
