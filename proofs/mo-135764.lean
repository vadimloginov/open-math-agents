import OMAStatements.S_mo_135764
import Mathlib

-- Problem: mo-135764
-- Upstream: https://mathoverflow.net/questions/135764
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_135764 ContinuousAlternatingMap

namespace OMA.Aux_mo_135764

variable {n k : ℕ}

lemma contract (L : Coordinates n →L[ℂ] ℂ) (F : Coeff n (k+2))
    (h : alternatizeUncurryFin (L.smulRight F) = 0)
    (x : Coordinates n) (hx : L x = 1) :
    alternatizeUncurryFin (L.smulRight (F.curryLeft x)) = F := by
  ext v
  have e := DFunLike.congr_fun h (Fin.cons x v)
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ] at e
  have rem (i : Fin (k+2)) :
      i.succ.removeNth (Fin.cons x v : Fin (k+3) → Coordinates n) = Matrix.vecCons x (i.removeNth v) :=
    Fin.cons_comp_succ_succAbove x v i
  simp [rem, hx, pow_succ, Finset.sum_neg_distrib] at e
  rw [alternatizeUncurryFin_apply]
  simpa [curryLeft_apply_apply] using (sub_eq_zero.mp e).symm

lemma direction (j : Option (Fin n)) (a : Fin n → ℕ) (i : Fin n) (hi : a i ≠ 0) :
    ∃ x : Coordinates n, active j a x = x ∧ ‖x‖ ≤ 1 ∧ exponentForm a x = 1 := by
  let x : Coordinates n := Pi.single i (a i : ℂ)⁻¹
  refine ⟨x, ?_, ?_, ?_⟩
  · funext t
    by_cases ht : t = i
    · subst t
      simp [active, hi]
    · simp [active, x, Pi.single_eq_of_ne ht]
  · rw [show x = Pi.single i (a i : ℂ)⁻¹ from rfl, Pi.norm_single, norm_inv,
      Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
  · simp [exponentForm, x, Pi.single_apply,
      mul_ite, hi]

lemma vanish (j : Option (Fin n)) (a : Fin n → ℕ) (ha : ∀ i, a i = 0)
    (F : Coeff n (k+2)) (h : ∀ v, F v = F (fun l => active j a (v l))) :
    F = 0 := by
  ext v
  rw [h v]
  let u : Coordinates n := fun i => if j = some i then 1 else 0
  let c : Fin (k+2) → ℂ := fun l => j.elim 0 (v l)
  have e : (fun l => active j a (v l)) = fun l => c l • u := by
    funext l i
    cases j with
    | none => simp [active, ha, c, u]
    | some t =>
      by_cases ht : t = i
      · subst t
        simp [active, c, u]
      · simp [active, ha, c, u, ht]
  rw [e, F.map_smul_univ c (fun _ => u),
    F.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)]
  simp

end OMA.Aux_mo_135764

open OMA.Aux_mo_135764

theorem OMA.solution : type_of% @OMA.S_mo_135764.main := by
  intro n k j f hf hd
  have step (a : Fin n → ℕ) : ∃ G : Coeff n (k+1),
      (∀ v, G v = G (fun l => active j a (v l))) ∧ ‖G‖ ≤ ‖f a‖ ∧
      alternatizeUncurryFin ((exponentForm a).smulRight G) = f a := by
    by_cases ha : ∀ i, a i = 0
    · refine ⟨0, ?_⟩
      rw [vanish j a ha (f a) (hf.1 a)]
      simp
      ext v
      simp [alternatizeUncurryFin_apply]
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    obtain ⟨x, hx, hn, he⟩ := direction j a i hi
    refine ⟨(f a).curryLeft x, ?_, ?_, contract _ _ (congrFun hd a) x he⟩
    · intro v
      rw [curryLeft_apply_apply, curryLeft_apply_apply, hf.1 a (Matrix.vecCons x v)]
      congr 1
      funext l
      cases l using Fin.cases with
      | zero => exact hx
      | succ l => rfl
    · exact ((f a).curryLeft.le_opNorm x).trans (by
        rw [norm_curryLeft]
        exact mul_le_of_le_one_right (norm_nonneg _) hn)
  choose g hg using step
  obtain ⟨r, hr, hs⟩ := hf.2
  refine ⟨g, ⟨fun a => (hg a).1, r, hr, ?_⟩, funext fun a => (hg a).2.2⟩
  exact Summable.of_nonneg_of_le (fun a => by positivity)
    (fun a => mul_le_mul_of_nonneg_right (hg a).2.1 (by positivity)) hs
