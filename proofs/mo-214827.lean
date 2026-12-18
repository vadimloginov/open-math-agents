import OMAStatements.S_mo_214827
import Mathlib

-- Problem: mo-214827
-- Upstream: https://mathoverflow.net/questions/214827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_214827 in
theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v t s r
    constructor
    · unfold incidence
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by linear_combination h2, by linear_combination h3 + s*h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by subst h1 h2; ring, by rw [h1]; ring, by rw [h2, h1]; ring⟩
    · unfold incidence
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by linear_combination -h3, by linear_combination -h2 - r*h3⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by subst h1 h2; ring, by rw [h2, h1]; ring, by rw [h1]; ring⟩
  · intro R _ u v t h e0 huv
    refine ⟨by linear_combination e0, ?_, ?_, ?_⟩
    · intro k hk
      refine ⟨huv, by linear_combination u*hk, by linear_combination k*huv + (t-2)*hk⟩
    · intro k hk
      refine ⟨huv, by linear_combination -t*hk - k*huv, by linear_combination -v*hk⟩
    · rintro a b c d ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
      linear_combination (-(a*d-b*c))*e0 + h*d*h1 - h*b*h3 + h*a*h4 - h*c*h2
  · intro R _ u v t s r hi hsr c
    obtain ⟨_, h1, h2⟩ := hi
    have hu : u = v*r^2 + 2*r := by
      linear_combination (-r^2)*h2 - r^2*s*h1 - (u*(s*r+1)-2*r)*hsr
    let A := Subring.closure ({u,s} : Set R)
    let B := Subring.closure ({v,r} : Set R)
    have uA : u ∈ A := Subring.subset_closure (by simp)
    have sA : s ∈ A := Subring.subset_closure (by simp)
    have vB : v ∈ B := Subring.subset_closure (by simp)
    have rB : r ∈ B := Subring.subset_closure (by simp)
    have uB : u ∈ B := by
      rw [hu]; exact add_mem (mul_mem vB (pow_mem rB 2)) (two_mul r ▸ add_mem rB rB)
    unfold chart Finsupp.sum
    apply Finset.sum_induction _ (fun w => ∃ x ∈ A, ∃ y ∈ B, w = x - y)
    · rintro a b ⟨x1, hx1, y1, hy1, rfl⟩ ⟨x2, hx2, y2, hy2, rfl⟩
      exact ⟨x1+x2, add_mem hx1 hx2, y1+y2, add_mem hy1 hy2, by ring⟩
    · exact ⟨0, zero_mem A, 0, zero_mem B, by ring⟩
    · rintro ⟨i, j, k⟩ _
      simp only
      rcases le_total k j with hjk | hjk
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
        refine ⟨(c (i, k+m, k) : R) * u^i * s^m, mul_mem (mul_mem (intCast_mem A _) (pow_mem uA _)) (pow_mem sA _), 0, zero_mem B, ?_⟩
        rw [pow_add, sub_zero, show (c (i, k+m, k) : R) * u ^ i * (s ^ k * s ^ m) * r ^ k = (c (i, k+m, k) : R) * u ^ i * s ^ m * (s*r)^k by ring, hsr, one_pow, mul_one]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
        refine ⟨0, zero_mem A, -((c (i, j, j+m) : R) * u^i * r^m), neg_mem (mul_mem (mul_mem (intCast_mem B _) (pow_mem uB _)) (pow_mem rB _)), ?_⟩
        rw [pow_add, sub_neg_eq_add, zero_add, show (c (i, j, j+m) : R) * u ^ i * s ^ j * (r ^ j * r ^ m) = (c (i, j, j+m) : R) * u ^ i * r ^ m * (s*r)^j by ring, hsr, one_pow, mul_one]
  · intro R _ _ a b
    have h2 : (2:R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
    refine ⟨by ring, by ring, ?_⟩
    rw [sub_eq_add_neg, h2]; ring
  · exact ⟨Finsupp.single 0 1, fun i hi => by simp [Finsupp.single_apply, hi.ne], by simp⟩
  · intro f
    refine ⟨f.filter (fun i => 0 ≤ i), -(f.filter (fun i => ¬ 0 ≤ i)), ?_, ?_, ?_⟩
    · intro i hi; simp [Finsupp.filter_apply, not_le.mpr hi]
    · intro i hi; simp [Finsupp.filter_apply, hi]
    · rw [sub_neg_eq_add, Finsupp.filter_add_filter_not]
  · intro x y hx hy hxy
    have e : x = y := sub_eq_zero.mp hxy
    have : x = 0 := by
      ext i
      by_cases hi : i < 0
      · exact hx i hi
      · rw [e]; exact hy i (not_lt.mp hi)
    exact ⟨this, e ▸ this⟩
