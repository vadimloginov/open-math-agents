import OMAStatements.S_mo_331881
import Mathlib

-- Problem: mo-331881
-- Upstream: https://mathoverflow.net/questions/331881
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_331881

theorem OMA.solution : type_of% @OMA.S_mo_331881.main := by
  intro A L _ _ _ act b _ hsub hmul hscale hdiag hskew hleib hcomm hjac ω f
  have skew : ∀ V W, d1 act b ω V W = -d1 act b ω W V := by
    intro V W
    unfold d1
    rw [hskew V W, map_neg]
    abel
  have scale : ∀ g V W, d1 act b ω V (g • W) = g * d1 act b ω V W := by
    intro g V W
    unfold d1
    rw [hleib, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hmul, hscale]
    ring
  refine ⟨?_, skew, scale, ?_, ?_, ?_⟩
  · intro V
    simp [d1, hdiag]
  · intro g V W
    rw [skew, scale, skew W V, mul_neg, neg_neg]
  · intro V W
    rw [hcomm, sub_self]
  · intro U V W
    have one : act V 1 = 0 := by
      have h := hmul V 1 1
      simp only [one_mul, mul_one] at h
      exact add_left_cancel (show act V 1 + act V 1 = act V 1 + 0 by rw [← h, add_zero])
    have zero : act V 0 = 0 := by simpa using hsub V 1 1
    have minus : act V (-1) = 0 := by simpa [zero, one] using hsub V 0 1
    have neg (X : L) : b V (-X) = -b V X := by
      simpa [minus] using hleib V (-1) X
    have j := hjac U V W
    rw [hskew W U, neg, hskew U (b V W), hskew V (b U W), hskew W (b U V)] at j
    have k := congrArg ω j
    simp only [map_add, map_neg, map_zero] at k
    unfold d2 d1
    simp only [hsub, hcomm]
    linear_combination -k
