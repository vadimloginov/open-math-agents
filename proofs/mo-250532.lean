import OMAStatements.S_mo_250532
import Mathlib

-- Problem: mo-250532
-- Upstream: https://mathoverflow.net/questions/250532
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_250532.main := by
  intro M Γ _ _ _ iso sep
  let Q := MulAction.orbitRel.Quotient Γ M
  let q : M → Q := Quotient.mk (MulAction.orbitRel Γ M)
  let D := fun x y : M => ⨅ g : Γ, dist x (g • y)
  have bd (x y : M) : BddBelow (Set.range fun g : Γ => dist x (g • y)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact dist_nonneg
  have upper (x y : M) (g : Γ) : D x y ≤ dist x (g • y) :=
    ciInf_le (bd x y) g
  have direct (x y : M) : D x y ≤ dist x y := by
    simpa using upper x y 1
  have inv (x y : M) (a b : Γ) : D (a • x) (b • y) ≤ D x y := by
    apply le_ciInf
    intro g
    simpa only [mul_smul, inv_smul_smul, iso] using
      upper (a • x) (b • y) (a * (g * b⁻¹))
  let d := fun u v : Q => D u.out v.out
  have rep (x : M) : ∃ a : Γ, a • x = (q x).out :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq (q x))))
  have formula (x y : M) : d (q x) (q y) = D x y := by
    obtain ⟨a, ha⟩ := rep x
    obtain ⟨b, hb⟩ := rep y
    change D (q x).out (q y).out = _
    rw [← ha, ← hb]
    exact le_antisymm (inv x y a b) (by
      simpa only [inv_smul_smul] using inv (a • x) (b • y) a⁻¹ b⁻¹)
  have sym (x y : M) : D x y ≤ D y x := by
    apply le_ciInf
    intro g
    rw [dist_comm, ← iso g⁻¹, inv_smul_smul]
    exact upper x y g⁻¹
  have nn (x y : M) : 0 ≤ D x y := le_ciInf fun _ => dist_nonneg
  refine ⟨d, fun u => le_antisymm (by simpa using direct u.out u.out) (nn _ _),
    fun u v => nn u.out v.out, fun u v => le_antisymm (sym u.out v.out) (sym _ _),
    ?_, formula, ?_⟩
  · intro u v w
    change D u.out w.out ≤ D u.out v.out + D v.out w.out
    apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro h
    rw [sub_le_comm]
    apply le_ciInf
    intro g
    have ht := dist_triangle u.out (h • v.out) ((h * g) • w.out)
    rw [mul_smul, iso] at ht
    have hu := upper u.out w.out (h * g)
    rw [mul_smul] at hu
    linarith
  · intro x
    obtain ⟨r, hr, hsep⟩ := sep x
    refine ⟨r / 4, by positivity, ?_, ?_⟩
    · intro y hy z hz
      rw [Metric.mem_ball] at hy hz
      change d (q y) (q z) = _
      rw [formula]
      refine le_antisymm (direct y z) (le_ciInf fun g => ?_)
      by_cases hg : g = 1
      · simp [hg]
      have h := dist_triangle4 (g • x) (g • z) y x
      rw [iso, dist_comm x z, dist_comm (g • z) y] at h
      linarith [hsep g hg, dist_triangle y x z, dist_comm x z]
    · intro w
      constructor
      · intro h
        obtain ⟨g, hg⟩ := (ciInf_lt_iff (bd x w.out)).mp
          (show D x w.out < r / 4 from by
            rw [← formula, show q w.out = w from Quotient.out_eq w]
            exact h)
        refine ⟨g • w.out, Metric.mem_ball.mpr (by rwa [dist_comm]), ?_⟩
        exact Eq.trans (Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))) (Quotient.out_eq w)
      · rintro ⟨y, hy, rfl⟩
        change d (q x) (q y) < _
        rw [formula]
        exact (direct x y).trans_lt (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
