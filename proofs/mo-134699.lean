import OMAStatements.S_mo_134699
import Mathlib

-- Problem: mo-134699
-- Upstream: https://mathoverflow.net/questions/134699
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_134699 in
theorem OMA.solution : type_of% @OMA.S_mo_134699.main := by
  intro K ι _ _
  refine ⟨fun x d hx k hk => ?_, fun S x d => ?_⟩
  · have plk : ∀ P, equations x d P → ∀ i j, P i j = (x i * P k j - x j * P k i) / x k := by
      intro P hP i j
      have h1 := hP.2.2.1 k i j
      field_simp
      linear_combination h1
    refine ⟨fun P => ⟨fun hP => ?_, ?_⟩, fun v u => ⟨fun h => ?_, ?_⟩, fun P hP => ?_⟩
    · refine ⟨fun j => P k j / x k, ?_, ?_⟩
      · unfold tangent
        have := hP.2.2.2 k
        simp_rw [mul_div_assoc', ← Finset.sum_div, this, zero_div]
      · funext i j
        rw [plk P hP i j]; unfold wedge; field_simp
    · rintro ⟨v, hv, rfl⟩
      unfold tangent at hx hv
      refine ⟨fun i => by simp [wedge], fun i j => by simp [wedge],
        fun i j l => by simp [wedge]; ring, fun i => ?_⟩
      simp only [wedge, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ j, d j * (x i * v j) = x i * ∑ j, d j * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ j, d j * (x j * v i) = v i * ∑ j, d j * x j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, e2, hv, hx]; ring
    · refine ⟨(v k - u k) / x k, fun j => ?_⟩
      have := congrFun (congrFun h k) j
      simp only [wedge] at this
      field_simp
      linear_combination this
    · rintro ⟨r, hr⟩
      funext i j
      simp only [wedge, hr]; ring
    · have hs := hP.2.2.2 k
      refine ⟨?_, ?_, fun i j => ?_, fun i j hi => ?_⟩
      · unfold tangent chart
        simp_rw [mul_div_assoc', ← Finset.sum_div, hs, zero_div]
      · simp [chart, hP.1 k]
      · rw [plk P hP i j]; unfold chart; field_simp
      · unfold chart
        rw [plk P hP i j]; field_simp
  · let W : Submodule K (Coeff ι K) :=
      { carrier := {c | ∀ s, equations (x s) (d s) (quad (x s) c)}
        add_mem' := by
          intro a b ha hb s
          have qa : quad (x s) (a + b) = quad (x s) a + quad (x s) b := by
            funext i j; simp [quad, add_mul, Finset.sum_add_distrib]
          rw [qa]
          obtain ⟨a1, a2, a3, a4⟩ := ha s
          obtain ⟨b1, b2, b3, b4⟩ := hb s
          refine ⟨fun i => by simp [a1, b1], fun i j => by simp [a2 i j, b2 i j]; ring,
            fun i j l => by simp; linear_combination a3 i j l + b3 i j l, fun i => ?_⟩
          simp [mul_add, Finset.sum_add_distrib, a4 i, b4 i]
        zero_mem' := by
          intro s
          have q0 : quad (x s) 0 = 0 := by funext i j; simp [quad]
          rw [q0]; exact ⟨fun _ => rfl, fun _ _ => by simp, fun _ _ _ => by simp, fun _ => by simp⟩
        smul_mem' := by
          intro r a ha s
          have qa : quad (x s) (r • a) = r • quad (x s) a := by
            funext i j; simp [quad, Finset.mul_sum, mul_assoc]
          rw [qa]
          obtain ⟨a1, a2, a3, a4⟩ := ha s
          refine ⟨fun i => by simp [a1], fun i j => by simp [a2 i j],
            fun i j l => by simp; linear_combination r * a3 i j l, fun i => ?_⟩
          have : ∑ j, d s j * (r • quad (x s) a) i j = r * ∑ j, d s j * quad (x s) a i j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp; ring
          rw [this, a4 i, mul_zero] }
    let b := Module.finBasis K W
    refine ⟨Module.finrank K W, W.subtype ∘ₗ b.equivFun.symm.toLinearMap,
      fun c => ⟨fun hc => ?_, ?_⟩⟩
    · exact ⟨b.equivFun ⟨c, hc⟩, by simp⟩
    · rintro ⟨a, rfl⟩
      exact (b.equivFun.symm a).2
