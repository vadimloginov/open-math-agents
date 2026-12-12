import OMAStatements.S_mo_456545
import Mathlib

-- Problem: mo-456545
-- Upstream: https://mathoverflow.net/questions/456545
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_456545

lemma avoid (s : Set ℝ) (hs : s.Countable) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ r ∉ s := by
  obtain ⟨r, hr, h⟩ := (hs.dense_compl ℝ).inter_open_nonempty
    (Set.Ioi (max R 0)) isOpen_Ioi Set.nonempty_Ioi
  exact ⟨r, (max_lt_iff.mp hr).1, (max_lt_iff.mp hr).2, h⟩

end OMA.Aux_mo_456545

open OMA.Aux_mo_456545

theorem OMA.solution : type_of% @OMA.S_mo_456545.main := by
  constructor
  · intro μ lam R hl
    have hc : {r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}.Countable := by
      apply (Set.countable_range (fun k => Real.sqrt (μ k / lam))).mono
      rintro r ⟨hr, k, hk⟩
      refine ⟨k, ?_⟩
      have he : μ k / lam = r ^ 2 := by
        rw [div_eq_iff hl.ne', mul_comm]
        exact (div_eq_iff (by positivity : r ^ 2 ≠ 0)).mp hk
      dsimp only
      rw [he, Real.sqrt_sq hr.le]
    obtain ⟨r, hr, hp, hn⟩ := avoid _ hc R
    exact ⟨hc, r, hr, hp, fun k hk => hn ⟨hp, k, hk⟩⟩
  intro lam R hl
  let a := Real.sqrt lam
  have ha : 0 < a := Real.sqrt_pos.2 hl
  have ha2 : a ^ 2 = lam := Real.sq_sqrt hl.le
  obtain ⟨r, hr, hp, hn⟩ := avoid _
    (Set.countable_range (fun n : ℤ => n * Real.pi / a)) R
  have hs : Real.sin (a * r) ≠ 0 := by
    intro hz
    obtain ⟨n, he⟩ := Real.sin_eq_zero_iff.mp hz
    exact hn ⟨n, (div_eq_iff ha.ne').2 (he.trans (mul_comm a r))⟩
  refine ⟨r, hr, hp, ?_⟩
  intro u hu hd he h0 hR x
  let f := fun t => deriv u t * Real.cos (a * t) + a * u t * Real.sin (a * t)
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have dt := (hasDerivAt_id' t).const_mul a
    have d := ((hd t).hasDerivAt.mul dt.cos).add
      (((hu t).hasDerivAt.const_mul a).mul dt.sin)
    convert d using 1 <;> try rfl
    rw [he, ← ha2]
    ring
  have hf := is_const_of_deriv_eq_zero (f := f)
    (fun t => (df t).differentiableAt) (fun t => (df t).deriv) r 0
  simp [f, h0, hR, ha.ne', hs] at hf
  let E := fun t => deriv u t ^ 2 + lam * u t ^ 2
  have dE (t : ℝ) : HasDerivAt E 0 t := by
    convert ((hd t).hasDerivAt.pow 2).add (((hu t).hasDerivAt.pow 2).const_mul lam) using 1 <;> try rfl
    rw [he]
    ring
  have hE := is_const_of_deriv_eq_zero (f := E)
    (fun t => (dE t).differentiableAt) (fun t => (dE t).deriv) x r
  simp [E, hR, hf] at hE
  by_contra hx
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (deriv u x))
    (mul_pos hl (sq_pos_of_ne_zero hx)))) hE
