import OMAStatements.S_mo_178077
import Mathlib

-- Problem: mo-178077
-- Upstream: https://mathoverflow.net/questions/178077
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_178077

theorem OMA.solution : type_of% @OMA.S_mo_178077.main := by
  let d (p : ℝ × ℝ) := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  have hd (p : ℝ × ℝ) : 0 < d p := by unfold d; positivity
  let f : ℝ × ℝ → UpperHemisphere := fun p =>
    ⟨(p.1 / d p, p.2 / d p, 1 / d p), by
      change (p.1 / d p) ^ 2 + (p.2 / d p) ^ 2 + (1 / d p) ^ 2 = 1 ∧ 0 < 1 / d p
      refine ⟨?_, one_div_pos.mpr (hd p)⟩
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
        div_eq_iff (pow_ne_zero 2 (hd p).ne')]
      unfold d
      rw [Real.sq_sqrt (by positivity)]
      ring⟩
  let g : UpperHemisphere → ℝ × ℝ := fun q =>
    (q.val.1 / q.val.2.2, q.val.2.1 / q.val.2.2)
  have hleft : Function.LeftInverse g f := by
    intro p
    have h := (hd p).ne'
    change (p.1 / d p / (1 / d p), p.2 / d p / (1 / d p)) = p
    simp [h]
  have hright : Function.RightInverse g f := by
    rintro ⟨⟨x, y, z⟩, h, hz⟩
    change x ^ 2 + y ^ 2 + z ^ 2 = 1 at h
    change 0 < z at hz
    have he : d (x / z, y / z) = 1 / z := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
      dsimp
      field_simp
      nlinarith
    apply Subtype.ext
    change (x / z / d (x / z, y / z), y / z / d (x / z, y / z),
      1 / d (x / z, y / z)) = (x, y, z)
    rw [he]
    simp [hz.ne']
  have cd : Continuous d := by unfold d; fun_prop
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_fst.div cd (fun p => (hd p).ne')).prodMk
      ((continuous_snd.div cd (fun p => (hd p).ne')).prodMk
        (continuous_const.div cd (fun p => (hd p).ne')))
  have cg : Continuous g := by
    have c : Continuous (fun q : UpperHemisphere => q.val) := continuous_subtype_val
    exact (c.fst.div c.snd.snd (fun q => q.property.2.ne')).prodMk
      (c.snd.fst.div c.snd.snd (fun q => q.property.2.ne'))
  exact ⟨⟨⟨f, g, hleft, hright⟩, cf, cg⟩, fun _ => rfl, fun _ => rfl⟩
