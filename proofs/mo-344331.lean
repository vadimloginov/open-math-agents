import OMAStatements.S_mo_344331
import Mathlib

-- Problem: mo-344331
-- Upstream: https://mathoverflow.net/questions/344331
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_344331 Complex Filter
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_344331.main := by
  classical
  have reflSum (k : ℝ) (c : ℂ) (F : Finset ℂ) (s : ℂ)
      (h : ∀ r ∈ F, (k : ℂ) - conj r ∈ F) :
      conj (logDerivSum c F (conj s)) + logDerivSum c F (k - s) = (2 * c.re : ℂ) := by
    let j := fun r : ℂ => (k : ℂ) - conj r
    have hj : ∀ r ∈ F, j (j r) = r := by simp [j]
    have e : (∑ r ∈ F, ((k : ℂ) - s - r)⁻¹) = ∑ r ∈ F, -(s - conj r)⁻¹ := by
      refine Finset.sum_nbij' j j h h hj hj ?_
      intro r _
      simp only [j, map_sub, conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [← inv_neg]
      congr 1
      ring
    simp only [logDerivSum, map_add, map_sum, map_inv₀, map_sub, conj_conj, e,
      Finset.sum_neg_distrib]
    have hc := Complex.add_conj c
    push_cast at hc
    linear_combination hc
  have lim (c : ℂ) (F : Finset ℂ) :
      Tendsto (fun x : ℝ => (logDerivSum c F x).im) atTop (nhds c.im) := by
    have t : Tendsto (fun x : ℝ => ∑ r ∈ F, ((x : ℂ) - r)⁻¹) atTop
        (nhds (∑ _r ∈ F, (0 : ℂ))) := by
      refine tendsto_finsetSum F fun r _ => ?_
      exact tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded r).comp
        (RCLike.tendsto_ofReal_atTop_cobounded ℂ))
    simp only [Finset.sum_const_zero] at t
    have u := t.const_add c
    rw [add_zero] at u
    exact (Complex.continuous_im.tendsto c).comp u
  have twist (k θ : ℝ) (z : ℂ) :
      cexp (I * θ * (k - z)) = cexp (I * θ * k) * conj (cexp (I * θ * conj z)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, conj_I, conj_ofReal, conj_conj]
    congr 1
    ring
  refine ⟨⟨?_, ?_⟩, ⟨reflSum, ?_⟩, ⟨lim, ?_⟩, ?_, ?_⟩
  · intro a b F s
    unfold hadamardTrunc truncLambda
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, add_mul, Complex.exp_add,
      Finset.sum_mul]
    simp only [div_eq_mul_inv, mul_comm s]
    ring
  · intro a c F s h0 hs
    induction F using Finset.induction_on with
    | empty =>
      unfold truncLambda
      simpa [truncLambda, logDerivSum, mul_assoc] using
        (((hasDerivAt_id' s).const_mul c).cexp.const_mul a)
    | @insert r F hr ih =>
      have h := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have hr0 := h0 r (Finset.mem_insert_self _ _)
      have hd := sub_ne_zero.mpr (hs r (Finset.mem_insert_self _ _))
      have e : truncLambda a c (insert r F) =
          fun x => truncLambda a c F x * (1 - x / r) := by
        ext1 x
        simp only [truncLambda, Finset.prod_insert hr]
        ring
      rw [e]
      convert! h.fun_mul (((hasDerivAt_id' s).div_const r).const_sub 1) using 1
      simp only [logDerivSum, Finset.sum_insert hr]
      field_simp
      ring
  · intro f k w c s a b F hw hf fe da db sym ta tb
    have d := da.conj_conj
    rw [conj_conj] at d
    have d' : HasDerivAt (fun z => f (k - z)) (w * conj a) s := by
      simp_rw [fe]
      exact d.const_mul w
    have eq := d'.unique (db.comp s ((hasDerivAt_id' s).const_sub (k : ℂ)))
    simp only [mul_neg, mul_one] at eq
    have t := ((Complex.continuous_conj.tendsto _).comp ta).add tb
    have e : conj (a / f (conj s)) + b / f (k - s) = (2 * c.re : ℂ) :=
      tendsto_nhds_unique t (tendsto_const_nhds.congr
        (fun n => (reflSum k c (F n) s (sym n)).symm))
    rw [fe, map_div₀] at e
    have hn : conj (f (conj s)) ≠ 0 := by simpa using hf
    field_simp at e
    have hz : (2 * (c.re : ℂ)) * w * conj (f (conj s)) = 0 := by
      linear_combination eq - e
    simpa [hw, hn] using hz
  · intro c F hc t
    exact Complex.ext hc (tendsto_nhds_unique (lim c F) t)
  · intro f k θ w fe
    dsimp only
    constructor
    · intro z
      rw [twist, fe, map_mul]
      ring
    · simp [Complex.norm_exp]
  · intro k θ ht
    dsimp only
    refine ⟨by simp, by simp [ht], fun z => ?_⟩
    simpa [truncLambda] using twist k θ z
