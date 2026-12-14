import OMAStatements.S_mo_241744
import Mathlib

-- Problem: mo-241744
-- Upstream: https://mathoverflow.net/questions/241744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_241744
open Polynomial OMA.S_mo_241744

lemma quadBound (a b c : ℂ) : (quadratic a b c).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

lemma solvePoly {k : ℕ} (hk : 0 < k) (x y r : ℂ[X]) (d : ℂ)
    (hx : x.natDegree = k) (hy : y.natDegree = k) (hc : IsCoprime x y)
    (hr : r.natDegree ≤ k + k) :
    ∃! w : ℂ[X] × ℂ[X], w.1.natDegree ≤ k ∧ w.2.natDegree ≤ k ∧
      w.1.coeff k = d ∧ y * w.1 + x * w.2 = r := by
  have xn : x ≠ 0 := by intro h; simp [h] at hx; omega
  obtain ⟨s,u,hu⟩ := hc
  let m := (u * r) % x
  let l := C (d / x.leadingCoeff)
  let v := m + l * x
  have hm : m.natDegree < k := hx ▸ natDegree_mod_lt (u * r) (q := x) (by omega)
  have hv : v.natDegree ≤ k :=
    natDegree_add_le_of_degree_le hm.le ((natDegree_C_mul_le _ _).trans hx.le)
  have hd : v.coeff k = d := by
    unfold v l
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt hm, zero_add, coeff_C_mul, ← hx,
      coeff_natDegree, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr xn)]
  have dvd : x ∣ r - y * v := by
    refine ⟨s*r + y*((u*r)/x) - y*l, ?_⟩
    have e : m + x * ((u*r)/x) = u*r := EuclideanDomain.mod_add_div _ _
    unfold v
    linear_combination -r * hu - y * e
  obtain ⟨w, hw⟩ := dvd
  have he : y*v + x*w = r := by rw [← hw]; ring
  have hw' : w.natDegree ≤ k := by
    by_cases h : w = 0
    · simp [h]
    have h₁ := (natDegree_sub_le r (y*v)).trans
      (max_le hr ((natDegree_mul_le).trans (Nat.add_le_add hy.le hv)))
    rw [hw, natDegree_mul xn h, hx] at h₁
    omega
  refine ⟨(v,w), ⟨hv,hw',hd,he⟩, ?_⟩
  rintro ⟨v',w'⟩ ⟨hv',_,hd',he'⟩
  change y*v' + x*w' = r at he'
  have eq : y*(v'-v) = x*(w-w') := by linear_combination he' - he
  have dv : x ∣ v'-v := IsCoprime.dvd_of_dvd_mul_left
    (show IsCoprime x y from ⟨s,u,hu⟩) ⟨_,eq⟩
  have ev : v' = v := by
    apply sub_eq_zero.mp
    by_contra hn
    have dg := le_antisymm ((natDegree_sub_le v' v).trans (max_le hv' hv))
      (hx ▸ natDegree_le_of_dvd dv hn : k ≤ (v'-v).natDegree)
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree, dg, coeff_sub, hd, show v'.coeff k = d from hd', sub_self]
  subst v'
  exact Prod.ext rfl (mul_left_cancel₀ xn (add_left_cancel (he'.trans he.symm)))

lemma nsDeriv {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * ((f t).re * d.re + (f t).im * d.im)) t := by
  have hr : HasDerivAt (fun s => (f s).re) d.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi : HasDerivAt (fun s => (f s).im) d.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  simp only [Complex.normSq_apply]
  convert (hr.mul hr).add (hi.mul hi) using 1
  all_goals first | rfl | ring

lemma ratio (D B b : ℝ) (z d : ℂ) (hz : z ≠ 0) (hD : 0 < D)
    (hp : 0 < B + D) (hs : D^2 = B^2 + Complex.normSq z) :
    (b + (2*B*b + 2*(z.re*d.re + z.im*d.im))/(2*D))/(B+D) =
      1/D*b + ((↑((D-B)/D) : ℂ) / z * d).re := by
  have hn := Complex.normSq_pos.mpr hz
  rw [div_mul_eq_mul_div _ z d, Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp
  linear_combination -(z.re*d.re + z.im*d.im) * hs

end OMA.Aux_mo_241744

open OMA.Aux_mo_241744 OMA.S_mo_241744 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_241744.main := by
  constructor
  · intro k hk p a b c x y hp hx hy hc _ da db dc dA
    apply solvePoly hk x y _ dA hx hy hc
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin k, 2 := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact quadBound _ _ _
        · exact (natDegree_sub_le _ _).trans (max_le (quadBound _ _ _) (hp j))
      _ = k + k := by simp [mul_two]
  intro k a₀ b₀ a A b t da dA db ha hA hb hne hprod
  let D := fun (i : Fin k) (s : ℝ) => delta (a s) (a₀ i) (b s) (b₀ i)
  let F := fun (i : Fin k) (s : ℝ) => b s - b₀ i + D i s
  have facts (i : Fin k) :
      0 < F i t ∧ HasDerivAt (F i) (db + deriv (D i) t) t ∧
      (db + deriv (D i) t) / F i t = 1 / D i t * db +
        ((↑((D i t - (b t - b₀ i))/D i t) : ℂ) / (a t - a₀ i) * da).re := by
    have hz := sub_ne_zero.mpr (hne i)
    have hn := Complex.normSq_pos.mpr hz
    have hp : 0 < (b t - b₀ i)^2 + Complex.normSq (a t - a₀ i) := by positivity
    have hD : 0 < D i t := Real.sqrt_pos.2 hp
    have hs : D i t ^ 2 = (b t - b₀ i)^2 + Complex.normSq (a t - a₀ i) :=
      Real.sq_sqrt hp.le
    have hf : 0 < b t - b₀ i + D i t := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ -(b t - b₀ i) - D i t by linarith)
        (show 0 ≤ -(b t - b₀ i) + D i t by linarith)]
    have hd : HasDerivAt (D i)
        ((2*(b t - b₀ i)*db + 2*((a t - a₀ i).re*da.re + (a t - a₀ i).im*da.im)) /
          (2*D i t)) t := by
      unfold D delta
      refine HasDerivAt.sqrt ?_ ?_
      case refine_2 => exact hp.ne'
      apply HasDerivAt.fun_add
      · simpa using (hb.sub_const (b₀ i)).fun_pow 2
      · exact nsDeriv (ha.sub_const (a₀ i))
    rw [hd.deriv]
    exact ⟨hf, (hb.sub_const (b₀ i)).fun_add hd, ratio _ _ _ _ _ hz hD hf hs⟩
  constructor
  · have hn : Complex.normSq (A t) ≠ 0 := by
      rw [hprod.self_of_nhds]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (facts i).1.ne'
    have hnear : ∀ᶠ s in nhds t, ∀ i, F i s ≠ 0 :=
      Filter.eventually_all.mpr fun i =>
        (facts i).2.1.continuousAt.eventually_ne (facts i).1.ne'
    have hlog : (fun s => Real.log (Complex.normSq (A s))) =ᶠ[nhds t]
        (fun s => ∑ i, Real.log (F i s)) := by
      filter_upwards [hprod, hnear] with s h h'
      rw [h]
      exact Real.log_prod (f := fun i => F i s) fun i _ => h' i
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => Real.log (F i s))
      (fun i _ => (facts i).2.1.log (facts i).1.ne')
    refine Eq.trans ?_ (((nsDeriv hA).log hn).unique (hd.congr_of_eventuallyEq hlog))
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, add_zero]
    ring
  · unfold gamma deltaCoefficient
    rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (facts i).2.2
