import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.AuxStep
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def slice (F : ℂ[X]) (θ h : ℝ) : Set ℝ :=
  {x | (F.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}

lemma slice_upper {n : ℕ} (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree = n)
    (θ h : ℝ) (hg : Real.sin ((n:ℝ)*θ) ≠ 0) :
    (slice F θ h).encard ≤ n := by
  let a := Complex.exp ((θ:ℂ)*Complex.I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  let Q : ℂ[X] := F.comp (C a * X + C (a * (h:ℂ) * Complex.I))
  have hlin : (C a * X + C (a * (h:ℂ) * Complex.I) : ℂ[X]).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp only [natDegree_C_mul ha, natDegree_X]
    · simp only [natDegree_C, natDegree_C_mul ha, natDegree_X, zero_lt_one]
  have hQ : Q.natDegree = n := by rw [show Q = F.comp (C a * X + C (a * (h:ℂ) * Complex.I)) by rfl, natDegree_comp, hlin, hd, mul_one]
  have hQlc : Q.leadingCoeff = a^n := by
    rw [show Q = F.comp (C a * X + C (a * (h:ℂ) * Complex.I)) by rfl,
      leadingCoeff_comp (by rw [hlin]; decide), hF.leadingCoeff, one_mul, hd,
      leadingCoeff_add_of_degree_lt' (degree_C_lt_degree_C_mul_X ha), leadingCoeff_C_mul_X]
  let p : ℝ[X] := ∑ i ∈ Finset.range (n+1), C (Q.coeff i).im * X^i
  have hpd : p.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hpc : p.coeff n = Real.sin ((n:ℝ)*θ) := by
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n]
    · have hc : Q.coeff n = a^n := by calc
        Q.coeff n = Q.leadingCoeff := by rw [← hQ, coeff_natDegree]
        _ = a^n := hQlc
      rw [if_pos rfl, hc, ← Complex.exp_nat_mul]
      change (Complex.exp ((n:ℂ) * ((θ:ℂ) * Complex.I))).im = _
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    · intro b hb hbn
      simp [Ne.symm hbn]
    · simp
  have hp : p ≠ 0 := by intro he; simp [he] at hpc; exact hg hpc.symm
  have heval (x : ℝ) : p.eval x = (Q.eval (x:ℂ)).im := by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, hQ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Complex.im_sum, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  have hset : slice F θ h = p.rootSet ℝ := by
    ext x
    rw [mem_rootSet]
    simp [slice, hp, heval, Q, a, mul_add, mul_assoc]
  rw [hset, ← (p.rootSet_finite ℝ).cast_ncard_eq]
  exact_mod_cast (p.ncard_rootSet_le ℝ).trans hpd

lemma good_ae {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ : ℝ ∂volume, Real.sin ((n:ℝ)*θ) ≠ 0 := by
  have hnR : (n:ℝ) ≠ 0 := by positivity
  have hc : ({θ : ℝ | Real.sin ((n:ℝ)*θ) = 0} : Set ℝ).Countable := by
    apply (Set.countable_range (fun j : ℤ => (j:ℝ)*Real.pi/(n:ℝ))).mono
    intro θ hθ
    obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hθ
    exact ⟨j, by dsimp; rw [hj]; field_simp⟩
  exact hc.ae_notMem volume

lemma factor_phase (r : ℂ) (hb : r.im < 1) (t : ℝ) :
    let b := 1 - r.im
    let y := (t - r.re) / b
    (t:ℂ) + Complex.I - r =
      ((b * Real.sqrt (1+y^2) : ℝ):ℂ) *
        Complex.exp (((Real.pi/2 - Real.arctan y : ℝ):ℂ)*Complex.I) := by
  dsimp only
  let b := 1-r.im
  let y := (t-r.re)/b
  have hb' : 0 < b := sub_pos.mpr hb
  have hs : Real.sqrt (1+y^2) ≠ 0 := by positivity
  change _ = ((b * Real.sqrt (1+y^2) : ℝ):ℂ) * _
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.mul_re, Complex.ofReal_im, Complex.I_im, mul_one, zero_mul, mul_zero, sub_zero,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan, Real.cos_arctan,
      zero_add, one_mul]
    change t-r.re = b * Real.sqrt (1+y^2) * (y / Real.sqrt (1+y^2))
    field_simp
    dsimp [y]
    field_simp
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_one, zero_mul, mul_zero, add_zero,
      Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_arctan, Real.sin_arctan,
      sub_zero, one_mul]
    change b = b * Real.sqrt (1+y^2) * (1 / Real.sqrt (1+y^2))
    field_simp

lemma phase_hits {n : ℕ} (r : Fin n → ℂ) (hr : ∀ j, (r j).im < 1)
    (θ : ℝ) (hg : Real.sin ((n:ℝ)*θ) ≠ 0) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧ ∀ j,
      ((Complex.exp ((θ:ℂ)*Complex.I))^n *
        ∏ i : Fin n, ((t j:ℂ)+Complex.I-r i)).im = 0 := by
  let b : Fin n → ℝ := fun i => 1-(r i).im
  let y : Fin n → ℝ → ℝ := fun i t => (t-(r i).re)/b i
  let ang : Fin n → ℝ → ℝ := fun i t => Real.pi/2 - Real.arctan (y i t)
  let A : ℝ → ℝ := fun t => (n:ℝ)*θ + ∑ i, ang i t
  have hb : ∀ i, 0 < b i := fun i => sub_pos.mpr (hr i)
  have hAc : Continuous A := by dsimp [A, ang, y]; fun_prop
  have htop (i : Fin n) : Tendsto (ang i) atTop (𝓝 0) := by
    have hy : Tendsto (y i) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const (hb i)
    have h := ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hy).const_sub (Real.pi/2)
    simpa [ang] using h
  have hbot (i : Fin n) : Tendsto (ang i) atBot (𝓝 Real.pi) := by
    have hy : Tendsto (y i) atBot atBot :=
      (tendsto_atBot_add_const_right _ _ tendsto_id).atBot_div_const (hb i)
    have h := ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp hy).const_sub (Real.pi/2)
    simpa only [Function.comp_def, show Real.pi/2 - -(Real.pi/2) = Real.pi by ring] using h
  have hAt : Tendsto A atTop (𝓝 ((n:ℝ)*θ)) := by
    simpa [A] using (tendsto_finsetSum Finset.univ (fun i _ => htop i)).const_add ((n:ℝ)*θ)
  have hAb : Tendsto A atBot (𝓝 ((n:ℝ)*θ + (n:ℝ)*Real.pi)) := by
    simpa [A, nsmul_eq_mul] using (tendsto_finsetSum Finset.univ (fun i _ => hbot i)).const_add ((n:ℝ)*θ)
  let q : ℤ := ⌊(n:ℝ)*θ/Real.pi⌋
  have hq : (q:ℝ)*Real.pi < (n:ℝ)*θ := by
    have hh := Int.floor_le ((n:ℝ)*θ/Real.pi)
    have hh' := (le_div_iff₀ Real.pi_pos).mp hh
    exact lt_of_le_of_ne hh' (fun he => hg (Real.sin_eq_zero_iff.mpr ⟨q, he⟩))
  have hq' : (n:ℝ)*θ < ((q:ℝ)+1)*Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
  let target : Fin n → ℝ := fun i => ((q:ℝ)+1+(i:ℕ))*Real.pi
  have htarg (i : Fin n) : (n:ℝ)*θ < target i ∧ target i < (n:ℝ)*θ+(n:ℝ)*Real.pi := by
    have hi : (i:ℝ) < (n:ℝ) := by exact_mod_cast i.isLt
    have hi' : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    dsimp [target]
    constructor <;> nlinarith [Real.pi_pos]
  have hex (i : Fin n) : ∃ t, A t = target i := by
    obtain ⟨u, hu⟩ := (hAt.eventually_lt_const (htarg i).1).exists
    obtain ⟨v, hv⟩ := (hAb.eventually_const_lt (htarg i).2).exists
    obtain ⟨x, _, hx⟩ := isPreconnected_univ.intermediate_value
      (Set.mem_univ u) (Set.mem_univ v) hAc.continuousOn
      (show target i ∈ Set.Icc (A u) (A v) from ⟨hu.le,hv.le⟩)
    exact ⟨x,hx⟩
  choose t ht using hex
  refine ⟨t, ?_, ?_⟩
  · intro i j hij
    have he : target i = target j := by rw [← ht i, ← ht j, hij]
    dsimp [target] at he
    have he' := mul_right_cancel₀ Real.pi_ne_zero he
    apply Fin.ext
    exact_mod_cast (show (i:ℝ) = (j:ℝ) by linarith)
  · intro j
    have hf (i : Fin n) :
        (t j:ℂ) + Complex.I - r i =
          ((b i * Real.sqrt (1+(y i (t j))^2) : ℝ):ℂ) *
          Complex.exp (((ang i (t j):ℝ):ℂ)*Complex.I) :=
      factor_phase (r i) (hr i) (t j)
    simp_rw [hf, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_nat_mul, ← mul_assoc]
    rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
    have he : (n:ℂ) * (θ:ℂ)*Complex.I + ∑ i : Fin n, ((ang i (t j):ℝ):ℂ)*Complex.I =
        ((A (t j):ℝ):ℂ)*Complex.I := by
      rw [← Finset.sum_mul]
      simp only [A, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, add_mul]
    rw [he, ht j, Complex.exp_ofReal_mul_I, ← Complex.ofReal_prod]
    have hs : Real.sin (target j) = 0 := by
      apply Real.sin_eq_zero_iff.mpr
      refine ⟨q+1+(j:ℕ), ?_⟩
      simp [target]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, hs]

lemma roots_tuple {n : ℕ} (F : ℂ[X]) (hd : F.natDegree = n) :
    ∃ ξ : Fin n → ℂ, (List.ofFn ξ : Multiset ℂ) = F.roots := by
  let L := F.roots.toList
  have hcard : L.length = n := by
    rw [Multiset.length_toList, (IsAlgClosed.splits F).natDegree_eq_card_roots.symm, hd]
  refine ⟨fun i => L.get (i.cast hcard.symm), ?_⟩
  have hofFn : List.ofFn (fun i : Fin n => L.get (i.cast hcard.symm)) = L := by
    apply List.ext_get
    · simp [hcard]
    · intro i h1 h2; simp
  rw [hofFn, Multiset.coe_toList]

lemma slice_lower {n : ℕ} (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree = n)
    (θ h : ℝ) (hg : Real.sin ((n:ℝ)*θ) ≠ 0)
    (hh : h ≠ 0) (hroot : ∀ r ∈ F.roots, ‖r‖ < |h|) :
    (n:ℕ∞) ≤ (slice F θ h).encard := by
  obtain ⟨ξ,hξ⟩ := roots_tuple F hd
  let a := Complex.exp ((θ:ℂ)*Complex.I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hhc : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  let r : Fin n → ℂ := fun i => ξ i / (a*(h:ℂ))
  have hr (i : Fin n) : (r i).im < 1 := by
    have hri : ξ i ∈ F.roots := by rw [← hξ]; simp
    have hnorm : ‖r i‖ < 1 := by
      dsimp [r]
      rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      exact (div_lt_iff₀ (abs_pos.mpr hh)).mpr (by simpa using hroot _ hri)
    exact (Complex.im_le_norm _).trans_lt hnorm
  obtain ⟨t,ht,htzero⟩ := phase_hits r hr θ hg
  have hEval (x : ℂ) : F.eval x = ∏ i : Fin n, (x-ξ i) := by
    rw [(IsAlgClosed.splits F).eval_eq_prod_roots_of_monic hF, ← hξ]
    simp [List.map_ofFn, List.prod_ofFn]
  have hs (j : Fin n) : h*t j ∈ slice F θ h := by
    change (F.eval (a * (↑(h*t j) + (h:ℂ)*Complex.I))).im = 0
    rw [hEval]
    have he (i : Fin n) :
        a * (↑(h*t j) + (h:ℂ)*Complex.I) - ξ i =
          (a*(h:ℂ)) * ((t j:ℂ)+Complex.I-r i) := by
      push_cast
      dsimp [r]
      field_simp
    simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show a^n * (h:ℂ)^n * (∏ x, ((t j:ℂ)+Complex.I-r x)) =
      (h:ℂ)^n * (a^n * (∏ x, ((t j:ℂ)+Complex.I-r x))) by ring]
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, htzero j]
    ring
  have hemb : Fin n ↪ slice F θ h :=
    ⟨fun j => ⟨h*t j,hs j⟩, fun i j hij => ht (mul_left_cancel₀ hh (congrArg Subtype.val hij))⟩
  have hc := ENat.card_le_card_of_injective hemb.injective
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
  exact hc

lemma encard_ge_iff_tuple (s : Set ℝ) (m : ℕ) :
    (m:ℕ∞) ≤ s.encard ↔ ∃ t : Fin m → ℝ, Function.Injective t ∧ ∀ i, t i ∈ s := by
  constructor
  · intro h
    obtain ⟨u, hus, hu⟩ := Set.exists_subset_encard_eq h
    have huf : u.Finite := Set.finite_of_encard_eq_coe hu
    let _ : Fintype u := huf.fintype
    have hcard : Fintype.card u = m := by
      have h := Set.coe_fintypeCard (s:=u)
      rw [hu] at h
      exact_mod_cast h
    let e : Fin m ≃ u := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨fun i => (e i:ℝ), Subtype.val_injective.comp e.injective, fun i => hus (e i).property⟩
  · rintro ⟨t, ht, hs⟩
    have hf : Function.Injective (fun i => (⟨t i, hs i⟩ : s)) :=
      fun i j h => ht (congrArg Subtype.val h)
    have hc := ENat.card_le_card_of_injective hf
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
    exact hc

lemma measurable_slice_ge (F : ℂ[X]) (m : ℕ) :
    MeasurableSet {p : ℝ × ℝ | (m:ℕ∞) ≤ (slice F p.1 p.2).encard} := by
  let U : Set ((ℝ × ℝ) × (Fin m → ℝ)) := {p | Function.Injective p.2}
  have hU : IsOpen U := by
    have he : U = ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j),
        {p : (ℝ × ℝ) × (Fin m → ℝ) | p.2 i ≠ p.2 j} := by
      ext p
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j hij he => hij (h he), fun h i j he => by by_contra hij; exact h i j hij he⟩
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) (by fun_prop)
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  have hσ : IsSigmaCompact (Set.univ : Set U) := isSigmaCompact_univ
  let V : Set U := {p | ∀ i : Fin m, p.val.2 i ∈ slice F p.val.1.1 p.val.1.2}
  have hVc : IsClosed V := by
    have he : V = ⋂ i : Fin m, {p : U |
      (F.eval (Complex.exp ((p.val.1.1:ℂ)*Complex.I)*
        ((p.val.2 i:ℂ)+(p.val.1.2:ℂ)*Complex.I))).im = 0} := by
      ext p; simp [V,slice]
    rw [he]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (by fun_prop) continuous_const
  have hVσ := hσ.of_isClosed_subset hVc (Set.subset_univ _)
  have himg := hVσ.image (f:=fun p : U => p.val.1) (continuous_fst.comp continuous_subtype_val)
  have hset : {p : ℝ × ℝ | (m:ℕ∞) ≤ (slice F p.1 p.2).encard} =
      (fun p : U => p.val.1) '' V := by
    ext p
    rw [Set.mem_ofPred_eq, encard_ge_iff_tuple]
    constructor
    · rintro ⟨t, ht, hs⟩
      exact ⟨⟨(p,t),ht⟩,hs,rfl⟩
    · rintro ⟨⟨⟨q,t⟩,ht⟩,hs,rfl⟩
      exact ⟨t,ht,hs⟩
  rw [hset]
  obtain ⟨K,hK,hEq⟩ := himg
  rw [← hEq]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

lemma measurable_slice_encard (F : ℂ[X]) :
    Measurable (fun p : ℝ × ℝ => (slice F p.1 p.2).encard) := by
  refine ENat.measurable_iff.mpr fun m => ?_
  have he : (fun p : ℝ × ℝ => (slice F p.1 p.2).encard) ⁻¹' {↑m} =
      {p | (m:ℕ∞) ≤ (slice F p.1 p.2).encard} \
      {p | ((m+1:ℕ):ℕ∞) ≤ (slice F p.1 p.2).encard} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
    constructor
    · intro hp
      rw [hp]
      exact ⟨le_rfl, by exact_mod_cast Nat.lt_succ_self m⟩
    · intro hp
      exact le_antisymm (by exact ENat.lt_natCast_add_one_iff.mp (by simpa using hp.2)) hp.1
  rw [he]
  exact (measurable_slice_ge F m).diff (measurable_slice_ge F (m+1))

lemma deficit_conversion {n : ℕ} (hn : 0 < n) (F : ℂ[X])
    (hF : F.Monic) (hd : F.natDegree = n) :
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (n:ℝ≥0∞) - ((slice F θ h).encard : ℝ≥0∞)) =
    ENNReal.ofReal ((1/2:ℝ) * ∫ θ in Set.Ioo (0:ℝ) Real.pi, ∫ h : ℝ,
      ((n:ℝ) - ((slice F θ h).ncard:ℝ))) := by
  let d : ℝ × ℝ → ℝ := fun p => (n:ℝ) - ((slice F p.1 p.2).ncard:ℝ)
  have hm : Measurable d := by
    apply measurable_const.sub
    have h := (measurable_of_countable (fun x : ℕ∞ => (x.toNat:ℝ))).comp (measurable_slice_encard F)
    exact h
  let f : ℝ → ℝ := fun θ => ∫ h : ℝ, d (θ,h)
  have hfm : StronglyMeasurable f := hm.stronglyMeasurable.integral_prod_right'
  let R : ℝ := (∑ r ∈ F.roots.toFinset, ‖r‖) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hRroot : ∀ r ∈ F.roots, ‖r‖ < R := by
    intro r hr
    have h := Finset.single_le_sum (f:=fun r : ℂ => ‖r‖)
      (fun a _ => norm_nonneg a) (Multiset.mem_toFinset.mpr hr)
    dsimp [R]
    linarith
  let B : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => (n:ℝ))
  have hBint : Integrable B volume := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hgood (θ : ℝ) (hg : Real.sin ((n:ℝ)*θ) ≠ 0) (h : ℝ) :
      0 ≤ d (θ,h) ∧ d (θ,h) ≤ B h ∧
      ENNReal.ofReal (d (θ,h)) = (n:ℝ≥0∞) - ((slice F θ h).encard : ℝ≥0∞) := by
    have hle := slice_upper F hF hd θ h hg
    have hfin := Set.finite_of_encard_le_coe hle
    have hcard : (slice F θ h).ncard ≤ n := (Set.encard_le_coe_iff_finite_ncard_le.mp hle).2
    have hncard : ((slice F θ h).ncard:ℝ) ≤ n := by exact_mod_cast hcard
    have h0 : 0 ≤ d (θ,h) := sub_nonneg.mpr hncard
    refine ⟨h0, ?_, ?_⟩
    · by_cases hmem : h ∈ Set.Icc (-R) R
      · rw [show B h = (n:ℝ) from Set.indicator_of_mem hmem _]
        exact sub_le_self _ (Nat.cast_nonneg _)
      · have hbig : R < |h| := by
          by_contra! ht
          exact hmem (abs_le.mp ht)
        have hh : h ≠ 0 := by intro he; simp [he] at hbig; linarith
        have hl := slice_lower F hF hd θ h hg hh (fun r hr => (hRroot r hr).trans hbig)
        have he := le_antisymm hle hl
        rw [← hfin.cast_ncard_eq] at he
        have hnc : (slice F θ h).ncard = n := by exact_mod_cast he
        simp [d, B, hmem, hnc]
    · dsimp [d]
      rw [ENNReal.ofReal_sub (n:ℝ) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  have hinner (θ : ℝ) (hg : Real.sin ((n:ℝ)*θ) ≠ 0) :
      Integrable (fun h => d (θ,h)) volume := by
    apply hBint.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ fun h => by
      change ‖d (θ,h)‖ ≤ B h
      rw [Real.norm_of_nonneg (hgood θ hg h).1]
      exact (hgood θ hg h).2.1
  have hbounds : ∀ᵐ θ : ℝ ∂volume, 0 ≤ f θ ∧ f θ ≤ ∫ h : ℝ, B h := by
    filter_upwards [good_ae hn] with θ hg
    exact ⟨integral_nonneg (fun h => (hgood θ hg h).1),
      integral_mono (hinner θ hg) hBint (fun h => (hgood θ hg h).2.1)⟩
  have hfi : IntegrableOn f (Set.Ioo 0 Real.pi) volume := by
    apply (integrableOn_const (C:=∫ h : ℝ, B h) (s:=Set.Ioo 0 Real.pi) (μ:=volume) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hbounds (s:=Set.Ioo (0:ℝ) Real.pi)] with θ hθ
    rw [Real.norm_of_nonneg hθ.1]
    exact hθ.2
  have hfn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0:ℝ) Real.pi)] f :=
    ae_restrict_of_ae (hbounds.mono fun θ hθ => hθ.1)
  have hEq : (∫⁻ θ in Set.Ioo (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (n:ℝ≥0∞) - ((slice F θ h).encard : ℝ≥0∞)) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0:ℝ) Real.pi, f θ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi hfn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (good_ae hn) (s:=Set.Ioo (0:ℝ) Real.pi)] with θ hg
    rw [show f θ = ∫ h : ℝ, d (θ,h) from rfl,
      ofReal_integral_eq_lintegral_ofReal (hinner θ hg) (ae_of_all _ fun h => (hgood θ hg h).1)]
    exact lintegral_congr fun h => (hgood θ hg h).2.2.symm
  rw [← restrict_Ioo_eq_restrict_Icc, hEq, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  change (2:ℝ≥0∞)⁻¹ * _ = ENNReal.ofReal (1/2:ℝ) * _
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num
  rfl

end
end OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H1
  dsimp only
  intro n hn F hF hd hbound
  simp only [Nat.cast_zero, zero_mul, sub_zero, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero, one_mul]
  change (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
    (n:ℝ≥0∞) - ((OMA.AuxStep.slice F θ h).encard : ℝ≥0∞)) ≤ _
  rw [OMA.AuxStep.deficit_conversion (by omega) F hF hd]
  exact ENNReal.ofReal_le_ofReal hbound
