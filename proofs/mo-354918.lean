import OMAStatements.S_mo_354918
import Mathlib

-- Problem: mo-354918
-- Upstream: https://mathoverflow.net/questions/354918
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.EG

noncomputable def E (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)

lemma E_add (a b : ℂ) : E (a + b) = E a * E b := by
  unfold E; rw [← Complex.exp_add]; congr 1; ring

lemma E_nat (j : ℕ) (a : ℂ) : E ((j : ℂ) * a) = E a ^ j := by
  unfold E; rw [← Complex.exp_nat_mul]; congr 1; ring

lemma E_one : E 1 = 1 := by
  unfold E; rw [mul_one]; exact Complex.exp_two_pi_mul_I

lemma E_norm (a : ℂ) (h : 0 < a.im) : ‖E a‖ < 1 := by
  unfold E
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : (2 * Real.pi * Complex.I * a).re = -(2 * Real.pi * a.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this]
  have := Real.pi_pos
  have : 0 < 2 * Real.pi * a.im := by positivity
  linarith

lemma summ (τ σ w : ℂ) (h1 : 0 < τ.im) (h2 : 0 < σ.im) :
    Summable (fun jk : ℕ × ℕ => E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + w)) := by
  have a := summable_geometric_of_norm_lt_one (E_norm τ h1)
  have b := summable_geometric_of_norm_lt_one (E_norm σ h2)
  have c := (summable_mul_of_summable_norm a.norm b.norm).mul_right (E w)
  refine c.congr fun jk => ?_
  rw [E_add, E_add, E_nat, E_nat]

lemma summ_inv {ι : Type*} (b : ι → ℂ) (hb : Summable b) :
    Summable (fun i => b i / (1 - b i)) := by
  refine Summable.of_norm_bounded_eventually (g := fun i => 2 * ‖b i‖) (hb.norm.mul_left 2) ?_
  have h := hb.norm.tendsto_cofinite_zero
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi
  have h3 : 1 - ‖b i‖ ≤ ‖1 - b i‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (b i)
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (b i)]

lemma mult {ι : Type*} (f : ι → ℂ) (hf : Summable f) : Multipliable (fun i => 1 + f i) :=
  multipliable_one_add_of_summable hf.norm

lemma inj_shift : Function.Injective (fun jk : ℕ × ℕ => (jk.1 + 1, jk.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa using h

lemma inj_row (j : ℕ) : Function.Injective (fun k : ℕ => (j, k)) := by
  intro a b h
  simpa using h

lemma split (f : ℕ × ℕ → ℂ) (hf : Summable f) :
    ∏' jk, (1 + f jk) = (∏' k : ℕ, (1 + f (0, k))) * ∏' jk : ℕ × ℕ, (1 + f (jk.1 + 1, jk.2)) := by
  have r (j : ℕ) : Multipliable (fun k : ℕ => 1 + f (j, k)) :=
    mult _ (hf.comp_injective (inj_row j))
  have s : Multipliable (fun jk : ℕ × ℕ => 1 + f (jk.1 + 1, jk.2)) :=
    mult _ (hf.comp_injective inj_shift)
  have h1 := (mult f hf).hasProd.prod_fiberwise (fun j => (r j).hasProd)
  have h2 := s.hasProd.prod_fiberwise (fun j => (r (j + 1)).hasProd)
  rw [← h1.tprod_eq, ← h2.tprod_eq]
  exact tprod_eq_zero_mul' (f := fun j : ℕ => ∏' k : ℕ, (1 + f (j, k))) h2.multipliable

noncomputable def G (z τ σ : ℂ) : ℂ := ∏' jk : ℕ × ℕ,
  (1 - E (((jk.1 + 1 : ℕ) : ℂ) * τ + ((jk.2 + 1 : ℕ) : ℂ) * σ - z)) /
  (1 - E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + z))

noncomputable def T (z σ : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - E ((k : ℂ) * σ + z)) * (1 - E (((k + 1 : ℕ) : ℂ) * σ - z))

lemma one_add_inv (b : ℂ) (h : b ≠ 1) : 1 + b / (1 - b) = (1 - b)⁻¹ := by
  have : 1 - b ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp
  ring

lemma symm (z τ σ : ℂ) : G z τ σ = G z σ τ := by
  unfold G
  rw [← (Equiv.prodComm ℕ ℕ).tprod_eq]
  refine tprod_congr fun jk => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (((jk.2 + 1 : ℕ) : ℂ) * τ), add_comm ((jk.2 : ℂ) * τ)]

lemma period (z τ σ : ℂ) : G (z + 1) τ σ = G z τ σ := by
  unfold G
  refine tprod_congr fun jk => ?_
  have h (w : ℂ) : E (w + 1) = E w := by rw [E_add, E_one, mul_one]
  rw [← add_assoc, h, ← h (_ - (z + 1))]
  congr 4
  ring

lemma core (z τ σ : ℂ) (h1 : 0 < τ.im) (h2 : 0 < σ.im)
    (hne : ∀ j k : ℕ, E ((j : ℂ) * τ + (k : ℂ) * σ + z) ≠ 1) :
    Multipliable (fun jk : ℕ × ℕ =>
      (1 - E (((jk.1 + 1 : ℕ) : ℂ) * τ + ((jk.2 + 1 : ℕ) : ℂ) * σ - z)) /
      (1 - E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + z))) ∧
    G (z + τ) τ σ = T z σ * G z τ σ := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ × ℕ → ℂ, b = fun jk => E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + z) :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ → ℂ,
    f = fun jk => -E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + (σ - z)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ × ℕ → ℂ, g = fun jk => b jk / (1 - b jk) := ⟨_, rfl⟩
  have sb : Summable b := hb ▸ summ τ σ z h1 h2
  have sf : Summable f := hf ▸ (summ τ σ (σ - z) h1 h2).neg
  have sg : Summable g := hg ▸ summ_inv b sb
  have bne (jk) : b jk ≠ 1 := by rw [hb]; exact hne _ _
  have gi (jk) : 1 + g jk = (1 - b jk)⁻¹ := by rw [hg]; exact one_add_inv _ (bne jk)
  have mf' : Multipliable (fun jk : ℕ × ℕ => 1 + f (jk.1 + 1, jk.2)) :=
    mult _ (sf.comp_injective inj_shift)
  have mg' : Multipliable (fun jk : ℕ × ℕ => 1 + g (jk.1 + 1, jk.2)) :=
    mult _ (sg.comp_injective inj_shift)
  have e1 : (fun jk : ℕ × ℕ =>
      (1 - E (((jk.1 + 1 : ℕ) : ℂ) * τ + ((jk.2 + 1 : ℕ) : ℂ) * σ - z)) /
      (1 - E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + z))) =
      fun jk => (1 + f (jk.1 + 1, jk.2)) * (1 + g jk) := by
    funext jk
    rw [gi, div_eq_mul_inv, hf, hb]
    simp only [← sub_eq_add_neg]
    congr 3
    push_cast; ring
  have e2 : (fun jk : ℕ × ℕ =>
      (1 - E (((jk.1 + 1 : ℕ) : ℂ) * τ + ((jk.2 + 1 : ℕ) : ℂ) * σ - (z + τ))) /
      (1 - E ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + (z + τ)))) =
      fun jk => (1 + f jk) * (1 + g (jk.1 + 1, jk.2)) := by
    funext jk
    rw [gi, div_eq_mul_inv, hf, hb]
    simp only [← sub_eq_add_neg]
    have x1 : ((jk.1 + 1 : ℕ) : ℂ) * τ + ((jk.2 + 1 : ℕ) : ℂ) * σ - (z + τ) =
      (jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + (σ - z) := by push_cast; ring
    have x2 : (jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + (z + τ) =
      ((jk.1 + 1 : ℕ) : ℂ) * τ + (jk.2 : ℂ) * σ + z := by push_cast; ring
    rw [x1, x2]
  have e3 : (fun k : ℕ => (1 - E ((k : ℂ) * σ + z)) * (1 - E (((k + 1 : ℕ) : ℂ) * σ - z))) =
      fun k => (1 + -b (0, k)) * (1 + f (0, k)) := by
    funext k
    rw [hf, hb]
    simp only [← sub_eq_add_neg]
    have x1 : ((k + 1 : ℕ) : ℂ) * σ - z =
      ((0 : ℕ) : ℂ) * τ + (k : ℂ) * σ + (σ - z) := by push_cast; ring
    have x2 : (k : ℂ) * σ + z = ((0 : ℕ) : ℂ) * τ + (k : ℂ) * σ + z := by push_cast; ring
    rw [x1, x2]
  have mb0 : Multipliable (fun k : ℕ => 1 + -b (0, k)) :=
    mult _ (sb.comp_injective (inj_row 0)).neg
  have mf0 : Multipliable (fun k : ℕ => 1 + f (0, k)) :=
    mult _ (sf.comp_injective (inj_row 0))
  have mg0 : Multipliable (fun k : ℕ => 1 + g (0, k)) :=
    mult _ (sg.comp_injective (inj_row 0))
  have hx : (∏' k : ℕ, (1 + -b (0, k))) * ∏' k : ℕ, (1 + g (0, k)) = 1 := by
    rw [← Multipliable.tprod_mul mb0 mg0]
    refine (tprod_congr fun k => ?_).trans tprod_one
    rw [gi, ← sub_eq_add_neg]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (bne _).symm)
  refine ⟨e1 ▸ mf'.mul (mult g sg), ?_⟩
  unfold G T
  rw [e1, e2, e3, Multipliable.tprod_mul (mult f sf) mg', Multipliable.tprod_mul mf' (mult g sg),
    Multipliable.tprod_mul mb0 mf0, split f sf, split g sg]
  linear_combination (-(∏' k : ℕ, (1 + f (0, k))) * (∏' jk : ℕ × ℕ, (1 + f (jk.1 + 1, jk.2))) *
    (∏' jk : ℕ × ℕ, (1 + g (jk.1 + 1, jk.2)))) * hx

end OMA.EG

theorem OMA.solution : type_of% @OMA.S_mo_354918.main := by
  intro z τ σ h1 h2 hne
  have c1 := OMA.EG.core z τ σ h1 h2 hne
  have c2 := OMA.EG.core z σ τ h2 h1 (fun j k => by
    rw [add_comm ((j : ℂ) * σ)]; exact hne k j)
  refine ⟨c1.1, OMA.EG.symm z τ σ, OMA.EG.period z τ σ, c1.2, ?_⟩
  have h := c2.2
  rw [OMA.EG.symm (z + σ), OMA.EG.symm z σ τ] at h
  exact h
