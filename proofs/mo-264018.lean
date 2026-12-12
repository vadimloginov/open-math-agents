import OMAStatements.S_mo_264018
import Mathlib

-- Problem: mo-264018
-- Upstream: https://mathoverflow.net/questions/264018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_264018
open OMA.S_mo_264018

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}
instance : StarOrderedRing M.toStarSubalgebra := by
  apply StarOrderedRing.of_nonneg_iff' (fun h z => add_le_add_right h z)
  intro x
  constructor
  · intro hx
    have h : 0 ≤ (x.val : H →L[ℂ] H) := hx
    have hm : CFC.sqrt x.val ∈ M.toStarSubalgebra := by
      rw [CFC.sqrt_eq_real_sqrt _ h, cfcₙ_eq_cfc]
      exact cfc_mem (𝕜' := ℂ) Real.sqrt x.property
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    change x.val = star (CFC.sqrt x.val) * CFC.sqrt x.val
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq, CFC.sqrt_mul_sqrt_self _ h]
  · rintro ⟨s, rfl⟩
    exact star_mul_self_nonneg s.val

instance : PosSMulMono ℝ M.toStarSubalgebra :=
  ⟨fun _ hr a b hab => smul_le_smul_of_nonneg_left (show a.val ≤ b.val from hab) hr⟩


lemma det_add (τ : FaithfulNormalTracialState M) (X Y : M.toStarSubalgebra)
    (hx : IsStrictlyPositive X) (hy : IsStrictlyPositive Y) :
    Real.exp (τ.toLinearMap (CFC.log X)).re + Real.exp (τ.toLinearMap (CFC.log Y)).re ≤
      Real.exp (τ.toLinearMap (CFC.log (X + Y))).re := by
  let t := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
  have ht : t 1 = 1 := by
    change (τ.toLinearMap 1).re = 1
    rw [τ.normalized, Complex.one_re]
  have mono : Monotone t := by
    intro a b hab
    apply sub_nonneg.mp
    rw [← map_sub]
    exact (τ.positive _ (sub_nonneg.mpr hab)).1
  let a := Real.exp (t (CFC.log X))
  let b := Real.exp (t (CFC.log Y))
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hs := add_pos ha hb
  have hw : a / (a+b) + b / (a+b) = 1 := by rw [← add_div, div_self hs.ne']
  have h := CFC.concaveOn_log.2
    (IsStrictlyPositive.smul (inv_pos.mpr ha) hx)
    (IsStrictlyPositive.smul (inv_pos.mpr hb) hy)
    (div_pos ha hs).le (div_pos hb hs).le hw
  have scale (r : ℝ) (hr : 0 < r) (Z : M.toStarSubalgebra) :
      (r / (a+b)) • (r⁻¹ • Z) = (a+b)⁻¹ • Z := by
    rw [smul_smul, show r / (a+b) * r⁻¹ = (a+b)⁻¹ by field_simp]
  rw [scale a ha, scale b hb, ← smul_add] at h
  have trlog (r : ℝ) (hr : 0 < r) (Z : M.toStarSubalgebra) (hz : IsStrictlyPositive Z) :
      t (CFC.log (r⁻¹ • Z)) = -Real.log r + t (CFC.log Z) := by
    rw [CFC.log_smul' Z (inv_pos.mpr hr) hz, Algebra.algebraMap_eq_smul_one,
      map_add, map_smul, ht, smul_eq_mul, mul_one, Real.log_inv]
  have k := mono h
  rw [map_add, map_smul, map_smul, trlog a ha X hx, trlog b hb Y hy,
    trlog _ hs _ (hx.add_nonneg hy.nonneg), show Real.log a = _ from Real.log_exp _,
    show Real.log b = _ from Real.log_exp _, neg_add_cancel, neg_add_cancel,
    smul_zero, smul_zero, zero_add] at k
  exact (Real.log_le_iff_le_exp hs).mp (by
    change Real.log (a+b) ≤ t (CFC.log (X + Y))
    linarith only [k])

end OMA.Aux_mo_264018

open OMA.S_mo_264018 OMA.Aux_mo_264018

theorem OMA.solution : type_of% @OMA.S_mo_264018.main := by
  intro H _ _ _ M _ _ τ A B hA hB
  unfold fugledeKadisonDet
  refine le_csInf (Set.nonempty_Ioi.image _) ?_
  rintro _ ⟨ε, hε, rfl⟩
  have he := half_pos (show 0 < ε from hε)
  have bound (X : M.toStarSubalgebra) :
      fugledeKadisonDet τ X ≤ Real.exp (τ.toLinearMap (CFC.log (X + (ε/2) • 1))).re := by
    refine csInf_le ⟨0, ?_⟩ ⟨ε/2, he, rfl⟩
    rintro _ ⟨r, _, rfl⟩
    exact (Real.exp_pos _).le
  have hp : IsStrictlyPositive ((ε/2) • (1 : M.toStarSubalgebra)) :=
    IsStrictlyPositive.smul he isStrictlyPositive_one
  have h := det_add τ _ _ (hp.nonneg_add hA) (hp.nonneg_add hB)
  rw [add_add_add_comm A _ B, ← add_smul, add_halves] at h
  exact (add_le_add (bound A) (bound B)).trans h
