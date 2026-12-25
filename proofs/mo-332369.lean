import OMAStatements.S_mo_332369
import Mathlib
-- ID: mo-332369
-- UTC: 2026-12-25T10:28:24.282Z
-- SHA: c2fb9b2b0d54abee6c98fd960d1f946ee7aa81f9
-- Model: GPT-6
open Matrix Matrix.SpecialLinearGroup OMA.S_mo_332369
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332369.main := by
  intro p hp
  have full (H : Subgroup (G p)) (h : H.FiniteIndex) : H = ⊤ := by
    let N := H.normalCore
    have hn : (N.index : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Subgroup.FiniteIndex.index_ne_zero (H := N))
    apply top_unique
    intro g _
    apply H.normalCore_le
    refine SL2.transvection_induction (fun x => x ∈ N) ?_ (fun _ _ => N.mul_mem) g
    intro i j hij c
    let t := SpecialLinearGroup.transvection hij (c / N.index)
    have pow (m : ℕ) : t ^ m = SpecialLinearGroup.transvection hij ((m : ℚ_[p]) * (c / N.index)) := by
      induction m with
      | zero => simp [transvection_coeff_zero]
      | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, transvection_add]
    have ht := N.pow_index_mem t
    rwa [pow, mul_div_cancel₀ _ hn] at ht
  have fin (F : Type) [Group F] [Finite F] (f : G p →* F) : f = 1 := by
    apply MonoidHom.ext
    intro x
    change x ∈ f.ker
    rw [full f.ker (by infer_instance)]
    trivial
  have res (E : Type) [Group E] (h : ResFin E) (f : G p →* E) : f = 1 := by
    apply MonoidHom.ext
    intro x
    change f x = 1
    by_contra hx
    obtain ⟨N,hN,hi,hn⟩ := h _ hx
    apply hn
    rw [← QuotientGroup.eq_one_iff]
    exact DFunLike.congr_fun (fin _ ((QuotientGroup.mk' N).comp f)) x
  refine ⟨⟨full,fin,res,?_⟩, ?_, ?_, ?_⟩
  · intro E _ _ _ _ _ _
    suffices h : ResFin E from ⟨h,res E h⟩
    intro e he
    obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isClosed_singleton (X := E) (x := e)).isOpen_compl (show (1 : E) ≠ e from he.symm)
    exact ⟨H.toSubgroup, inferInstance, Subgroup.finiteIndex_of_finite_quotient, fun h => hH h rfl⟩
  · let K : Subgroup (G p) :=
      { carrier := {g | ∀ i j, ‖g.val i j‖ ≤ 1}
        one_mem' := by
          intro i j
          simp [Matrix.one_apply]; split <;> simp
        mul_mem' := by
          intro x y hx hy i j
          change ‖(x.val * y.val) i j‖ ≤ 1
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          apply le_trans (Padic.nonarchimedean _ _)
          apply max_le <;> rw [norm_mul] <;> exact mul_le_one₀ (hx _ _) (norm_nonneg _) (hy _ _)
        inv_mem' := by
          intro x hx i j
          change ‖(↑(x⁻¹) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1
          rw [coe_inv, adjugate_fin_two]
          fin_cases i <;> fin_cases j <;> simp <;> apply hx }
    have op : IsOpen (K : Set (G p)) := by
      change IsOpen {g : G p | ∀ i j, ‖g.val i j‖ ≤ 1}
      simp only [Set.setOf_forall]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      have hc : Continuous (fun g : G p => g.val i j) := by fun_prop
      simpa [Set.preimage, Metric.closedBall] using
        (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage hc
    have idx : K.index = 0 := by
      by_contra hn
      let g : G p := SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) (p : ℚ_[p])⁻¹
      have hg : g ∈ K := by rw [full K ⟨hn⟩]; trivial
      have hh := hg 0 1
      have big : 1 < ‖(p : ℚ_[p])‖⁻¹ :=
        one_lt_inv₀ (norm_pos_iff.mpr (by exact_mod_cast hp.out.ne_zero)) |>.mpr Padic.norm_p_lt_one
      exact big.not_ge (by simpa [g, transvection_coe] using hh)
    refine ⟨K, fun _ => Iff.rfl, op, idx, ?_⟩
    intro D _ _ _ φ cont sur
    refine ⟨op.preimage cont, (K.index_comap_of_surjective sur).trans idx, ?_⟩
    intro H hle hfin
    have hk : φ.ker ≤ H := (Subgroup.ker_le_comap φ K).trans hle
    have hm : H.map φ = ⊤ := full _ ⟨by
      rw [H.index_map_eq sur hk]
      exact hfin.index_ne_zero⟩
    rw [← Subgroup.comap_map_eq_self hk, hm, Subgroup.comap_top]
  · intro D E _ _ h f i g
    exact DFunLike.congr_fun (res _ h (f.comp i)) g
  · intro D A E _ _ _ φ ι sur inj hs
    have h : ¬ ∃ f : A →* D, Function.Surjective f := by
      rintro ⟨f,hf⟩
      obtain ⟨a,ha⟩ := (sur.comp hf) (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1)
      change φ (f a) = _ at ha
      rw [show a = 1 from inj (Subsingleton.elim _ _), map_one, map_one] at ha
      have hh := congrArg (fun x : G p => x.val 0 1) ha
      simp [transvection_coe] at hh
    exact ⟨h, ⟨fun e => h ⟨e.toMonoidHom,e.surjective⟩⟩⟩
