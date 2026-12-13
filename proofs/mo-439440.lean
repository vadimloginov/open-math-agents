import OMAStatements.S_mo_439440
import Mathlib

-- Problem: mo-439440
-- Upstream: https://mathoverflow.net/questions/439440
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal Set OMA.S_mo_439440

namespace OMA.Aux_mo_439440

lemma block {X : Set ℝ} (D : Set X) (hd : D.Countable)
    (h : ∀ A : Set X, IsClosed A → #A = #X → (A ∩ D).Nonempty) :
    ¬ HasUncountableDisjointClosed X := by
  rintro ⟨ι, hi, F, hc, hm, hp⟩
  choose f hf using fun i => h (F i) (hc i) (hm i)
  let g : ι → D := fun i => ⟨f i, (hf i).2⟩
  have := hd.to_subtype
  apply hi
  apply Function.Injective.countable (f := g)
  intro i j he
  have he' : f i = f j := congrArg Subtype.val he
  by_contra hn
  exact disjoint_left.mp (hp hn) (hf i).1 (he'.symm ▸ (hf j).1)

lemma qcase (X : Set ℝ) (hx : ℵ₀ < #X) (hc : ℵ₀ < (#X).ord.cof)
    (hq : IsQSet X) : HasUncountableDisjointClosed X := by
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(X × X) = #X by
    simpa only [mk_prod, lift_id] using mul_eq_self hx.le)
  have pick (i : X) : ∃ A : Set X, IsClosed A ∧ #A = #X ∧
      A ⊆ range (fun j => e (i,j)) := by
    obtain ⟨C, hC, hu⟩ := hq (range (fun j => e (i,j)))
    have hm : #(⋃ n, C n) = #X := by
      rw [← hu]
      exact mk_range_eq _ (fun _ _ h => (Prod.mk.inj (e.injective h)).2)
    by_contra! hn
    have hl (n : ℕ) : #(C n) < #X :=
      lt_of_le_of_ne (mk_set_le _) (fun he => hn _ (hC n) he (hu.symm ▸ subset_iUnion C n))
    exact hm.not_lt ( (mk_iUnion_le C).trans_lt
      (mul_lt_of_lt hx.le (by rwa [mk_nat]) (iSup_lt_of_lt_cof_ord (by rwa [mk_nat]) hl)))
  choose F hF hm hs using pick
  refine ⟨X, fun h => hx.not_ge mk_le_aleph0, F, hF, hm, ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a, ha⟩ := hs i hi
  obtain ⟨b, hb⟩ := hs j hj
  exact hij (Prod.mk.inj (e.injective (ha.trans hb.symm))).1

lemma full : HasUncountableDisjointClosed (Set.univ : Set ℝ) := by
  let C := ℕ → Bool
  let e : C × C ≃ₜ cantorSet :=
    Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
      ((Homeomorph.piCongrLeft (Y := fun _ : ℕ => Bool) Equiv.natSumNatEquivNat).trans
        cantorSetHomeomorphNatToBool.symm)
  let f : C × C → (Set.univ : Set ℝ) := fun p => ⟨e p, mem_univ _⟩
  have hf : Function.Injective f := fun _ _ h =>
    e.injective (Subtype.ext (congrArg (fun x : (Set.univ : Set ℝ) => x.val) h))
  have cf : Continuous f := (continuous_subtype_val.comp e.continuous).subtype_mk _
  have hm : #C = 𝔠 := by simp only [C, mk_arrow, lift_id, mk_bool, mk_nat, two_power_aleph0]
  refine ⟨C, fun h => aleph0_lt_continuum.not_ge (hm ▸ mk_le_aleph0 (α := C)),
    fun i => range (fun j => f (i,j)), ?_, ?_, ?_⟩
  · intro i
    exact (isCompact_range (cf.comp (continuous_const.prodMk continuous_id))).isClosed
  · intro i
    rw [mk_range_eq _ (fun _ _ h => (Prod.mk.inj (hf h)).2), hm, mk_univ, mk_real]
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (Prod.mk.inj (hf hb.symm)).1

lemma concentrated (X : Set ℝ) (hx : ℵ₀ < #X) (hc : IsConcentratedOnCountable X) :
    ¬ HasUncountableDisjointClosed X := by
  obtain ⟨D, hs, hd, hu⟩ := hc
  apply block (Subtype.val ⁻¹' D) (hd.preimage (Subtype.val_injective (p := fun x => x ∈ X)))
  intro A hA hm
  obtain ⟨T, ht, rfl⟩ := isClosed_induced_iff.mp hA
  by_contra hn
  have sub : D ⊆ Tᶜ := fun x h hx' => hn ⟨⟨x, hs h⟩, hx', h⟩
  have hc' := hu _ ht.isOpen_compl sub
  have small : (Subtype.val ⁻¹' T : Set X).Countable :=
    (hc'.preimage (Subtype.val_injective (p := fun x => x ∈ X))).mono
          (by intro x h; exact ⟨x.property, fun hn' => hn' h⟩)
  exact hx.not_ge (hm ▸ le_aleph0_iff_set_countable.mpr small)

open Ordinal in
lemma cover (α : Type) (ha : ℵ₀ < #α) (hc : (#α).ord.cof = ℵ₀) :
    ∃ B : ℕ → Set α, (∀ n, #(B n) < #α) ∧ (⋃ n, B n) = Set.univ := by
  obtain ⟨_, _, he⟩ := exists_ord_eq_type_lt α
  have : NoMaxOrder α := by
    rw [← isSuccPrelimit_type_lt_iff, ← he]
    exact (isSuccLimit_ord ha.le).isSuccPrelimit
  obtain ⟨s, hs, ht⟩ := exists_ord_cof_eq α
  have hm : #s = #ℕ := by
    rw [mk_nat, ← hc, he, cof_type, ← card_ord (Order.cof α), ← ht, card_type]
  obtain ⟨e⟩ := Cardinal.eq.mp hm
  refine ⟨fun n => Iio (e.symm n).val, fun n => mk_Iio_lt _ he, ?_⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨y, hy, hxy⟩ := hs (exists_gt x).choose
  refine mem_iUnion.mpr ⟨e ⟨y,hy⟩, ?_⟩
  rw [e.symm_apply_apply]
  exact (exists_gt x).choose_spec.trans_le hxy

lemma initial (κ : Cardinal.{0}) (hk : ℵ₀ < κ) (F : ℕ → Set ℝ)
    (hf : ∀ n, #(F n) < κ) (N : ℕ) :
    #(⋃ n < N, F n) < κ := by
  induction N with
  | zero => simpa using (aleph0_pos.trans hk)
  | succ n ih =>
    rw [Set.biUnion_lt_succ]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hk.le ih (hf n))

lemma singular (κ : Cardinal.{0}) (hk : ℵ₀ < κ) (hr : κ ≤ 𝔠) (hc : κ.ord.cof = ℵ₀) :
    ∃ X : Set ℝ, #X = κ ∧ ¬ HasUncountableDisjointClosed X ∧
      ∀ A B : Set X, IsClosed A → IsClosed B →
        #A = κ → #B = κ → (A ∩ B).Nonempty := by
  obtain ⟨B,hB,hu⟩ := cover κ.out (by rwa [mk_out]) (by rwa [mk_out])
  simp only [mk_out] at hB
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have he (n : ℕ) : Nonempty (B n ↪ Ioo 0 (r n)) := by
    rw [← Cardinal.le_def, mk_Ioo_real (by unfold r; positivity)]
    exact (hB n).le.trans hr
  let e := fun n => Classical.choice (he n)
  let f (n : ℕ) (x : B n) : ℝ := e n x
  let F (n : ℕ) := range (f n)
  have hm (n : ℕ) : #(F n) = #(B n) :=
    mk_range_eq _ (fun _ _ h => (e n).injective (Subtype.ext h))
  have hl (n : ℕ) : #(F n) < κ := (hm n).trans_lt (hB n)
  let X := insert (0 : ℝ) (⋃ n, F n)
  have hx : #X = κ := by
    apply le_antisymm
    · apply mk_insert_le.trans
      have hub : #(⋃ n, F n) ≤ κ := by
        apply (mk_iUnion_le F).trans
        rw [mk_nat]
        exact (mul_le_mul' hk.le (ciSup_le' fun n => (hl n).le)).trans (mul_eq_self hk.le).le
      exact (add_le_add hub (one_lt_aleph0.le.trans hk.le)).trans (add_eq_self hk.le).le
    · by_contra! h
      have hsmall : #(⋃ n, B n) < κ := by
        apply (mk_iUnion_le B).trans_lt
        rw [mk_nat]
        apply mul_lt_of_lt hk.le hk
        apply lt_of_le_of_lt _ h
        apply ciSup_le'
        intro n
        rw [← hm]
        exact mk_le_mk_of_subset ((subset_iUnion F n).trans (subset_insert _ _))
      rw [hu, mk_univ, mk_out] at hsmall
      exact hsmall.false
  let z : X := ⟨0, mem_insert _ _⟩
  have hit (A : Set X) (ha : IsClosed A) (hmA : #A = κ) : z ∈ A := by
    obtain ⟨T, ht, rfl⟩ := isClosed_induced_iff.mp ha
    by_contra hn
    have hz : (0 : ℝ) ∈ Tᶜ := hn
    obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp ht.isOpen_compl 0 hz
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd))
    have sub : Subtype.val '' (Subtype.val ⁻¹' T : Set X) ⊆ ⋃ n < N, F n := by
      rintro _ ⟨⟨x,hx'⟩, hxt, rfl⟩
      change x ∈ T at hxt
      rcases hx' with h0 | hu'
      · exact (hz (h0 ▸ hxt)).elim
      obtain ⟨n, hn'⟩ := mem_iUnion.mp hu'
      refine mem_iUnion₂.mpr ⟨n, ?_, hn'⟩
      by_contra! hge
      obtain ⟨a, rfl⟩ := hn'
      have hi : f n a ∈ Ioo 0 (r n) := (e n a).property
      apply hb _ hxt
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hi.1]
      exact hi.2.trans (hN n hge)
    have hlt := (mk_le_mk_of_subset sub).trans_lt (initial κ hk F hl N)
    rw [mk_image_eq Subtype.val_injective, hmA] at hlt
    exact hlt.false
  refine ⟨X, hx, block {z} (countable_singleton _) ?_, ?_⟩
  · intro A ha hmA
    exact ⟨z, hit A ha (hmA.trans hx), rfl⟩
  · intro A B ha hb ma mb
    exact ⟨z, hit A ha ma, hit B hb mb⟩

end OMA.Aux_mo_439440

open OMA.Aux_mo_439440

theorem OMA.solution : type_of% @OMA.S_mo_439440.main := by
  exact ⟨qcase, singular, concentrated, full⟩
