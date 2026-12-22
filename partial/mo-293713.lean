import OMAStatements.S_mo_293713
import Mathlib
-- ID: mo-293713
-- UTC: 2026-12-22T19:43:11Z
-- SHA: 1180a505221851ab016ee9c76ac999db8c1b1500
-- Model: GPT-6
-- Missing: estimates yielding a classical closed subspace from the splitting.
open OMA.S_mo_293713
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]

theorem OMA.partial_1 (h : IsBanachLattice E) {a : E} (ha : 0 < a)
    (hn : ¬ IsLatticeAtom a) :
    ∃ b c : E, 0 < b ∧ 0 < c ∧ b ≤ a ∧ c ≤ a ∧ b ⊓ c = 0 ∧ ‖b‖ = ‖c‖ := by
  let : IsOrderedAddMonoid E := { add_le_add_left := fun x y hxy z => h.1 x y z hxy }
  let : HasSolidNorm E := ⟨fun {x y} => h.2.2 x y⟩
  have hn' : ¬ ∀ x : E, 0 ≤ x → x ≤ a → ∃ t : ℝ, x = t • a := fun q => hn ⟨ha,q⟩
  push Not at hn'
  obtain ⟨x,hx,hxa,hne⟩ := hn'
  let d := fun t : ℝ => x - t • a
  let f := fun t : ℝ => ‖(d t)⁻‖ - ‖(d t)⁺‖
  have hd : Continuous d := continuous_const.sub (continuous_id.smul continuous_const)
  have hf : Continuous f :=
    (continuous_negPart.comp hd).norm.sub (continuous_posPart.comp hd).norm
  have h0 : f 0 ≤ 0 := by
    have e : 0 ≤ d 0 := by simpa [d] using hx
    simp [f, negPart_eq_zero.mpr e]
  have h1 : 0 ≤ f 1 := by
    have e : d 1 ≤ 0 := by simpa [d] using sub_nonpos.mpr hxa
    simp [f, posPart_eq_zero.mpr e]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0,h1⟩)
  have eq : ‖(d t)⁺‖ = ‖(d t)⁻‖ := (sub_eq_zero.mp he).symm
  have nz : (d t)⁺ ≠ 0 := by
    intro e
    have en : (d t)⁻ = 0 := norm_eq_zero.mp (eq.symm.trans (by rw [e,norm_zero]))
    exact hne t (sub_eq_zero.mp (show d t = 0 by rw [← posPart_sub_negPart (d t), e,en,sub_self]))
  have nz' : (d t)⁻ ≠ 0 := fun e => nz (norm_eq_zero.mp (eq.trans (by rw [e,norm_zero])))
  refine ⟨_,_,lt_of_le_of_ne (posPart_nonneg _) nz.symm,
    lt_of_le_of_ne (negPart_nonneg _) nz'.symm, ?_, ?_, posPart_inf_negPart_eq_zero _, eq⟩
  · exact sup_le ((sub_le_self x (h.2.1 t a ht.1 ha.le)).trans hxa) ha.le
  · have e := h.2.1 (1-t) a (sub_nonneg.mpr ht.2) ha.le
    rw [sub_smul, one_smul, sub_nonneg] at e
    rw [negPart_def, show -d t = t • a - x from neg_sub _ _]
    exact sup_le ((sub_le_self _ hx).trans e) ha.le

theorem OMA.partial_2 (h : IsBanachLattice E) (hn : ¬ @IsDiscrete E _ _ _) :
    ∃ a : E, ∃ u : ℕ → E, (∀ n, 0 < u n ∧ u n ≤ a) ∧
      Pairwise (fun i j => u i ⊓ u j = 0) := by
  unfold OMA.S_mo_293713.IsDiscrete at hn
  push Not at hn
  obtain ⟨a, ha, hn⟩ := hn
  let S := {x : E // 0 < x ∧ x ≤ a}
  have split : ∀ x : S, ∃ b c : S, b.val ≤ x.val ∧ c.val ≤ x.val ∧ b.val ⊓ c.val = 0 := by
    intro x
    obtain ⟨b,c,hb,hc,hbx,hcx,he,_⟩ :=
      OMA.partial_1 h x.property.1 (fun e => hn x.val e x.property.2)
    exact ⟨⟨b,hb,hbx.trans x.property.2⟩,⟨c,hc,hcx.trans x.property.2⟩,hbx,hcx,he⟩
  choose b c hs using split
  let r : ℕ → S := Nat.rec ⟨a,ha,le_rfl⟩ (fun _ x => c x)
  let u := fun n => (b (r n)).val
  have hr : Antitone (fun n => (r n).val) :=
    antitone_nat_of_succ_le (fun n => (hs (r n)).2.1)
  have he : ∀ i j, i < j → u i ⊓ u j = 0 := by
    intro i j hij
    have le : u j ≤ (c (r i)).val := (hs (r j)).1.trans (hr (show i+1 ≤ j from hij))
    exact le_antisymm ((inf_le_inf_left _ le).trans_eq (hs (r i)).2.2)
      (le_inf (b (r i)).property.1.le (b (r j)).property.1.le)
  refine ⟨a,u,fun n => (b (r n)).property, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact he i j hlt
  · rw [inf_comm]; exact he j i hgt
