import OMAStatements.S_mo_55856
import Mathlib

-- Problem: mo-55856
-- Upstream: https://mathoverflow.net/questions/55856
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_55856
open OMA.S_mo_55856 CongruenceSubgroup Matrix

noncomputable def phi : Gamma0 17 →* (ZMod 17)ˣ :=
  (powMonoidHom 8).comp (Gamma0Map 17).toHomUnits

lemma value (g : Gamma0 17) : (phi g : ZMod 17) = (g.val 1 1 : ZMod 17) ^ 8 := rfl

lemma small (d : ZMod 17) (t : ℤ) (ht : |t| ≤ 2)
    (h : (t : ZMod 17) * d = 1 + d ^ 2) : d ^ 8 = 1 := by
  rw [abs_le] at ht
  obtain ⟨hl,hu⟩ := ht
  revert d
  interval_cases t <;> decide

lemma kills : relations 17 2 ≤ phi.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g hg
  change phi g = 1
  rcases hg with h | ⟨a,b,rfl⟩ | ⟨a,rfl⟩
  · apply Units.ext
    rw [value]
    apply small _ _ h
    have e := g.val.property
    rw [det_fin_two] at e
    have e' := congrArg (fun z : ℤ => (z : ZMod 17)) e
    simp only [Int.cast_sub, Int.cast_mul, Gamma0_mem.mp g.property, mul_zero,
      sub_zero, Int.cast_one] at e'
    rw [Int.cast_add, add_mul, e', sq]
  · simp only [map_mul, map_inv]
    rw [mul_right_comm (phi a) (phi b), mul_inv_cancel, one_mul, mul_inv_cancel]
  · rw [map_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, value, ← pow_mul]
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    have hn : (a.val 1 1 : ZMod 17) ≠ 0 := (Gamma0Map 17).toHomUnits a |>.ne_zero
    exact ZMod.pow_card_sub_one_eq_one hn

noncomputable def psi : H1 17 2 →* (ZMod 17)ˣ :=
  QuotientGroup.lift _ phi kills

lemma finiteH : Finite (H1 17 2) := by
  have : Group.FG (SpecialLinearGroup (Fin 2) ℤ) := by
    rw [Group.fg_def]
    exact ⟨{ModularGroup.S, ModularGroup.T}, by simpa using SpecialLinearGroup.SL2Z_generators⟩
  let q := QuotientGroup.mk' (relations 17 2)
  have sur : Function.Surjective q := QuotientGroup.mk_surjective
  let : CommGroup (H1 17 2) := { (inferInstance : Group (H1 17 2)) with
    mul_comm := by
      intro x y
      obtain ⟨a,rfl⟩ := sur x
      obtain ⟨b,rfl⟩ := sur y
      apply Commute.eq
      apply commutatorElement_eq_one_iff_commute.mp
      change q a * q b * (q a)⁻¹ * (q b)⁻¹ = 1
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Subgroup.subset_normalClosure (Or.inr (Or.inl ⟨a,b,rfl⟩))
      }
  have : Group.FG (H1 17 2) := Group.fg_of_surjective sur
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  obtain ⟨a,rfl⟩ := sur x
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨2, by decide, ?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure (Or.inr (Or.inr ⟨a,rfl⟩))

lemma entry (D i : ℕ) (hd : D.Coprime 17) (hi : i.Coprime D) :
    (liftCusp 17 D i).val 1 1 = (D : ℤ) := by
  have hc : D.Coprime (i * 17) := hi.symm.mul_right hd
  have e := Nat.gcd_eq_gcd_ab D (i * 17)
  rw [hc.gcd_eq_one, Nat.cast_one, Nat.cast_mul] at e
  let g : SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![D.gcdA (i * 17), (i : ℤ); -17 * D.gcdB (i * 17), (D : ℤ)], by
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
      convert e.symm using 1
      push_cast
      ring⟩
  have gm : g ∈ Gamma0 17 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (↑(17 : ℕ) : ℤ) ∣ -17 * D.gcdB (i * 17)
    exact ⟨-D.gcdB (i * 17), by push_cast; ring⟩
  have ex : ∃ a : Gamma0 17, a.val 0 1 = (i : ℤ) ∧ a.val 1 1 = (D : ℤ) :=
    ⟨⟨g,gm⟩, rfl,rfl⟩
  exact (Classical.epsilon_spec ex).2

lemma imageLift (D i : ℕ) (hd : D.Coprime 17) (hi : i.Coprime D) :
    (phi (liftCusp 17 D i) : ZMod 17) = (D : ZMod 17)^8 := by
  rw [value, entry D i hd hi, Int.cast_natCast]

lemma vanishes (D : ℕ) (χ : DirichletCharacter ℤ D) (hD : 1 < D)
    (hd : D.Coprime 17) (hn : χ ≠ 1) : psi (special 17 2 D χ) = 1 := by
  have : NeZero D := ⟨by omega⟩
  let u := phi (liftCusp 17 D 1)
  have aux (n : ℕ) :
      psi (((List.range n).map fun i =>
        (QuotientGroup.mk (liftCusp 17 D i) : H1 17 2) ^ (-(χ (i : ZMod D)))).prod)
        = u ^ (-(∑ i ∈ Finset.range n, χ (i : ZMod D))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, map_mul, ih,
        Finset.sum_range_succ, neg_add, _root_.zpow_add]
      simp only [List.map_singleton, List.prod_singleton, map_zpow]
      by_cases hi : n.Coprime D
      · have hu : phi (liftCusp 17 D n) = u := by
          apply Units.ext
          exact (imageLift D n hd hi).trans (imageLift D 1 hd (by simp)).symm
        change _ * phi (liftCusp 17 D n) ^ _ = _
        rw [hu]
      · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n D).mp hi)]
        simp
  have hs : ∑ i ∈ Finset.range D, χ (i : ZMod D) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hn]
    apply Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod D))
    · simp
    · intro i hi j hj hij
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val hij
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    · intros
      rfl
  unfold special
  rw [aux, hs, neg_zero, zpow_zero]

end OMA.Aux_mo_55856

open OMA.S_mo_55856 OMA.Aux_mo_55856 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55856.main) := by
  intro h
  let a : H1 17 2 := QuotientGroup.mk (liftCusp 17 3 1)
  have ha : psi a ≠ 1 := by
    intro he
    change phi (liftCusp 17 3 1) = 1 at he
    have e := imageLift 3 1 (by decide) (by decide)
    rw [he] at e
    exact (by decide : (↑(1 : (ZMod 17)ˣ) : ZMod 17) ≠ (↑(3 : ℕ) : ZMod 17)^8) e
  have empty (B : ℕ) : IsEmpty {x : family 17 B // special 17 2 x.val.1 x.val.2 = a} := by
    constructor
    rintro ⟨⟨⟨D,χ⟩,hD,_,hd,_,_,hn⟩,he⟩
    apply ha
    rw [← he]
    exact vanishes D χ hD hd hn
  have lim := h 17 2 (by decide) (by decide) a
  simp only [Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at lim
  have eq := tendsto_nhds_unique lim tendsto_const_nhds
  have : Finite (H1 17 2) := finiteH
  have hp : 0 < Nat.card (H1 17 2) := Nat.card_pos
  exact (ne_of_gt (by positivity : 0 < 1 / (Nat.card (H1 17 2) : ℝ))) eq
