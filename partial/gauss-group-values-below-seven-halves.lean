import OMAStatements.S_gauss_group_values_below_seven_halves
import Mathlib
-- ID: gauss-group-values-below-seven-halves
-- UTC: 2026-12-23T22:41:14Z
-- SHA: 68335d2b4380238ed7df2eb4fadda6e90546cb4f
-- Model: GPT-6

open OMA.S_gauss_group_values_below_seven_halves
-- The cyclic contribution is exactly |G|. Grouping the other terms by
-- conjugacy gives a denominator bound and proves the exclusion in partial_8.
-- The other finite groups and realization of the full proposed list remain open here.
-- partial_3 derives the accumulation statement from the image equality.
open Subgroup Finset Filter Topology
open scoped Classical

theorem OMA.partial_1 (G : Type) [Group G] [Fintype G] :
    S G = Nat.card G + ∑ H ∈ (univ : Finset (Subgroup G)) with ¬ IsCyclic (↥(H : Subgroup G)), Nat.card (MulAut H) := by
  have hc : (∑ H ∈ (univ : Finset (Subgroup G)) with IsCyclic (↥(H : Subgroup G)), Nat.card (MulAut H)) = Nat.card G := by
    have hm : ∀ a ∈ (univ : Finset G), zpowers a ∈
        (univ : Finset (Subgroup G)).filter (fun (H : Subgroup G) => IsCyclic (↥(H : Subgroup G))) :=
      fun a _ => mem_filter.mpr ⟨mem_univ _, inferInstance⟩
    have h1 : Nat.card G = ∑ _ : G, (1 : ℕ) := by simp [Nat.card_eq_fintype_card]
    rw [h1, ← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))]
    apply sum_congr rfl
    intro H hH
    have : IsCyclic (↥(H : Subgroup G)) := (mem_filter.mp hH).2
    rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card,
      ← IsCyclic.card_orderOf_eq_totient (α := H) dvd_rfl, sum_const, smul_eq_mul, mul_one]
    refine card_bij (fun a _ => (a : G)) ?_ ?_ ?_
    · intro a ha
      refine mem_filter.mpr ⟨mem_univ _, eq_of_le_of_card_ge (zpowers_le.mpr a.property) ?_⟩
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, Nat.card_eq_fintype_card, (mem_filter.mp ha).2]
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro a ha
      have e := (mem_filter.mp ha).2
      let x : H := ⟨a, zpowers_le.mp e.le⟩
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [← Subgroup.orderOf_coe, ← Nat.card_zpowers, ← Nat.card_eq_fintype_card]
      exact congrArg (fun K : Subgroup G => Nat.card K) e
  rw [← hc, sum_filter_add_sum_filter_not]
  rfl

theorem OMA.partial_2 (G : Type) [Group G] [Fintype G] : 1 ≤ f G := by
  unfold f
  rw [OMA.partial_1, le_div_iff₀ (by exact_mod_cast Nat.card_pos (α := G)), one_mul]
  exact_mod_cast Nat.le_add_right _ _


theorem OMA.partial_3
    (h : I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k}) :
    IsLeast (derivedSet I) 3 := by
  let u := fun k : ℕ => (3 : ℝ) - 1 / 2 ^ k
  have ht : Tendsto u atTop (𝓝 3) := by
    have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simpa [u, div_pow] using (tendsto_const_nhds (x := (3 : ℝ))).sub hl
  constructor
  · rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    obtain ⟨k, hk, hk'⟩ := ((ht.eventually hU).and (eventually_ge_atTop 1)).exists
    have hm : u k ∈ I ∩ Set.Ico 1 (7 / 2) := by
      rw [h]
      exact Or.inr ⟨k, hk', rfl⟩
    exact ⟨u k, ⟨hk, hm.1⟩, (sub_lt_self _ (by positivity : 0 < (1 : ℝ) / 2 ^ k)).ne⟩
  · intro x hx
    by_contra! hlt
    obtain ⟨b, hb, hb'⟩ := exists_between hlt
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hb'))
    let D : Set ℝ := {1, 2, 3} ∪ u '' (Set.Iio N)
    have hD : D.Finite := (by simp : Set.Finite ({1, 2, 3} : Set ℝ)).union
      ((Set.finite_Iio N).image u)
    have ho : (D \ {x})ᶜ ∈ 𝓝 x :=
      (hD.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨y, ⟨⟨hy, hy'⟩, hyI⟩, hne⟩ :=
      accPt_iff_nhds.mp (mem_derivedSet.mp hx) _ (inter_mem (gt_mem_nhds hb) ho)
    have hy1 : 1 ≤ y := by
      obtain ⟨G, g, ft, rfl⟩ := hyI
      exact OMA.partial_2 G
    have hm : y ∈ I ∩ Set.Ico 1 (7 / 2) :=
      ⟨hyI, hy1, (show y < b from hy).trans (by linarith)⟩
    rw [h] at hm
    apply hy'
    refine ⟨?_, hne⟩
    rcases hm with he | ⟨k, _, rfl⟩
    · exact Or.inl he
    · exact Or.inr ⟨k, lt_of_not_ge (fun hk => (not_lt_of_ge (hN k hk).le) hy), rfl⟩

open scoped Pointwise
open MulAction

set_option maxHeartbeats 800000 in
theorem OMA.partial_4 (G : Type) [Group G] [Fintype G]
    (d : ℕ) (hd : ∀ H : Subgroup G, ¬ IsCyclic H →
      Nat.card (normalizer (H : Set G)) ∣ d * Nat.card (MulAut H)) :
    Nat.card G ∣ d * S G := by
  rw [OMA.partial_1, mul_add]
  apply dvd_add (dvd_mul_left _ _)
  let A := (univ : Finset (Subgroup G)).filter (fun (H : Subgroup G) => ¬ IsCyclic H)
  let o := fun H : Subgroup G => orbit (ConjAct G) H
  have hm : ∀ H ∈ A, o H ∈ A.image o := fun H h => mem_image_of_mem o h
  rw [← sum_fiberwise_of_maps_to hm (fun H => Nat.card (MulAut H)), Finset.mul_sum]
  apply dvd_sum
  intro O hO
  obtain ⟨H, hH, rfl⟩ := mem_image.mp hO
  have hn : ¬ IsCyclic H := (mem_filter.mp hH).2
  have he (K : Subgroup G) (hk : o K = o H) : Nonempty (H ≃* K) := by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbit_eq_iff.mp hk)
    rw [pointwise_smul_def]
    exact ⟨H.equivMapOfInjective _ (MulAction.injective g)⟩
  let B := A.filter fun K => o K = o H
  have hb (K : Subgroup G) : K ∈ B ↔ K ∈ orbit (ConjAct G) H := by
    rw [← orbit_eq_iff]
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    refine mem_filter.mpr ⟨mem_univ _, fun hcy => hn ?_⟩
    obtain ⟨e⟩ := he K h
    exact isCyclic_of_surjective e.symm e.symm.surjective
  have hsum : (∑ K ∈ B, Nat.card (MulAut K)) = B.card * Nat.card (MulAut H) := by
    apply sum_const_nat
    intro K hK
    obtain ⟨e⟩ := he K (mem_filter.mp hK).2
    exact Nat.card_congr (MulAut.congr e).symm.toEquiv
  rw [hsum, mul_left_comm d]
  have hs : Nat.card (normalizer (H : Set G)) = Nat.card (stabilizer (ConjAct G) H) :=
    Nat.card_congr (Equiv.subtypeEquiv ConjAct.toConjAct.toEquiv
      (fun a => conjAct_pointwise_smul_iff.symm))
  have hc : B.card * Nat.card (normalizer (H : Set G)) = Nat.card G := by
    rw [hs, ← Fintype.card_ofFinset B hb, Nat.card_eq_fintype_card,
      card_orbit_mul_card_stabilizer_eq_card_group]
    exact (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr ConjAct.toConjAct.symm.toEquiv))
  exact hc ▸ (Nat.mul_dvd_mul_left B.card (hd H hn))

theorem OMA.partial_5 (G : Type) [Group G] [Fintype G] (d : ℕ)
    (hd : ∀ H : Subgroup G, ¬ IsCyclic H → Nat.card (centralizer (H : Set G)) ∣ d) :
    Nat.card G ∣ d * S G := by
  apply OMA.partial_4
  intro H hH
  have hk := card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [← Subgroup.index] at hk
  have he : Nat.card H.normalizerMonoidHom.ker = Nat.card (centralizer (H : Set G)) := by
    rw [normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer _)).toEquiv
  have hh := Nat.mul_dvd_mul (he.symm ▸ hd H hH : Nat.card H.normalizerMonoidHom.ker ∣ d) hk
  rw [card_mul_index] at hh
  exact hh

theorem OMA.partial_6 (G : Type) [Group G] [Fintype G] (hn : ¬ IsCyclic G)
    (hz : centralizer ((⊤ : Subgroup G) : Set G) = ⊥) : 2 ≤ f G := by
  have ht : ¬ IsCyclic (↥(⊤ : Subgroup G)) := fun h =>
    hn (isCyclic_of_surjective topEquiv topEquiv.surjective)
  have hi : Function.Injective (⊤ : Subgroup G).normalizerMonoidHom := by
    rw [← MonoidHom.ker_eq_bot_iff, normalizerMonoidHom_ker, hz, bot_subgroupOf]
  have hc := Nat.card_le_card_of_injective _ hi
  rw [normalizer_eq_top, Subgroup.card_top] at hc
  have hm := Finset.single_le_sum (f := fun H : Subgroup G => Nat.card (MulAut H))
    (s := univ.filter (fun H : Subgroup G => ¬ IsCyclic H)) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨mem_univ ⊤, ht⟩)
  unfold f
  apply (le_div_iff₀ (by exact_mod_cast Nat.card_pos (α := G) : 0 < (Nat.card G : ℝ))).mpr
  exact_mod_cast (show 2 * Nat.card G ≤ S G by rw [OMA.partial_1]; omega)

theorem OMA.partial_7 (G : Type) [Group G] [Fintype G] (hc : IsCyclic G) : f G = 1 := by
  have he : univ.filter (fun H : Subgroup G => ¬ IsCyclic H) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro H _ hn
    exact hn inferInstance
  unfold f
  rw [OMA.partial_1, he, sum_empty, add_zero, div_self]
  exact_mod_cast (Nat.card_pos (α := G)).ne'

theorem OMA.partial_8 (G : Type) [Group G] [Fintype G]
    (hz : centralizer ((⊤ : Subgroup G) : Set G) = ⊥)
    (hd : ∀ H : Subgroup G, ¬ IsCyclic H → Nat.card (centralizer (H : Set G)) ∣ 2)
    (hlt : f G < 7 / 2) :
    f G ∈ ({1, 2, 3} : Set ℝ) ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} := by
  by_cases hc : IsCyclic G
  · rw [OMA.partial_7 G hc]
    simp
  have hl := OMA.partial_6 G hc hz
  obtain ⟨k, hk⟩ := OMA.partial_5 G 2 hd
  have he : 2 * f G = k := by
    unfold f
    rw [← mul_div_assoc, div_eq_iff (by exact_mod_cast (Nat.card_pos (α := G)).ne')]
    exact_mod_cast hk.trans (mul_comm _ _)
  have hlo : 4 ≤ k := by exact_mod_cast (show (4 : ℝ) ≤ k by linarith)
  have hup : k ≤ 6 := by
    have : k < 7 := by exact_mod_cast (show (k : ℝ) < 7 by linarith)
    omega
  interval_cases k
  · left
    exact Or.inr (Or.inl (by push_cast at he; linarith))
  · right
    exact ⟨1, le_rfl, by norm_num at he ⊢; linarith⟩
  · left
    exact Or.inr (Or.inr (show f G = 3 by push_cast at he; linarith))
