import OMAStatements.S_mo_211159
import Mathlib

-- Problem: mo-211159
-- Upstream: https://mathoverflow.net/questions/211159
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_211159
open Finset

lemma two_mul_le {G : Type*} [Group G] [Fintype G] (H K : Subgroup G) (hle : H ≤ K)
    (hne : H ≠ K) : 2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hle
  have hlt : ¬ Nat.card K ≤ Nat.card H := fun h => hne (Subgroup.eq_of_le_of_card_ge hle h)
  have hpos : 0 < Nat.card H := Nat.card_pos
  rcases c with _ | _ | c
  · simp at hc; omega
  · simp at hc; omega
  · rw [hc]; nlinarith

lemma card_cent {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    (univ.filter fun y : G => x * y = y * x).card =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun y => by
    simp [Subgroup.mem_centralizer_iff]))

end OMA.Aux_mo_211159

theorem OMA.solution : type_of% @OMA.S_mo_211159.main := by
  intro G _ _ _ ⟨a, b, hab⟩
  classical
  set n := Fintype.card G with hn
  have hnG : Nat.card G = n := Nat.card_eq_fintype_card
  set Z := Subgroup.center G
  -- 4 |Z| ≤ n
  have hZ : 4 * Nat.card Z ≤ n := by
    have h1 : 2 * Nat.card Z ≤ Nat.card (Subgroup.centralizer ({a} : Set G)) := by
      apply OMA.Aux_mo_211159.two_mul_le _ _ (Subgroup.center_le_centralizer _)
      intro h
      have : a ∈ Subgroup.centralizer ({a} : Set G) := by
        simp [Subgroup.mem_centralizer_iff]
      rw [← h, Subgroup.mem_center_iff] at this
      exact hab (this b).symm
    have h2 : 2 * Nat.card (Subgroup.centralizer ({a} : Set G)) ≤ Nat.card (⊤ : Subgroup G) := by
      apply OMA.Aux_mo_211159.two_mul_le _ _ le_top
      intro h
      have : b ∈ Subgroup.centralizer ({a} : Set G) := by rw [h]; trivial
      rw [Subgroup.mem_centralizer_iff] at this
      exact hab (this a rfl)
    rw [Subgroup.card_top, hnG] at h2
    omega
  have hcount : (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card =
      ∑ x : G, (Finset.univ.filter fun y : G => x * y = y * x).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]
  rw [hcount, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Z)]
  have hS1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Z),
      (Finset.univ.filter fun y : G => x * y = y * x).card =
      (Finset.univ.filter (fun x => x ∈ Z)).card * n := by
    rw [Finset.sum_const_nat]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Subgroup.mem_center_iff] at hx
    rw [Finset.filter_true_of_mem (fun y _ => (hx y).symm)]
    rfl
  have hS2 : 2 * ∑ x ∈ Finset.univ.filter (fun x => x ∉ Z),
      (Finset.univ.filter fun y : G => x * y = y * x).card ≤
      (Finset.univ.filter (fun x => x ∉ Z)).card * n := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [OMA.Aux_mo_211159.card_cent, one_mul]
    have := OMA.Aux_mo_211159.two_mul_le (Subgroup.centralizer ({x} : Set G)) ⊤ le_top
      (by
        intro h
        apply hx
        rw [Subgroup.mem_center_iff]
        intro y
        have : y ∈ Subgroup.centralizer ({x} : Set G) := by rw [h]; trivial
        rw [Subgroup.mem_centralizer_iff] at this
        exact (this x rfl).symm)
    rwa [Subgroup.card_top, hnG] at this
  have hZc : (Finset.univ.filter (fun x => x ∈ Z)).card = Nat.card Z := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun y => by simp))
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G => x ∈ Z)
  rw [Finset.card_univ, ← hn, hZc] at hsum
  rw [hS1, hZc]
  rw [hZc] at hS1
  set w := (Finset.univ.filter (fun x => x ∉ Z)).card
  nlinarith
