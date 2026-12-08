import OMAStatements.S_mo_355698
import Mathlib

-- Problem: mo-355698
-- Upstream: https://mathoverflow.net/questions/355698
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux355698

open Function

theorem mem_periodic_iff {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    i ∈ periodicPts f ↔ ∃ z, f^[n] z = i := by
  constructor
  · intro hi
    obtain ⟨p, hp, hpi⟩ := hi
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    refine ⟨f^[n * q] i, ?_⟩
    rw [← iterate_add_apply]
    have h2 : n + n * q = (q + 1) * n := by ring
    rw [h2]
    exact (hpi.mul_const n)
  · rintro ⟨z, rfl⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (n + 1) => f^[k.1] z) (by simp)
    have key : ∀ a b : ℕ, a < b → b ≤ n → f^[a] z = f^[b] z → f^[n] z ∈ periodicPts f := by
      intro a b hlt hbn he
      have hper : f^[a] z ∈ periodicPts f := by
        refine ⟨b - a, by omega, ?_⟩
        show f^[b - a] (f^[a] z) = f^[a] z
        rw [← iterate_add_apply, he]
        congr 2
        omega
      have : f^[n] z = f^[n - a] (f^[a] z) := by
        rw [← iterate_add_apply]
        congr 2
        omega
      rw [this]
      obtain ⟨p, hp, hpi⟩ := hper
      exact ⟨p, hp, hpi.apply_iterate _⟩
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a.1 b.1 h (by omega) he
    · exact key b.1 a.1 h (by omega) he.symm

theorem reach {n : ℕ} (f : Fin n → Fin n)
    (hc : ∀ x y : Fin n, Relation.EqvGen (fun a b => f a = b) x y) (x y : Fin n) :
    ∃ a b, f^[a] x = f^[b] y := by
  have h := hc x y
  induction h with
  | rel x y h => exact ⟨1, 0, by simpa using h⟩
  | refl x => exact ⟨0, 0, rfl⟩
  | symm x y _ ih =>
    obtain ⟨a, b, h⟩ := ih
    exact ⟨b, a, h.symm⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨a, b, h1⟩ := ih1
    obtain ⟨c, d, h2⟩ := ih2
    refine ⟨c + a, b + d, ?_⟩
    rw [iterate_add_apply, h1, ← iterate_add_apply, Nat.add_comm c b, iterate_add_apply, h2,
      ← iterate_add_apply]

theorem card_eq {n : ℕ} (f : Fin n → Fin n)
    (hc : ∀ x y : Fin n, Relation.EqvGen (fun a b => f a = b) x y) (x : Fin n)
    (hx : x ∈ periodicPts f) :
    (Finset.univ.filter (fun i : Fin n => ∃ z, f^[n] z = i)).card = minimalPeriod f x := by
  have hS : Finset.univ.filter (fun i : Fin n => ∃ z, f^[n] z = i)
      = (Finset.range (minimalPeriod f x)).image (fun k => f^[k] x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← mem_periodic_iff]
    constructor
    · intro hi
      obtain ⟨a, b, h⟩ := reach f hc x i
      obtain ⟨p, hp, hpi⟩ := hi
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have h3 : f^[b * q + a] x = i := by
        rw [iterate_add_apply, h, ← iterate_add_apply]
        have h2 : b * q + b = (q + 1) * b := by ring
        rw [h2]
        exact hpi.mul_const b
      refine ⟨(b * q + a) % minimalPeriod f x, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx), ?_⟩
      rw [iterate_mod_minimalPeriod_eq, h3]
    · rintro ⟨k, _, rfl⟩
      obtain ⟨p, hp, hpi⟩ := hx
      exact ⟨p, hp, hpi.apply_iterate _⟩
  rw [hS, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact iterate_injOn_Iio_minimalPeriod ha hb hab

end OMA.Aux355698

theorem OMA.solution : type_of% @OMA.S_mo_355698.main := by
  intro n f g hf hg h x y hx hy
  rw [← OMA.Aux355698.card_eq f hf x hx, ← OMA.Aux355698.card_eq g hg y hy]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact x.elim0)
  have hh := h i n hn le_rfl
  constructor
  · rintro ⟨z, hz⟩
    have : 0 < (Finset.univ.filter (fun x : Fin n => g^[n] x = i)).card := by
      rw [← hh]; exact Finset.card_pos.mpr ⟨z, by simpa using hz⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp this
    exact ⟨w, by simpa using hw⟩
  · rintro ⟨z, hz⟩
    have : 0 < (Finset.univ.filter (fun x : Fin n => f^[n] x = i)).card := by
      rw [hh]; exact Finset.card_pos.mpr ⟨z, by simpa using hz⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp this
    exact ⟨w, by simpa using hw⟩
