import OMAStatements.S_mo_239974
import Mathlib
-- ID: mo-239974
-- UTC: 2026-12-26T18:52:46Z
-- SHA: c578c6645fdc8dc185b607370344e78aa9421956
-- Model: GPT-6
-- A common divisor of coatom indices isolates the top term.
-- The case of relatively prime coatom indices remains open here.
open OMA.S_mo_239974 Finset
universe u
variable {G : Type u} [Group G] {H : Subgroup G} {n : ℕ}
    (e : Set.Icc H ⊤ ≃o Finset (Fin n))

theorem OMA.partial_1 (q : ℕ) (hq : 1 < q)
    (hc : ∀ i : Fin n, q ∣ (e.symm (univ.erase i) : Subgroup G).index) :
    dualEulerTotient e ≠ 0 := by
  let _ : Fact (H ≤ ⊤) := ⟨le_top⟩
  let f := fun S : Finset (Fin n) => (-1 : ℤ) ^ S.card * ((e.symm S : Subgroup G).index : ℤ)
  have ht : (e.symm univ : Subgroup G) = ⊤ := by
    change (e.symm ⊤ : Subgroup G) = ⊤
    rw [e.symm.map_top]
    rfl
  have hd : (q : ℤ) ∣ ∑ S ∈ univ.erase (univ : Finset (Fin n)), f S := by
    apply Finset.dvd_sum
    intro S hS
    have hn := (mem_erase.mp hS).1
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := by
      by_contra! h
      exact hn (eq_univ_of_forall h)
    have hl : S ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
    have hd' := dvd_trans (hc i) (Subgroup.index_dvd_of_le
      (show (e.symm S : Subgroup G) ≤ (e.symm (univ.erase i) : Subgroup G) from
        e.symm.monotone hl))
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd') _
  intro hz
  change ∑ S, f S = 0 at hz
  rw [← sum_erase_add _ f (mem_univ (univ : Finset (Fin n)))] at hz
  have hdiv : (q : ℤ) ∣ f univ := by rw [eq_neg_of_add_eq_zero_right hz]; exact dvd_neg.mpr hd
  simp only [f, ht, Subgroup.index_top, Nat.cast_one, mul_one] at hdiv
  have hunit := isUnit_of_dvd_unit hdiv (isUnit_one.neg.pow (univ : Finset (Fin n)).card)
  have he : (q : ℤ) = 1 ∨ (q : ℤ) = -1 := Int.isUnit_iff.mp hunit
  omega

theorem OMA.partial_2 (p a : ℕ) (hp : p.Prime) (ha : H.index = p ^ a) :
    dualEulerTotient e ≠ 0 := by
  let _ : Fact (H ≤ ⊤) := ⟨le_top⟩
  apply OMA.partial_1 e p hp.one_lt
  intro i
  have hd := Subgroup.index_dvd_of_le (e.symm (univ.erase i)).property.1
  rw [ha] at hd
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [hb]
  apply dvd_pow_self
  intro h
  rw [h, pow_zero, Subgroup.index_eq_one] at hb
  have ht : e.symm (univ.erase i) = ⊤ := Subtype.ext hb
  rw [← e.symm.map_top, e.symm.injective.eq_iff] at ht
  have hi := notMem_erase i (univ : Finset (Fin n))
  rw [ht] at hi
  exact hi (mem_univ i)

