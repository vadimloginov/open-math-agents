import OMAStatements.S_mo_288070
import Mathlib

-- Problem: mo-288070
-- Upstream: https://mathoverflow.net/questions/288070
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open LaurentPolynomial OMA.S_mo_288070

namespace OMA.Aux_mo_288070

lemma constCoeff (a : ℂ) (n : ℤ) (h : n ≠ 0) : (C a).coeff n = 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) a).coeff n = 0
  exact Finsupp.single_eq_of_ne h

lemma unique (x : ℤ × ℤ) (hx : IsIndecomposableEff x) (hn : interF2 x x < 0) :
    x = (0, 1) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨⟨ha,hb⟩,_,hd⟩ := hx
  simp only [interF2] at hn
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hp : 0 < b := by
    by_contra! h
    obtain rfl : b = 0 := by omega
    simp at hn
  have H := hd (0,1) (a,b-1) (by simp [IsEff]) (by simp [IsEff, ha]; omega) (by simp)
  simp at H
  exact Prod.ext H.1 (by simp; omega)

end OMA.Aux_mo_288070

open OMA.Aux_mo_288070

theorem OMA.solution : type_of% @OMA.S_mo_288070.main := by
  refine ⟨?_, unique, ?_, ?_⟩
  · intro t ht
    refine ⟨!![C 1, 0; T 1, C (-t)], !![T (-1), C t; C 1, 0], ?_, ?_,
      ⟨-t, neg_ne_zero.mpr ht, by simp⟩, ⟨-t, neg_ne_zero.mpr ht, by simp⟩, ?_⟩
    · intro i j n hn
      fin_cases i <;> fin_cases j <;> simp [hn.ne, show (1 : ℤ) ≠ n by omega]
      simpa using constCoeff 1 n hn.ne
    · intro i j n hn
      fin_cases i <;> fin_cases j <;> simp [hn.ne', show (-1 : ℤ) ≠ n by omega]
      simpa using constCoeff 1 n hn.ne'
    · apply Matrix.ext; intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · change C (1 : ℂ) * T (-1) + 0 * 0 = T (-1)
        simp
      · change C (1 : ℂ) * C t + 0 * T 1 = C t
        simp
      · change T 1 * T (-1) + C (-t) * 0 = C 1
        rw [← T_add]; simp
      · change T 1 * C t + C (-t) * T 1 = 0
        rw [map_neg]; ring
  · intro φ hi he
    apply unique
    · refine ⟨(he _).mpr (by simp [IsEff]), ?_, ?_⟩
      · exact fun h => (by decide : ((0,1) : ℤ × ℤ) ≠ 0) (φ.injective (h.trans φ.map_zero.symm))
      · intro y z hy hz h
        obtain ⟨u,rfl⟩ := φ.surjective y
        obtain ⟨v,rfl⟩ := φ.surjective z
        have huv : (0,1) = u + v := φ.injective (by rw [map_add]; exact h)
        replace hy := (he u).mp hy
        replace hz := (he v).mp hz
        have H : u = 0 ∨ v = 0 := by
          simp [IsEff, Prod.ext_iff] at hy hz huv ⊢
          omega
        rcases H with rfl | rfl
        · exact Or.inl φ.map_zero
        · exact Or.inr φ.map_zero
    · rw [hi]
      decide
  · intro x hx
    exact add_nonneg (mul_nonneg hx.1 hx.2) (mul_nonneg hx.2 hx.1)
