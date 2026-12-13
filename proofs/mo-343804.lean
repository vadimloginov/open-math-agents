import OMAStatements.S_mo_343804
import Mathlib

-- Problem: mo-343804
-- Upstream: https://mathoverflow.net/questions/343804
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_343804
namespace OMA.Aux_mo_343804
variable {R : Type} [CommRing R] {n : ℕ}
lemma mb (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    matB1 (matB2 U) = 0 := by
  funext a d
  simp only [matB1, matB2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.zero_apply]
  rw [Finset.sum_comm (f := fun i j => U a j j i i d),
      Finset.sum_comm (f := fun i j => U j i i d a j),
      Finset.sum_comm (f := fun i j => U j d a i i j)]
  abel
lemma mt (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    matTr1 (matB2 U) = matTr2 U := by
  simp only [matTr1, matB2, matTr2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e (a : Fin n) : (∑ i, ∑ j, U a j j i i a) = ∑ i, ∑ j, U a i i j j a :=
    Finset.sum_comm
  simp only [e, sub_self, zero_add]
  simp_rw [Finset.sum_comm (f := fun i j => U j i i _ _ j)]
  rw [Finset.sum_comm]
  simp only [e]
lemma mi (hn : 1 ≤ n) (r : R) :
    matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r := by
  simp [matTr0, matTr1, matIota0, matIota1, ite_and]
lemma mh (hn : 1 ≤ n) (A : Fin n → Fin n → R) :
    matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A) := by
  funext a d
  by_cases ha : a = (⟨0, hn⟩ : Fin n) <;> by_cases hd : d = (⟨0, hn⟩ : Fin n) <;>
    simp [matB1, matH0, matIota0, matTr0, Finset.sum_sub_distrib, ha, hd]
lemma mh' (hn : 1 ≤ n) (T : Fin n → Fin n → Fin n → Fin n → R) :
    matB2 (matH1 hn T) + matH0 hn (matB1 T) = T := by
  funext a d e f
  by_cases h : d = (⟨0, hn⟩ : Fin n) ∧ e = ⟨0, hn⟩ <;>
    simp [matB2, matH1, matH0, matB1, Finset.sum_sub_distrib, Finset.sum_add_distrib, h]
variable {K : Type} [Field K]
lemma env00 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 0 0 = T 0 0 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env01 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 0 1 = T 0 1 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env02 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 0 2 = T 0 2 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env03 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 0 3 = T 0 3 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env10 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 1 0 = T 1 0 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env11 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 1 1 = T 1 1 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env12 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 1 2 = T 1 2 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env13 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 1 3 = T 1 3 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env20 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 2 0 = T 2 0 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env21 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 2 1 = T 2 1 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env22 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 2 2 = T 2 2 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env23 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 2 3 = T 2 3 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env30 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 3 0 = T 3 0 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env31 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 3 1 = T 3 1 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env32 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 3 2 = T 3 2 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma env33 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) 3 3 = T 3 3 := by
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv00 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 0 0 = T 0 0 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv01 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 0 1 = T 0 1 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv02 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 0 2 = T 0 2 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv03 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 0 3 = T 0 3 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv10 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 1 0 = T 1 0 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv11 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 1 1 = T 1 1 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv12 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 1 2 = T 1 2 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv13 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 1 3 = T 1 3 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv20 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 2 0 = T 2 0 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv21 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 2 1 = T 2 1 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv22 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 2 2 = T 2 2 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv23 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 2 3 = T 2 3 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv30 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 3 0 = T 3 0 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv31 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 3 1 = T 3 1 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv32 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 3 2 = T 3 2 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma inv33 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) 3 3 = T 3 3 := by
  simp [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma bound0 (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) 0 = 0 := by
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
lemma bound1 (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) 1 = 0 := by
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  ring
lemma bound2 (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) 2 = 0 := by
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  ring
lemma bound3 (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) 3 = 0 := by
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  ring
lemma hom00 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 0 0 + quatS0 (quatB1 T) 0 0 = T 0 0 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom01 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 0 1 + quatS0 (quatB1 T) 0 1 = T 0 1 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom02 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 0 2 + quatS0 (quatB1 T) 0 2 = T 0 2 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom03 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 0 3 + quatS0 (quatB1 T) 0 3 = T 0 3 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom10 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 1 0 + quatS0 (quatB1 T) 1 0 = T 1 0 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom11 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 1 1 + quatS0 (quatB1 T) 1 1 = T 1 1 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom12 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 1 2 + quatS0 (quatB1 T) 1 2 = T 1 2 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom13 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 1 3 + quatS0 (quatB1 T) 1 3 = T 1 3 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom20 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 2 0 + quatS0 (quatB1 T) 2 0 = T 2 0 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom21 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 2 1 + quatS0 (quatB1 T) 2 1 = T 2 1 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom22 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 2 2 + quatS0 (quatB1 T) 2 2 = T 2 2 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom23 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 2 3 + quatS0 (quatB1 T) 2 3 = T 2 3 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom30 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 3 0 + quatS0 (quatB1 T) 3 0 = T 3 0 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom31 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 3 1 + quatS0 (quatB1 T) 3 1 = T 3 1 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom32 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 3 2 + quatS0 (quatB1 T) 3 2 = T 3 2 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma hom33 (h : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) 3 3 + quatS0 (quatB1 T) 3 3 = T 3 3 := by
  simp [quatB2, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS1, quatS0, quatSepIdem, quatMul, quatBasis]
  simp [quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  field_simp
  ring
lemma proj0 (_h : (4 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) 0 = (x - x 0 • (quatOne (K := K))) 0 := by
  simp [quatB1, quatOne, Fin.sum_univ_four, quatMul, quatBasis]
lemma proj1 (h : (4 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) 1 = (x - x 0 • (quatOne (K := K))) 1 := by
  simp [quatB1, quatOne, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS0, quatSepIdem, quatMul, quatBasis]
  field_simp
  ring
lemma proj2 (h : (4 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) 2 = (x - x 0 • (quatOne (K := K))) 2 := by
  simp [quatB1, quatOne, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS0, quatSepIdem, quatMul, quatBasis]
  field_simp
  ring
lemma proj3 (h : (4 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) 3 = (x - x 0 • (quatOne (K := K))) 3 := by
  simp [quatB1, quatOne, Fin.sum_univ_four, quatMul, quatBasis]
  simp [quatS0, quatSepIdem, quatMul, quatBasis]
  field_simp
  ring
lemma mult000 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 0 0 0 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 0 0 0 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult001 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 0 0 1 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 0 0 1 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult010 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 0 1 0 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 0 1 0 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult011 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 0 1 1 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 0 1 1 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult100 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 1 0 0 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 1 0 0 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult101 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 1 0 1 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 1 0 1 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult110 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 1 1 0 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 1 1 0 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma mult111 (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) 1 1 1 = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) 1 1 1 := by
  simp [quatCplxToMat2, cplxMul, quatCplxMul, cplxMatMul]
  ring
lemma left00 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 0 0 = x 0 0 := by
  simp [quatCplxToMat2, mat2ToQuatCplx]
  field_simp
  ring
lemma left01 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 0 1 = x 0 1 := by
  simp [quatCplxToMat2, mat2ToQuatCplx]
  field_simp
  ring
lemma left10 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 1 0 = x 1 0 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma left11 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 1 1 = x 1 1 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma left20 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 2 0 = x 2 0 := by
  simp [quatCplxToMat2, mat2ToQuatCplx]
  field_simp
  ring
lemma left21 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 2 1 = x 2 1 := by
  simp [quatCplxToMat2, mat2ToQuatCplx]
  field_simp
  ring
lemma left30 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 3 0 = x 3 0 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma left31 (h : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) 3 1 = x 3 1 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right000 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 0 0 0 = x 0 0 0 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right001 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 0 0 1 = x 0 0 1 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right010 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 0 1 0 = x 0 1 0 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right011 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 0 1 1 = x 0 1 1 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right100 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 1 0 0 = x 1 0 0 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right101 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 1 0 1 = x 1 0 1 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right110 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 1 1 0 = x 1 1 0 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma right111 (h : (2 : K) ≠ 0) (x : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx x) 1 1 1 = x 1 1 1 := by
  simp [quatCplxToMat2, cplxMul, mat2ToQuatCplx]
  field_simp
  ring
lemma assocQ (x y z : Fin 4 → K) : quatMul (quatMul x y) z = quatMul x (quatMul y z) := by
  funext i
  fin_cases i <;> simp [quatMul] <;> ring
lemma unitQ (x : Fin 4 → K) : quatMul quatOne x = x ∧ quatMul x quatOne = x := by
  constructor <;> funext i <;> fin_cases i <;> simp [quatMul, quatOne]
lemma central (h : (2 : K) ≠ 0) (x : Fin 4 → K) :
    (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro g
    have a := congrFun (g (quatBasis 2)) 3
    have b := congrFun (g (quatBasis 3)) 1
    have c := congrFun (g (quatBasis 1)) 2
    simp [quatMul, quatBasis] at a b c
    refine ⟨(mul_eq_zero.mp (show 2 * x 1 = 0 from ?_)).resolve_left h,
      (mul_eq_zero.mp (show 2 * x 2 = 0 from ?_)).resolve_left h,
      (mul_eq_zero.mp (show 2 * x 3 = 0 from ?_)).resolve_left h⟩
    · linear_combination a
    · linear_combination b
    · linear_combination c
  · rintro ⟨a,b,c⟩ y
    funext i
    fin_cases i <;> simp [quatMul,a,b,c,mul_comm]
lemma sep (h : (4 : K) ≠ 0) :
    (fun r => ∑ a : Fin 4, ∑ b : Fin 4,
      quatSepIdem (K := K) a b * quatMul (quatBasis a) (quatBasis b) r) = quatOne := by
  funext r
  fin_cases r <;> simp [Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis, quatOne]
  field_simp
  ring
lemma sepComm (x : Fin 4 → K) (p q : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p) =
    (∑ a : Fin 4, ∑ b : Fin 4,
      quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q) := by
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis, mul_comm]

end OMA.Aux_mo_343804
open OMA.Aux_mo_343804

theorem OMA.solution : type_of% @OMA.S_mo_343804.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by ring]
      exact mul_ne_zero h h
    refine ⟨assocQ, unitQ, central h, ?_, sep h4, sepComm, ?_, ?_, ?_, ?_⟩
    · intro T
      constructor
      · funext i j
        fin_cases i <;> fin_cases j
        · exact env00 h4 T
        · exact env01 h4 T
        · exact env02 h4 T
        · exact env03 h4 T
        · exact env10 h4 T
        · exact env11 h4 T
        · exact env12 h4 T
        · exact env13 h4 T
        · exact env20 h4 T
        · exact env21 h4 T
        · exact env22 h4 T
        · exact env23 h4 T
        · exact env30 h4 T
        · exact env31 h4 T
        · exact env32 h4 T
        · exact env33 h4 T
      · funext i j
        fin_cases i <;> fin_cases j
        · exact inv00 h4 T
        · exact inv01 h4 T
        · exact inv02 h4 T
        · exact inv03 h4 T
        · exact inv10 h4 T
        · exact inv11 h4 T
        · exact inv12 h4 T
        · exact inv13 h4 T
        · exact inv20 h4 T
        · exact inv21 h4 T
        · exact inv22 h4 T
        · exact inv23 h4 T
        · exact inv30 h4 T
        · exact inv31 h4 T
        · exact inv32 h4 T
        · exact inv33 h4 T
    · intro U
      funext i
      fin_cases i
      · exact bound0 U
      · exact bound1 U
      · exact bound2 U
      · exact bound3 U
    · intro T
      simp [quatTrd, quatB1, Fin.sum_univ_four, quatMul, quatBasis]
    · intro x
      funext i
      fin_cases i
      · exact proj0 h4 x
      · exact proj1 h4 x
      · exact proj2 h4 x
      · exact proj3 h4 x
    · intro T
      funext i j
      fin_cases i <;> fin_cases j
      · exact hom00 h4 T
      · exact hom01 h4 T
      · exact hom02 h4 T
      · exact hom03 h4 T
      · exact hom10 h4 T
      · exact hom11 h4 T
      · exact hom12 h4 T
      · exact hom13 h4 T
      · exact hom20 h4 T
      · exact hom21 h4 T
      · exact hom22 h4 T
      · exact hom23 h4 T
      · exact hom30 h4 T
      · exact hom31 h4 T
      · exact hom32 h4 T
      · exact hom33 h4 T
  · intro K _ h
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact mult000 x y
      · exact mult001 x y
      · exact mult010 x y
      · exact mult011 x y
      · exact mult100 x y
      · exact mult101 x y
      · exact mult110 x y
      · exact mult111 x y
    · intro x
      funext i j
      fin_cases i <;> fin_cases j
      · exact left00 h x
      · exact left01 h x
      · exact left10 h x
      · exact left11 h x
      · exact left20 h x
      · exact left21 h x
      · exact left30 h x
      · exact left31 h x
    · intro x
      funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact right000 h x
      · exact right001 h x
      · exact right010 h x
      · exact right011 h x
      · exact right100 h x
      · exact right101 h x
      · exact right110 h x
      · exact right111 h x
  · intro R _ n hn
    refine ⟨mb, ?_, mt, mi hn, mh hn, mh' hn⟩
    intro T
    simp only [matTr0, matB1, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
