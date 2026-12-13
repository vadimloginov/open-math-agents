import OMAStatements.S_mo_285860
import Mathlib

-- Problem: mo-285860
-- Upstream: https://mathoverflow.net/questions/285860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_285860
namespace OMA.Aux_mo_285860

variable (n : ℕ) (k : Type) [Field k]

lemma glSwap : glSplitCasimir n k = swapOp2 n k := by
  funext T p
  simp [glSplitCasimir, tensorAct, matUnit, ite_and, ite_mul, mul_ite, swapOp2]

lemma quad (hn : (n : k) ≠ 0) (i j : Fin n) :
    slQuadCasimir n k i j = (((n : k) * (n : k) - 1) * (n : k)⁻¹) * matId n k i j := by
  by_cases h : i = j
  · subst j
    simp [slQuadCasimir, matMul, matUnit, matId, ite_and, mul_ite]
    field_simp
  · simp [slQuadCasimir, matMul, matUnit, matId, ite_and, mul_ite, h]

lemma diag (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X T p = (∑ a, X p.1 a * T (a, p.2)) + ∑ b, X p.2 b * T (p.1, b) := by
  simp [diagAct, op2Add, tensorAct, matId, mul_ite, ite_mul]

lemma rat (u : k) :
    yangR n k u = op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) := by
  funext T p
  simp [yangR, slSplitCasimir, glSwap, op2Add, op2Smul, op2Sub]

lemma poly (u : k) :
    yangRPoly n k u = op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k) := by
  funext T p
  simp only [yangRPoly, slSplitCasimir, glSwap, op2Add, op2Smul, op2Sub]
  ring

end OMA.Aux_mo_285860

open OMA.Aux_mo_285860

theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  constructor
  · intro n k inst
    refine ⟨glSwap n k, by rw [slSplitCasimir, glSwap], quad n k, ?_, ?_,
      fun u => ⟨rat n k u, poly n k u⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro X T p
      simp only [op2Comm, slSplitCasimir, glSwap, op2Sub, op2Smul, swapOp2, idOp2,
        diag, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ ((n : k)⁻¹), ← Finset.mul_sum]
      ring
    · intro u X T p
      simp only [op2Comm, rat, op2Add, op2Smul, swapOp2, idOp2,
        diag, mul_add, Finset.sum_add_distrib, mul_left_comm _ u⁻¹, ← Finset.mul_sum]
      ring
    · intro u v T p
      simp only [poly, embed12, embed13, embed23, op2Add, op2Smul, swapOp2, idOp2]
      ring
    · intro u v hu hv huv T p
      have hd := sub_ne_zero.mpr huv
      simp only [rat, embed12, embed13, embed23, op2Add, op2Smul, swapOp2, idOp2]
      field_simp
      ring
    · intro u T p
      simp only [rat, op2Add, op2Smul, swapOp2, idOp2, inv_neg]
      ring
    · intro T p
      constructor <;>
        simp only [op3Comm, op3Add, slSplitCasimir, glSwap, embed12, embed13, embed23,
          op2Sub, op2Smul, swapOp2, idOp2] <;> ring
    · intro u v hu hv huv T p
      have hd := sub_ne_zero.mpr huv
      simp only [op3Comm, classicalR, slSplitCasimir, glSwap, embed12, embed13, embed23,
        op2Sub, op2Smul, swapOp2, idOp2]
      ring_nf
      field_simp
      ring
  · intro k inst h
    constructor
    · funext T p
      obtain ⟨i,j⟩ := p
      fin_cases i <;> fin_cases j <;>
        norm_num [sl2ChevalleySplitCasimir, slSplitCasimir, glSwap, op2Add, op2Sub,
          op2Smul, tensorAct, sl2E, sl2F, sl2H, matUnit, Fin.sum_univ_two, swapOp2,
          idOp2] <;> field_simp <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [sl2ChevalleyQuadCasimir, matMul, sl2E, sl2F, sl2H, matUnit, matId,
          Fin.sum_univ_two] <;> field_simp <;> ring
