import OMAStatements.S_mo_237210
import Mathlib
-- ID: mo-237210
-- UTC: 2026-12-25T22:34:42Z
-- Source: 986f14e6731798e388d642ab97e0f966848cf444
-- Model: GPT-6
-- All bidegrees of total degree two on a real surface.
-- Other degrees and higher dimensions remain open in this argument.
open OMA.S_mo_237210

theorem OMA.partial_1 {M : Type} [TopologicalSpace M] (A : Atlas 1 M)
    (J K : OMA.S_mo_237210.Field 1 M) (hJ : ComplexStructure A J)
    (hK : ComplexStructure A K) (p q r : ℕ) (hp : p + q = 2) :
    HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r := by
  have vanish (L : OMA.S_mo_237210.Field 1 M) (hl : ComplexStructure A L)
      (a : M) (x : E 1) (hx : x ∈ (A a).target) (k : ℕ) (hk : k = 2)
      (w : E 1 [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → E 1) :
      ∑ i, w (Function.update v i (L a x (v i))) = 0 := by
    subst k
    obtain ⟨hs,ho,_⟩ := hl.2.2.1 a x hx
    have e := ho (v 0) (L a x (v 1))
    rw [hs] at e
    simp [standardForm, firstIndex, secondIndex] at e
    have aux (b : E 1 [⋀^Fin 2]→ₗ[ℝ] ℝ) :
        b (Function.update v 0 (L a x (v 0))) +
        b (Function.update v 1 (L a x (v 1))) = 0 := by
      rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 2)) b]
      simp only [AlternatingMap.smul_apply, smul_eq_mul, Pi.basisFun_det_apply,
        Matrix.det_fin_two, Matrix.of_apply, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [← mul_add]
      apply mul_eq_zero_of_right
      linarith! only [e]
    rw [Fin.sum_univ_two]
    apply Complex.ext
    · exact aux (Complex.reCLM.toLinearMap.compAlternatingMap w.toAlternatingMap)
    · exact aux (Complex.imCLM.toLinearMap.compAlternatingMap w.toAlternatingMap)
  have he (f : Form 1 (p+q) M) : PureClosed A J p q f ↔ PureClosed A K p q f := by
    unfold PureClosed
    refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun x =>
      forall_congr' fun hx => and_congr_right fun _ => forall_congr' fun v => ?_
    rw [vanish J hJ a x hx _ hp (f a x) v, vanish K hK a x hx _ hp (f a x) v]
  unfold HodgeAtLeast
  simp only [he]

