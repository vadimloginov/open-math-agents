import OMAStatements.S_mo_131272
import Mathlib

-- Problem: mo-131272
-- Upstream: https://mathoverflow.net/questions/131272
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_131272

namespace OMA.Aux_mo_131272

variable {K : Type} [CommRing K]

lemma assoc (A B C : Fin 2 → Fin 2 → K) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  unfold mat2Mul
  ring

lemma oneMul (A : Fin 2 → Fin 2 → K) : mat2Mul mat2One A = A := by
  funext i j
  fin_cases i <;> simp [mat2Mul, mat2One, mat2]

lemma diagComm (A : Fin 4 → Fin 4 → K) (d : Fin 4 → K) :
    commutes4 A (diag4 d) ↔ ∀ i j, A i j * d j = d i * A i j := by
  unfold commutes4
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [funext_iff]
  apply forall_congr'
  intro j
  fin_cases i <;> fin_cases j <;> simp [mat4Mul, diag4]

end OMA.Aux_mo_131272

open OMA.Aux_mo_131272

theorem OMA.solution : type_of% @OMA.S_mo_131272.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g h w v
    refine ⟨rfl, rfl, rfl, fun hw hv => ⟨?_, hw⟩⟩
    funext i
    exact congrArg (fun z => w (f z)) (congrFun hv (g (v i))).symm
  · intro K inst _ _ d hn
    constructor
    · intro a b c e
      constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, ellipticTorusElem, ellipticS, mat2] <;> ring
    intro g v hg hv ht
    let A := mat2Mul (mat2Mul g (ellipticS d)) v
    have hs : mat2Mul (ellipticS d) (ellipticS d) = fun i j => d * mat2One i j := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mat2Mul, ellipticS, mat2One, mat2]
    have h : mat2Mul A A = fun i j => d * mat2One i j := by
      unfold A
      rw [assoc, ← assoc v, ← assoc v, hv, oneMul, ← assoc, assoc g, hs]
      conv_rhs => rw [← hg]
      funext i j
      simp [mat2Mul, mat2One, mat2]
      ring
    apply hn (A 0 0)
    change A 1 0 = 0 at ht
    have e := congrFun (congrFun h 0) 0
    change A 0 0 * A 0 0 + A 0 1 * A 1 0 = d * 1 at e
    simpa [ht] using e
  · unfold normalizes fixedByConj inW_s1s3
    refine ⟨⟨rfl, rfl, fun _ h => h⟩, ⟨by decide, by decide, ?_⟩, by decide,
      fun _ h => ⟨h, rfl⟩, ?_, by decide, by decide⟩
    · rintro _ (rfl | rfl | rfl | rfl) <;> decide
    · intro x
      constructor
      · rintro ⟨(rfl | rfl | rfl | rfl), h⟩ <;> revert h <;> decide
      · rintro (rfl | rfl) <;> decide
  · intro K inst a b c hab hac hbc ds dt
    simp only [diagComm]
    refine ⟨?_, ?_, ?_⟩
    · intro M h i j
      specialize h i j
      fin_cases i <;> fin_cases j <;> simp [ds, dt] at h ⊢ <;>
        first | exact h | exact mul_comm _ _ |
          (rw [hab (M _ _) (by
            rw [sub_mul]
            apply sub_eq_zero.mpr
            first | exact (mul_comm _ _).trans h | exact h.symm.trans (mul_comm _ _))]; simp)
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [witnessE12, dt]
    · intro h
      exact hbc (by simpa [witnessE12, ds] using (h 1 2).symm)
  · intro h
    exact (by decide : ¬ (0 = 1 ∨ 0 = (2 : ℕ))) (h 0 rfl)
  · decide
  · decide
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, permId 4, by decide, by decide⟩
    · exact ⟨rfl, s4_s3, by decide, by decide⟩
