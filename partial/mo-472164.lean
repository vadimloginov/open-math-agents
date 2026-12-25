import OMAStatements.S_mo_472164
import Mathlib
-- ID: mo-472164
-- UTC: 2026-12-25T22:44:00Z
-- SHA: 35e571bdfc9936a8413f3f56e595c521e9705456
-- Model: GPT-6

open OMA.S_mo_472164
open scoped ContDiff

-- Missing input: tightness of dy - 2x dz on R³ (Bennequin).
-- The circle t = 2 bounds a disk in the plane z = 0. Its entire tangent
-- plane along the boundary lies in the kernel of the polynomial form.
set_option maxHeartbeats 2000000 in
theorem OMA.partial_1
    (tight : ∀ F G : E3 → E3, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      (∀ p, G (F p) = p) → (∀ p, F (G p) = p) →
      ∃ p v : E3, p 0 = 0 ∧ (p 1 + 1)^2 + (p 2)^2 = 2 ∧ v 0 = 0 ∧
        fderiv ℝ F p v 2 - 2 * F p 1 * fderiv ℝ F p v 0 ≠ 0) :
    ¬ (type_of% @OMA.S_mo_472164.main) := by
  let X := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let Y := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let t : E3 → ℝ := fun p => (X p + 1)^2 + (Y p)^2
  let a : Form1 := fun p => ![1 - t p, -(2 - t p) * Y p, (2 - t p) * (X p + 1)]
  let b : Form1 := fun p => ![-2 * X p, 0, 1]
  have ha : IsContactForm a := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [a, t] <;> fun_prop
    · intro p i
      fin_cases i <;> simp [a, t, X, Y, e0]
    · intro p
      have dt := (((X.hasFDerivAt (x := p)).add_const (1 : ℝ)).pow 2).add
        ((Y.hasFDerivAt (x := p)).pow 2)
      have d0 := dt.const_sub (1 : ℝ)
      have d1 := (dt.const_sub (2 : ℝ)).neg.mul (Y.hasFDerivAt (x := p))
      have d2 := (dt.const_sub (2 : ℝ)).mul ((X.hasFDerivAt (x := p)).add_const (1 : ℝ))
      simp only [contactVolume, pderiv, a, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, t]
      erw [d0.fderiv, d1.fderiv, d2.fderiv]
      simp [X, Y]
      nlinarith [sq_nonneg ((p 1 + 1)^2 + (p 2)^2 - 1)]
  have hb : IsContactForm b := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [b] <;> fun_prop
    · intro p i
      fin_cases i <;> simp [b, X, e0]
    · intro p
      have d := (X.hasFDerivAt (x := p)).const_mul (2 : ℝ)
      simp [contactVolume, pderiv, b]
      erw [d.fderiv]
      simp [X]
  intro h
  obtain ⟨F,G,_,_,s,hF,hG,hGF,hFG,_,_,_,he⟩ := h a b ha hb (by
    constructor
    · intro x i
      fin_cases i <;> simp [a,b,t,X,Y,corePt] <;> norm_num
    · intro x
      simp [a,t,X,Y,corePt])
  obtain ⟨p,v,_,hp,hv,hn⟩ := tight F G hF hG hGF hFG
  apply hn
  have ht : t p = 2 := hp
  specialize he p v
  simp [evalForm, Fin.sum_univ_succ, a, b, ht, hv, X] at he
  linarith

#print axioms OMA.partial_1
