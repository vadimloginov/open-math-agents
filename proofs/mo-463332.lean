import OMAStatements.S_mo_463332
import Mathlib

-- Problem: mo-463332
-- Upstream: https://mathoverflow.net/questions/463332
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_463332

theorem OMA.solution : type_of% @OMA.S_mo_463332.main := by
  intro k _ u
  have hc : ∀ g : Matrix (Fin 2) (Fin 2) k,
      g * kostant u = kostant u * g ↔ ∃ a b : k, g = centMat u a b := by
    intro g
    constructor
    · intro h
      have h₀ := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 0 0) h
      have h₁ := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 1 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two, kostant] at h₀ h₁
      refine ⟨g 0 0, g 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [centMat, h₀, h₁, mul_comm]
    · rintro ⟨a,b,rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, kostant, centMat, mul_comm]
  have hd : ∀ a b : k, (centMat u a b).det = a ^ 2 - b ^ 2 * u := by
    intro a b
    simp [Matrix.det_fin_two, centMat]
    ring
  refine ⟨hc, ?_, hd, ?_⟩
  · intro g h hg hh
    obtain ⟨a,b,rfl⟩ := (hc g).mp hg
    obtain ⟨c,d,rfl⟩ := (hc h).mp hh
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, centMat] <;> ring
  intro v huv hv
  subst u
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨g,hg⟩ ⟨h,hh⟩ he
    obtain ⟨a,b,rfl⟩ := (hc g).mp hg
    obtain ⟨c,d,rfl⟩ := (hc h).mp hh
    simp [centMat] at he
    have hb : b = d := by
      linear_combination w * he.1 - w * he.2 - (b - d) * hw
    have ha : a = c := by linear_combination he.1 - v * hb
    subst c
    subst d
    rfl
  · rintro ⟨x,y⟩
    let b := (x - y) * w
    refine ⟨⟨centMat (v ^ 2) (x - b * v) b, (hc _).mpr ⟨_,_,rfl⟩⟩, ?_⟩
    apply Prod.ext
    · change x - b * v + b * v = x
      ring
    · change x - b * v - b * v = y
      unfold b
      linear_combination (y - x) * hw
  · rintro ⟨g,hg⟩ ⟨h,hh⟩
    obtain ⟨a,b,rfl⟩ := (hc g).mp hg
    obtain ⟨c,d,rfl⟩ := (hc h).mp hh
    apply Prod.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, centMat] <;> ring
  · rintro ⟨g,hg⟩
    obtain ⟨a,b,rfl⟩ := (hc g).mp hg
    change IsUnit (centMat (v ^ 2) a b).det ↔ IsUnit (a + b * v) ∧ IsUnit (a - b * v)
    rw [hd, ← IsUnit.mul_iff, show a ^ 2 - b ^ 2 * v ^ 2 = (a + b * v) * (a - b * v) by ring]
