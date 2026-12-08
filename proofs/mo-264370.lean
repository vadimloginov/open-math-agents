import OMAStatements.S_mo_264370
import Mathlib

-- Problem: mo-264370
-- Upstream: https://mathoverflow.net/questions/264370
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux264370

open Matrix OMA.S_mo_264370

variable {A : Type} [Ring A] [Algebra ℂ A]

lemma tr_map_mul {m n k : Type} [Fintype n] (C : Matrix m n ℂ) (X : Matrix n k A) :
    (C.map (algebraMap ℂ A) * X)ᵀ = Xᵀ * (Cᵀ.map (algebraMap ℂ A)) := by
  ext i j
  simp only [transpose_apply, mul_apply, map_apply]
  exact Finset.sum_congr rfl fun x _ => Algebra.commutes _ _

lemma tr_mul_map {m n k : Type} [Fintype n] (X : Matrix m n A) (C : Matrix n k ℂ) :
    (X * C.map (algebraMap ℂ A))ᵀ = (Cᵀ.map (algebraMap ℂ A)) * Xᵀ := by
  ext i j
  simp only [transpose_apply, mul_apply, map_apply]
  exact Finset.sum_congr rfl fun x _ => (Algebra.commutes _ _).symm

lemma mem_map_mul {m n k : Type} [Fintype n] (P : Submodule ℂ A) (C : Matrix m n ℂ)
    (X : Matrix n k A) (h : ∀ i j, X i j ∈ P) (i : m) (j : k) :
    (C.map (algebraMap ℂ A) * X) i j ∈ P := by
  simp only [mul_apply, map_apply]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← Algebra.smul_def]
  exact P.smul_mem _ (h _ _)

lemma mem_mul_map {m n k : Type} [Fintype n] (P : Submodule ℂ A) (X : Matrix m n A)
    (C : Matrix n k ℂ) (h : ∀ i j, X i j ∈ P) (i : m) (j : k) :
    (X * C.map (algebraMap ℂ A)) i j ∈ P := by
  simp only [mul_apply, map_apply]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact P.smul_mem _ (h _ _)

variable {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

omit [DecidableEq O] in
lemma conj_eq (C C' : Matrix O O ℂ) (a : Matrix E E A) (b : Matrix E O A) (c : Matrix O E A)
    (d : Matrix O O A) :
    (fromBlocks 1 0 0 (C'.map (algebraMap ℂ A)) : Matrix (E ⊕ O) (E ⊕ O) A) * fromBlocks a b c d *
      fromBlocks 1 0 0 (C.map (algebraMap ℂ A)) =
    fromBlocks a (b * C.map (algebraMap ℂ A)) (C'.map (algebraMap ℂ A) * c)
      (C'.map (algebraMap ℂ A) * d * C.map (algebraMap ℂ A)) := by
  simp [fromBlocks_multiply]

omit [DecidableEq O] in
lemma stT_conj (C C' : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A) :
    stT (fromBlocks 1 0 0 (C'.map (algebraMap ℂ A)) * M * fromBlocks 1 0 0 (C.map (algebraMap ℂ A)))
      = fromBlocks 1 0 0 (Cᵀ.map (algebraMap ℂ A)) * stT M *
          fromBlocks 1 0 0 (C'ᵀ.map (algebraMap ℂ A)) := by
  rw [← fromBlocks_toBlocks M]
  generalize M.toBlocks₁₁ = a
  generalize M.toBlocks₁₂ = b
  generalize M.toBlocks₂₁ = c
  generalize M.toBlocks₂₂ = d
  rw [conj_eq]
  simp only [stT, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, tr_map_mul, tr_mul_map]
  simp [fromBlocks_multiply, Matrix.mul_assoc]

omit [DecidableEq O] in
lemma isSuper_conj (𝒜 : ZMod 2 → Submodule ℂ A) (C C' : Matrix O O ℂ)
    (M : Matrix (E ⊕ O) (E ⊕ O) A) (h : IsSuperMat 𝒜 M) :
    IsSuperMat 𝒜 (fromBlocks 1 0 0 (C'.map (algebraMap ℂ A)) * M *
      fromBlocks 1 0 0 (C.map (algebraMap ℂ A))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [← fromBlocks_toBlocks M, conj_eq]
  refine ⟨fun i j => h1 i j, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · exact mem_mul_map _ _ _ (fun i j => h2 i j) i j
  · exact mem_map_mul _ _ _ (fun i j => h3 i j) i j
  · exact mem_mul_map _ _ _ (fun i j => mem_map_mul _ _ _ (fun i j => h4 i j) i j) i j

lemma map_mul_one {C C' : Matrix O O ℂ} (h : C * C' = 1) :
    C.map (algebraMap ℂ A) * C'.map (algebraMap ℂ A) = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

lemma dg_mul_one {C C' : Matrix O O ℂ} (h : C * C' = 1) :
    (fromBlocks 1 0 0 (C.map (algebraMap ℂ A)) : Matrix (E ⊕ O) (E ⊕ O) A) *
      fromBlocks 1 0 0 (C'.map (algebraMap ℂ A)) = 1 := by
  simp [fromBlocks_multiply, map_mul_one h]

omit [DecidableEq O] in
lemma form_conj (p : ℕ) {S1 S2 C : Matrix O O ℂ} (h : Cᵀ * S1 * C = S2) :
    (fromBlocks 1 0 0 (Cᵀ.map (algebraMap ℂ A)) : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A) *
      (Hform p S1).map (algebraMap ℂ A) * fromBlocks 1 0 0 (C.map (algebraMap ℂ A)) =
      (Hform p S2).map (algebraMap ℂ A) := by
  subst h
  simp [Hform, fromBlocks_map, fromBlocks_multiply, Matrix.map_mul]

lemma fwd (p : ℕ) {S1 S2 R R' : Matrix O O ℂ} (h1 : R' * R = 1) (h2 : R * R' = 1)
    (hS : Rᵀ * S1 * R = S2) (hS' : R'ᵀ * S2 * R' = S1)
    (𝒜 : ZMod 2 → Submodule ℂ A) (M : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A)
    (h : InOSP 𝒜 (Hform p S1) M) :
    InOSP 𝒜 (Hform p S2) (fromBlocks 1 0 0 (R'.map (algebraMap ℂ A)) * M *
      fromBlocks 1 0 0 (R.map (algebraMap ℂ A))) := by
  obtain ⟨hs, hu1, hu2, he⟩ := h
  refine ⟨isSuper_conj 𝒜 R R' M hs, ?_, ?_, ?_⟩
  · rw [← fromBlocks_toBlocks M, conj_eq, toBlocks_fromBlocks₁₁]; exact hu1
  · rw [← fromBlocks_toBlocks M, conj_eq, toBlocks_fromBlocks₂₂]
    have u1 : IsUnit (R'.map (algebraMap ℂ A)) :=
      ⟨⟨_, _, map_mul_one h1, map_mul_one h2⟩, rfl⟩
    have u2 : IsUnit (R.map (algebraMap ℂ A)) :=
      ⟨⟨_, _, map_mul_one h2, map_mul_one h1⟩, rfl⟩
    exact (u1.mul hu2).mul u2
  · rw [stT_conj]
    set D := (fromBlocks 1 0 0 (R.map (algebraMap ℂ A)) : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A)
    set D' := (fromBlocks 1 0 0 (R'.map (algebraMap ℂ A)) : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A)
    set Dt := (fromBlocks 1 0 0 (Rᵀ.map (algebraMap ℂ A)) : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A)
    set Dt' := (fromBlocks 1 0 0 (R'ᵀ.map (algebraMap ℂ A)) : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A)
    have e1 : Dt' * (Hform p S2).map (algebraMap ℂ A) * D' = (Hform p S1).map (algebraMap ℂ A) :=
      form_conj p hS'
    have e2 : Dt * (Hform p S1).map (algebraMap ℂ A) * D = (Hform p S2).map (algebraMap ℂ A) :=
      form_conj p hS
    calc Dt * stT M * Dt' * (Hform p S2).map (algebraMap ℂ A) * (D' * M * D)
        = Dt * (stT M * (Dt' * (Hform p S2).map (algebraMap ℂ A) * D') * M) * D := by
          simp only [Matrix.mul_assoc]
      _ = (Hform p S2).map (algebraMap ℂ A) := by rw [e1, he, e2]

theorem equiv_of (p : ℕ) {S R R' : Matrix O O ℂ} (h1 : R' * R = 1) (h2 : R * R' = 1)
    (hS : Rᵀ * R = S) : OSPEquiv p S := by
  have hS1 : Rᵀ * 1 * R = S := by rw [Matrix.mul_one, hS]
  have hS2 : R'ᵀ * S * R' = 1 := by
    rw [← hS, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one, ← transpose_mul, h2,
      transpose_one]
  refine ⟨R, R', h1, h2, ?_⟩
  intro A _ _ 𝒜 _ _ M
  refine ⟨fwd p h1 h2 hS1 hS2 𝒜 M, fun h => ?_⟩
  have := fwd p h2 h1 hS2 hS1 𝒜 _ h
  have e1 : (fromBlocks 1 0 0 (R.map (algebraMap ℂ A)) : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A) *
      fromBlocks 1 0 0 (R'.map (algebraMap ℂ A)) = 1 := dg_mul_one h2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc, e1,
    Matrix.mul_one] at this
  exact this

noncomputable def Re (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  fromBlocks 1 ((1 / 2 : ℂ) • 1) (Complex.I • 1) ((-Complex.I / 2) • 1)

lemma Re_tr (m : ℕ) : (Re m)ᵀ * Re m = Jeven m := by
  simp only [Re, Jeven, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_smul,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← add_smul]
  have a1 : (1 : Matrix (Fin m) (Fin m) ℂ) + (Complex.I * Complex.I) • 1 = 0 := by
    rw [Complex.I_mul_I]; simp
  have a2 : (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = 1 := by
    have := Complex.I_mul_I; linear_combination (-1/2 : ℂ) * this
  have a3 : (1 / 2 : ℂ) + (-Complex.I / 2) * Complex.I = 1 := by
    have := Complex.I_mul_I; linear_combination (-1/2 : ℂ) * this
  have a4 : (1 / 2 * (1 / 2) : ℂ) + (-Complex.I / 2) * (-Complex.I / 2) = 0 := by
    have := Complex.I_mul_I; linear_combination (1/4 : ℂ) * this
  rw [a1, a2, a3, a4]; simp

lemma Jeven_sq (m : ℕ) : Jeven m * Jeven m = 1 := by
  simp [Jeven, fromBlocks_multiply]

lemma Re_inv (m : ℕ) : (Jeven m * (Re m)ᵀ) * Re m = 1 := by
  rw [Matrix.mul_assoc, Re_tr, Jeven_sq]

lemma even (p m : ℕ) : OSPEquiv p (Jeven m) :=
  equiv_of p (Re_inv m) (_root_.mul_eq_one_comm.mp (Re_inv m)) (Re_tr m)

lemma odd (p m : ℕ) : OSPEquiv p (Jodd m) := by
  have h1 : (fromBlocks (Jeven m * (Re m)ᵀ) 0 0 1 :
      Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℂ) * fromBlocks (Re m) 0 0 1 = 1 := by
    rw [fromBlocks_multiply]; simp [Re_inv]
  refine equiv_of p h1 (_root_.mul_eq_one_comm.mp h1) ?_
  rw [fromBlocks_transpose, fromBlocks_multiply]
  simp [Re_tr, Jodd]

end OMA.Aux264370

theorem OMA.solution : type_of% @OMA.S_mo_264370.main :=
  fun p m => ⟨OMA.Aux264370.even p m, OMA.Aux264370.odd p m⟩
