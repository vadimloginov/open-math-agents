import OMAStatements.S_arxiv_2203_08178
import Mathlib

-- ID: arxiv-2203.08178
-- UTC: 2026-12-26T12:21:36Z
-- Source: 6591552e8e40240e4e89ab56761e171e784606e6
-- Model: GPT-6
-- It remains to find a coordinate in the kernel of every such surjection.
open MvPolynomial OMA.S_arxiv_2203_08178

theorem OMA.partial_1 {k : Type} [Field k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k) (hs : Function.Surjective φ) :
    Rectifiable φ ↔ ∃ θ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (θ (X 0)) = 0 := by
  constructor
  · rintro ⟨θ, -, h, -⟩
    exact ⟨(renameEquiv k (Equiv.swap 0 1)).trans θ, by simpa using h⟩
  rintro ⟨θ, h⟩
  let ψ := φ.comp θ.toAlgHom
  have hz : ψ (X 0) = 0 := h
  obtain ⟨q, hq⟩ := hs Polynomial.X
  let p := θ.symm q
  have hp : ψ p = Polynomial.X := by simp [ψ, p, hq]
  let d : (MvPolynomial (Fin 3) k) →ₐ[k] (MvPolynomial (Fin 3) k) := aeval ![0, X 1, X 2]
  let F : (MvPolynomial (Fin 3) k) →ₐ[k] (MvPolynomial (Fin 3) k) := aeval ![d p - X 0, X 1, X 2]
  have fd : F.comp d = d := by
    ext i : 1
    fin_cases i <;> simp [F, d]
  have pd : ψ.comp d = ψ := by
    ext i : 1
    fin_cases i <;> simp [d, hz]
  have ff : F.comp F = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    have e : F (d p) = d p := AlgHom.congr_fun fd p
    ext i : 1
    have f (i : Fin 3) : F (X i) = ![d p - X 0, X 1, X 2] i := aeval_X _ _
    fin_cases i <;> simp [f, e]
  let τ := (AlgEquiv.ofAlgHom F F ff ff).trans θ
  let χ := φ.comp τ.toAlgHom
  have hx : χ (X 0) = Polynomial.X := by
    change ψ (F (X 0)) = _
    have e : ψ (d p) = ψ p := AlgHom.congr_fun pd p
    simp [F, e, hz, hp]
  let u : Polynomial k →ₐ[k] (MvPolynomial (Fin 3) k) := Polynomial.aeval (X 0)
  let G : (MvPolynomial (Fin 3) k) →ₐ[k] (MvPolynomial (Fin 3) k) := aeval ![X 0, u (χ (X 1)) - X 1, u (χ (X 2)) - X 2]
  have gu : G.comp u = u := by ext; simp [G, u]
  have cu : χ.comp u = AlgHom.id k _ := by ext; simp [u, hx]
  have gg : G.comp G = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    have e (r) : G (u r) = u r := AlgHom.congr_fun gu r
    have g (i : Fin 3) : G (X i) = ![X 0, u (χ (X 1)) - X 1, u (χ (X 2)) - X 2] i :=
      aeval_X _ _
    ext i : 1
    fin_cases i <;> simp [g, e]
  refine ⟨(AlgEquiv.ofAlgHom G G gg gg).trans τ, ?_, ?_, ?_⟩
  · change χ (G (X 0)) = _
    simp [G, hx]
  · change χ (G (X 1)) = _
    have e (r) : χ (u r) = r := AlgHom.congr_fun cu r
    simp [G, e]
  · change χ (G (X 2)) = _
    have e (r) : χ (u r) = r := AlgHom.congr_fun cu r
    simp [G, e]
