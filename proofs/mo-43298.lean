import OMAStatements.S_mo_43298
import Mathlib

-- Problem: mo-43298
-- Upstream: https://mathoverflow.net/questions/43298
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_43298

lemma common {n : ℕ} : ∀ (k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ),
    (∀ i j, A i * A j = A j * A i) →
    ∀ W : Submodule ℂ (Fin n → ℂ), W ≠ ⊥ → (∀ i, ∀ w ∈ W, (A i).mulVec w ∈ W) →
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i : Fin k, ∃ μ : ℂ, (A i).mulVec v = μ • v := by
  intro k
  induction k with
  | zero =>
    intro A _ W hW _
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, hv0, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro A hA W hW hinv
    set g := Matrix.toLin' (A (Fin.last k))
    have hgW : ∀ w ∈ W, g w ∈ W := by
      intro w hw; simp only [g, Matrix.toLin'_apply]; exact hinv _ w hw
    set g' : Module.End ℂ W := g.restrict hgW
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue g'
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx1 : g' x = μ • x := Module.End.mem_eigenspace_iff.mp hx.1
    have hgx : (A (Fin.last k)).mulVec (x : Fin n → ℂ) = μ • (x : Fin n → ℂ) := by
      have := congrArg Subtype.val hx1
      simpa [g', g, LinearMap.restrict_apply, Matrix.toLin'_apply] using this
    set W' : Submodule ℂ (Fin n → ℂ) := W ⊓ Module.End.eigenspace g μ
    have hmemW' : ∀ w, w ∈ W' ↔ w ∈ W ∧ (A (Fin.last k)).mulVec w = μ • w := by
      intro w
      simp only [W', Submodule.mem_inf, Module.End.mem_eigenspace_iff, g, Matrix.toLin'_apply]
    have hW' : W' ≠ ⊥ := by
      intro h
      have : (x : Fin n → ℂ) ∈ W' := (hmemW' _).mpr ⟨x.2, hgx⟩
      rw [h, Submodule.mem_bot] at this
      exact hx.2 (Subtype.ext this)
    have hinv' : ∀ i : Fin k, ∀ w ∈ W', (A (Fin.castSucc i)).mulVec w ∈ W' := by
      intro i w hw
      rw [hmemW'] at hw ⊢
      refine ⟨hinv _ w hw.1, ?_⟩
      rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec, hw.2, Matrix.mulVec_smul]
    obtain ⟨v, hv, hv0, hvi⟩ := ih (fun i => A (Fin.castSucc i)) (fun i j => hA _ _) W' hW' hinv'
    rw [hmemW'] at hv
    refine ⟨v, hv.1, hv0, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact ⟨μ, hv.2⟩
    | cast i => exact hvi i

end OMA.Aux_mo_43298

theorem OMA.solution : type_of% @OMA.S_mo_43298.main := by
  intro n k hn A hA
  obtain ⟨v, -, hv0, hv⟩ := OMA.Aux_mo_43298.common k A hA ⊤
    (by
      intro h
      have : (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ)) ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := trivial
      rw [h, Submodule.mem_bot] at this
      simpa using congrFun this ⟨0, hn⟩)
    (fun _ _ _ => trivial)
  exact ⟨v, hv0, hv⟩
