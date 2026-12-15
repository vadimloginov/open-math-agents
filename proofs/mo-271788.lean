import OMAStatements.S_mo_271788
import Mathlib

-- Problem: mo-271788
-- Upstream: https://mathoverflow.net/questions/271788
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_271788

theorem OMA.solution : type_of% @OMA.S_mo_271788.main := by
  have splitSig (S : HigherSignatureSystem) (k : Nat) (M : S.Manifold)
      (f : S.RefMap (k + 1) M) (x : TorusCohom (k + 1)) :
      S.higherSig M f x =
        S.higherSig M (S.proj f) (evenPart x) +
        S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x) := by
    simp only [HigherSignatureSystem.higherSig, sumOverSubsets, evenPart, oddPart,
      S.basis_even_proj, S.basis_odd_cut]
  refine ⟨splitSig, ?_, ?_⟩
  · intro S k M f x y c
    induction k generalizing M with
    | zero =>
      simp only [HigherSignatureSystem.higherSig, sumOverSubsets, add_mul, mul_assoc,
        and_self]
    | succ k ih =>
      obtain ⟨ae, me⟩ := ih M (S.proj f) (evenPart x) (evenPart y)
      obtain ⟨ao, mo⟩ := ih (S.cutManifold f) (S.cutMap f) (oddPart x) (oddPart y)
      constructor
      · rw [splitSig S k M f x, splitSig S k M f y]
        refine (splitSig S k M f _).trans ?_
        exact (congrArg₂ (· + ·) ae ao).trans (add_add_add_comm _ _ _ _)
      · rw [splitSig S k M f x, mul_add]
        refine (splitSig S k M f _).trans ?_
        exact congrArg₂ (· + ·) me mo
  · intro S k M M' h f x
    induction k generalizing M M' with
    | zero =>
      simp only [HigherSignatureSystem.higherSig, sumOverSubsets,
        S.basis_zero_eq_signature, S.signature_homotopy_invariant h]
    | succ k ih =>
      obtain ⟨hN, e⟩ := S.codim1_splitting h f
      rw [splitSig, splitSig S k M f, S.proj_naturality, e,
        ih M M' h, ih _ _ hN]
