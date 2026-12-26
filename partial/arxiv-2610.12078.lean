import OMAStatements.S_arxiv_2610_12078
-- ID: arxiv-2610.12078
-- UTC: 2026-12-26T09:59:23Z
-- SHA: 83f3fb838a73f4cbf5b61d84ba8a4bde9b502c6c
-- Model: GPT-6
-- A common degree-d divisor on a line forces d-secancy, including multiplicities.
-- It remains to force such lines through every point or construct a smooth example.
open MvPolynomial OMA.S_arxiv_2610_12078

theorem OMA.partial_1 (n : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ n) ≤ n+1 := by
  let H := homogeneousSubmodule (Fin 2) ℂ n
  let D (i : Fin (n+1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i.val,n-i.val]
  let F : H →ₗ[ℂ] (Fin (n+1) → ℂ) :=
    LinearMap.pi fun i => (lcoeff ℂ (D i)).comp H.subtype
  have hi : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    by_cases hd : d.degree = n
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
      let i : Fin (n+1) := ⟨d 0, by omega⟩
      have hh : D i = d := by
        ext j
        fin_cases j <;> simp [D,i]; omega
      rw [← hh]
      exact congrFun he i
    · have hx : x.val.IsHomogeneous n := x.property
      have hy : y.val.IsHomogeneous n := y.property
      rw [hx.coeff_eq_zero hd, hy.coeff_eq_zero hd]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem OMA.partial_2 {r d : ℕ} (P : Ideal (MvPolynomial (Fin (r+1)) ℂ))
    (p q : Fin (r+1) → ℂ) (g : MvPolynomial (Fin 2) ℂ) (hg : g.IsHomogeneous d)
    (h : ∀ f ∈ lineIdeal P p q, g ∣ f) : IsSecantLine d P p q := by
  refine ⟨d, ?_⟩
  intro m hm
  let H := homogeneousSubmodule (Fin 2) ℂ (m-d)
  let L := LinearMap.mulLeft ℂ g
  have hle : (lineIdeal P p q).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 2) ℂ m ≤
      H.map L := by
    intro f hf
    obtain ⟨u,hu⟩ := h f hf.1
    have hh : f.IsHomogeneous m := hf.2
    rw [← homogeneousComponent_eq_self hh, hu, ← sum_homogeneousComponent u, Finset.mul_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    have ht := hg.mul (homogeneousComponent_isHomogeneous i u)
    rw [homogeneousComponent_of_mem (show g * homogeneousComponent i u ∈
      homogeneousSubmodule (Fin 2) ℂ (d+i) from ht)]
    split
    · have hi : i = m-d := by omega
      subst i
      exact ⟨_, homogeneousComponent_mem _ _, rfl⟩
    · exact Submodule.zero_mem _
  have fg : H.FG := homogeneousSubmodule_fg (Fin 2) ℂ (m-d)
  let _ : Module.Finite ℂ H := Module.Finite.iff_fg.mpr fg
  let _ : Module.Finite ℂ (H.map L) := Module.Finite.iff_fg.mpr (fg.map L)
  have hdim := (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_map_le L H).trans (OMA.partial_1 (m-d)))
  omega
#print axioms OMA.partial_1
#print axioms OMA.partial_2

-- Necessary obstruction at one center of projection, for every generating set.
theorem OMA.partial_3 {r d : ℕ} (P : Ideal (MvPolynomial (Fin (r+1)) ℂ))
    (h : ¬ SecantLocusIsEverything d P) :
    ∃ p : Fin (r+1) → ℂ, p ≠ 0 ∧ ∀ q, LinearIndependent ℂ ![p,q] →
      ∀ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous d →
      ∀ S : Set (MvPolynomial (Fin (r+1)) ℂ), Ideal.span S = P →
      ∃ f ∈ S, ¬ g ∣ aeval (fun i => C (p i) * X 0 + C (q i) * X 1) f := by
  unfold SecantLocusIsEverything at h
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  refine ⟨p,hp,?_⟩
  intro q hq g hg S hS
  by_contra! hall
  apply h q hq
  apply OMA.partial_2 P p q g hg
  have hle : lineIdeal P p q ≤ Ideal.span {g} := by
    unfold lineIdeal
    rw [← hS, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact Ideal.mem_span_singleton.mpr (hall f hf)
  exact fun f hf => Ideal.mem_span_singleton.mp (hle hf)
#print axioms OMA.partial_3
