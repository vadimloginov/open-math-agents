import OMAStatements.S_mo_479492
import Mathlib

-- Problem: mo-479492
-- Upstream: https://mathoverflow.net/questions/479492
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux479492

open exteriorPower

variable {K : Type} [Field K]

/-- The rows of the matrix `ψ (e_i ∧ e_j)` all lie in a finite-dimensional subspace. -/
def P (ψ : Module.Dual K (⋀[K]^2 (ℕ →₀ K))) : Prop :=
  ∃ W : Submodule K (ℕ → K), FiniteDimensional K W ∧
    ∀ i : ℕ, (fun j : ℕ => ψ (ιMulti K 2 ![Finsupp.single i 1, Finsupp.single j 1])) ∈ W

lemma P_pairingDual (ω : ⋀[K]^2 (Module.Dual K (ℕ →₀ K))) :
    P (pairingDual K (ℕ →₀ K) 2 ω) := by
  have hω : ω ∈ Submodule.span K (Set.range (ιMulti K 2)) := by
    rw [ιMulti_span]; exact Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    refine ⟨Submodule.span K {fun j => f 0 (Finsupp.single j 1),
      fun j => f 1 (Finsupp.single j 1)},
      FiniteDimensional.span_of_finite K ((Set.finite_singleton _).insert _), fun i => ?_⟩
    have : (fun j : ℕ => pairingDual K (ℕ →₀ K) 2 (ιMulti K 2 f)
        (ιMulti K 2 ![Finsupp.single i 1, Finsupp.single j 1])) =
        f 0 (Finsupp.single i 1) • (fun j => f 1 (Finsupp.single j 1)) -
        f 1 (Finsupp.single i 1) • (fun j => f 0 (Finsupp.single j 1)) := by
      ext j
      simp [pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
    rw [this]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  | zero =>
    refine ⟨⊥, inferInstance, fun i => ?_⟩
    simp only [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨W1, h1, hW1⟩ := hx
    obtain ⟨W2, h2, hW2⟩ := hy
    refine ⟨W1 ⊔ W2, inferInstance, fun i => ?_⟩
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (hW1 i) (hW2 i)
  | smul c x _ hx =>
    obtain ⟨W, h, hW⟩ := hx
    refine ⟨W, h, fun i => ?_⟩
    simp only [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c (hW i)

open Classical in
/-- Coefficients of the target functional on the basis of `⋀²`. -/
noncomputable def g (s : Set.powersetCard ℕ 2) : K :=
  if ∃ m, 2 * m ∈ s ∧ 2 * m + 1 ∈ s then 1 else 0

/-- The target functional. -/
noncomputable def φ : Module.Dual K (⋀[K]^2 (ℕ →₀ K)) :=
  (Finsupp.basisSingleOne.exteriorPower 2).constr K g

open Classical in
lemma φ_lt (i j : ℕ) (h : i < j) :
    (φ : Module.Dual K _) (ιMulti K 2 ![Finsupp.single i (1:K), Finsupp.single j 1]) =
      if ∃ m, (2 * m = i ∨ 2 * m = j) ∧ (2 * m + 1 = i ∨ 2 * m + 1 = j) then 1 else 0 := by
  classical
  let a : Fin 2 ↪o ℕ := OrderEmbedding.ofStrictMono ![i, j] (by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)
  have ha : ∀ x, a x = ![i, j] x := fun x => rfl
  have hb : (Finsupp.basisSingleOne.exteriorPower 2 (Set.powersetCard.ofFinEmbEquiv a)) =
      ιMulti K 2 ![Finsupp.single i (1:K), Finsupp.single j 1] := by
    rw [basis_apply, ιMulti_family, Equiv.symm_apply_apply]
    congr 1
    ext x : 1
    fin_cases x <;> simp [ha]
  have hmem : ∀ n, n ∈ Set.powersetCard.ofFinEmbEquiv a ↔ (n = i ∨ n = j) := by
    intro n
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    simp [ha, Fin.exists_fin_two, eq_comm]
  rw [← hb, φ, Module.Basis.constr_basis, g]
  simp only [hmem]

lemma φ_swap (i j : ℕ) :
    (φ : Module.Dual K _) (ιMulti K 2 ![Finsupp.single i (1:K), Finsupp.single j 1]) =
      - φ (ιMulti K 2 ![Finsupp.single j (1:K), Finsupp.single i 1]) := by
  have h := (ιMulti K 2 (M := ℕ →₀ K)).map_swap
    ![Finsupp.single j (1:K), Finsupp.single i 1] (i := 0) (j := 1) (by decide)
  have e : (![Finsupp.single j (1:K), Finsupp.single i 1] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Finsupp.single i (1:K), Finsupp.single j 1] := by
    ext x : 1
    fin_cases x <;> simp
  rw [e] at h
  rw [h, map_neg]

lemma φ_row (k k' : ℕ) :
    (φ : Module.Dual K _) (ιMulti K 2 ![Finsupp.single (2 * k) (1:K), Finsupp.single (2 * k' + 1) 1]) =
      if k = k' then 1 else 0 := by
  rcases lt_or_gt_of_ne (show 2 * k ≠ 2 * k' + 1 by omega) with h | h
  · rw [φ_lt _ _ h]
    by_cases hk : k = k'
    · subst hk
      have hex : ∃ m, (2 * m = 2 * k ∨ 2 * m = 2 * k + 1) ∧
          (2 * m + 1 = 2 * k ∨ 2 * m + 1 = 2 * k + 1) := ⟨k, by omega⟩
      rw [if_pos hex, if_pos rfl]
    · have hex : ¬ ∃ m, (2 * m = 2 * k ∨ 2 * m = 2 * k' + 1) ∧
          (2 * m + 1 = 2 * k ∨ 2 * m + 1 = 2 * k' + 1) := by
        rintro ⟨m, h1, h2⟩
        omega
      rw [if_neg hex, if_neg hk]
  · have hk : k ≠ k' := by omega
    have hex : ¬ ∃ m, (2 * m = 2 * k' + 1 ∨ 2 * m = 2 * k) ∧
        (2 * m + 1 = 2 * k' + 1 ∨ 2 * m + 1 = 2 * k) := by
      rintro ⟨m, h1, h2⟩
      omega
    rw [φ_swap, φ_lt _ _ h, if_neg hex, if_neg hk, neg_zero]

end OMA.Aux479492

theorem OMA.solution : type_of% @OMA.S_mo_479492.main := by
  intro K _ hsurj
  obtain ⟨ω, hω⟩ := hsurj (OMA.Aux479492.φ (K := K))
  obtain ⟨W, hW, hrow⟩ := OMA.Aux479492.P_pairingDual ω
  rw [hω] at hrow
  let r : ℕ → W := fun k => ⟨_, hrow (2 * k)⟩
  have hli : LinearIndependent K r := by
    apply LinearIndependent.of_comp W.subtype
    refine LinearIndependent.of_pairwise_dual_eq_zero_one _
      (fun k => LinearMap.proj (2 * k + 1)) ?_ ?_
    · intro k k' hne
      simp [r, OMA.Aux479492.φ_row, Ne.symm hne]
    · intro k
      simp [r, OMA.Aux479492.φ_row]
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ
