import OMAStatements.S_mo_375377
import Mathlib

-- Problem: mo-375377
-- Upstream: https://mathoverflow.net/questions/375377
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux375377

open OMA.S_mo_375377

variable (G : Type) [Group G] [TopologicalSpace G]

noncomputable abbrev triv : Representation ℂ G (ℕ →₀ ℂ) := Representation.trivial ℂ G (ℕ →₀ ℂ)

lemma smooth_top : smoothVectors (triv G) = ⊤ :=
  eq_top_iff.2 fun w _ => ⟨⊤, fun k _ => by simp⟩

lemma contra_mem (f : Module.Dual ℂ (ℕ →₀ ℂ)) : f ∈ contragredient (triv G) :=
  ⟨⊤, fun k _ => by
    apply LinearMap.ext
    intro w
    rw [Representation.dual_apply]; rfl⟩

omit [TopologicalSpace G] in
lemma dual_triv (k : G) (f : Module.Dual ℂ (ℕ →₀ ℂ)) : Representation.dual (triv G) k f = f := by
  apply LinearMap.ext
  intro w
  rw [Representation.dual_apply]; rfl

lemma not_fin : ¬ Module.Finite ℂ (ℕ →₀ ℂ) := by
  intro h
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  exact not_finite ℕ

lemma not_adm : ¬ IsAdmissible (triv G) ∨ ¬ CompactSpace G := by
  by_cases hc : CompactSpace G
  · left
    rintro ⟨-, h⟩
    have h1 := h ⊤ (by simpa using isCompact_univ)
    have h2 : fixedBy (⊤ : OpenSubgroup G).toSubgroup (triv G) = ⊤ := by
      refine eq_top_iff.2 fun w _ => ?_
      simp [fixedBy]
    rw [h2] at h1
    exact not_fin (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := ℕ →₀ ℂ)))
  · right; exact hc

/-- sum of coordinates -/
noncomputable def c : Module.Dual ℂ (ℕ →₀ ℂ) := Finsupp.linearCombination ℂ (fun _ => (1 : ℂ))

noncomputable def S : Submodule ℂ (Module.Dual ℂ (ℕ →₀ ℂ)) :=
  Submodule.span ℂ (Set.range fun n : ℕ => (Finsupp.lapply n : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ))

lemma S_tail (g : Module.Dual ℂ (ℕ →₀ ℂ)) (hg : g ∈ S) :
    ∃ N : ℕ, ∀ m, N ≤ m → g (Finsupp.single m 1) = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨n + 1, fun m hm => ?_⟩
    have : m ≠ n := by omega
    simp [this]
  | zero => exact ⟨0, fun m _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    rw [LinearMap.add_apply, h₁ m (le_trans (le_max_left _ _) hm),
      h₂ m (le_trans (le_max_right _ _) hm), add_zero]
  | smul a x _ hx =>
    obtain ⟨N, h⟩ := hx
    exact ⟨N, fun m hm => by rw [LinearMap.smul_apply, h m hm, smul_zero]⟩

lemma c_notMem : c ∉ S := by
  intro h
  obtain ⟨N, hN⟩ := S_tail c h
  have := hN N le_rfl
  simp [c] at this

lemma exists_F : ∃ F : Module.Dual ℂ (Module.Dual ℂ (ℕ →₀ ℂ)),
    F c ≠ 0 ∧ ∀ n : ℕ, F (Finsupp.lapply n) = 0 := by
  obtain ⟨F, hF, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c_notMem (Module.Projective.of_free)
  refine ⟨F, hF, fun n => ?_⟩
  have : F (Finsupp.lapply n) ∈ S.map F :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨n, rfl⟩)
  rw [hS] at this
  simpa using this

end OMA.Aux375377

open OMA.S_mo_375377 OMA.Aux375377 in
theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  intro G _ _ _ _
  refine ⟨smooth_top G, ?_, ?_⟩
  · rcases not_adm G with h | h
    · exact h
    · exact (h inferInstance).elim
  · obtain ⟨F, hc, hδ⟩ := exists_F
    refine ⟨F.comp (contragredient (triv G)).subtype, ⟨⊤, fun k _ f h => ?_⟩, fun v hv => ?_⟩
    · simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [dual_triv]
    · have key : ∀ f : Module.Dual ℂ (ℕ →₀ ℂ), F f = f v := fun f => by
        have := congrArg (fun Φ => Φ ⟨f, contra_mem G f⟩) hv
        simpa [evalContra] using this
      have hv0 : v = 0 := by
        ext n
        have := key (Finsupp.lapply n)
        rw [hδ n] at this
        simpa using this.symm
      apply hc
      rw [key, hv0, map_zero]
