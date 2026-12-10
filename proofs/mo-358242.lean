import OMAStatements.S_mo_358242
import Mathlib

-- Problem: mo-358242
-- Upstream: https://mathoverflow.net/questions/358242
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358242

open OMA.S_mo_358242

section General

variable {K g V : Type*} [Field K] [LieRing g] [LieAlgebra K g]
  [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]

theorem preserve (h : LieSubalgebra K g) (Ω : LieModuleHom K g V V)
    (μ : h → K) (v : V) (hv : v ∈ weightSpace h V μ) :
    Ω v ∈ weightSpace h V μ := by
  change ∀ x : h, ⁅(x : g), Ω v⁆ = μ x • Ω v
  intro x
  change ∀ x : h, ⁅(x : g), v⁆ = μ x • v at hv
  rw [← Ω.map_lie, hv x, map_smul]

theorem localFinite (h : LieSubalgebra K g)
    (hs : (⨆ μ : h → K, weightSpace h V μ) = ⊤)
    (hf : ∀ μ : h → K, Module.Finite K (weightSpace h V μ))
    (Ω : LieModuleHom K g V V) (v : V) :
    ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W := by
  have hv : v ∈ ⨆ μ : h → K, weightSpace h V μ := by rw [hs]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W) hv (fun μ w hw => ⟨_, hf μ, hw, preserve h Ω μ⟩) ?_ ?_
  · exact ⟨⊥, inferInstance, Submodule.zero_mem _, by simp⟩
  · rintro x y ⟨P, hP, hx, hp⟩ ⟨Q, hQ, hy, hq⟩
    let := hP
    let := hQ
    refine ⟨P ⊔ Q, inferInstance, Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨p, hp', q, hq', rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hp p hp', _, hq q hq', rfl⟩

theorem coeGen (Ω : LieModuleHom K g V V) (a : K) :
    (genEigenspaceSubmodule Ω a : Submodule K V) = Module.End.maxGenEigenspace Ω.toLinearMap a := by
  ext v
  rw [Module.End.mem_maxGenEigenspace]
  rfl

theorem independent (Ω : LieModuleHom K g V V) :
    iSupIndep (genEigenspaceSubmodule Ω) := by
  rw [← LieSubmodule.iSupIndep_toSubmodule]
  simp only [coeGen]
  exact Module.End.independent_maxGenEigenspace Ω.toLinearMap

theorem allGen [IsAlgClosed K] (Ω : LieModuleHom K g V V)
    (hl : ∀ v : V, ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W) :
    (⨆ a : K, genEigenspaceSubmodule Ω a) = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule_eq_top]
  simp only [coeGen]
  apply top_unique
  intro v _
  obtain ⟨W, hW, hv, hi⟩ := hl v
  let := hW
  let T : Module.End K W := Ω.toLinearMap.restrict hi
  have htop := Module.End.iSup_maxGenEigenspace_eq_top T
  have hw : (⟨v, hv⟩ : W) ∈ ⨆ a : K, T.maxGenEigenspace a := by rw [htop]; trivial
  change W.subtype ⟨v, hv⟩ ∈ _
  refine Submodule.iSup_induction _ (motive := fun w => W.subtype w ∈ ⨆ a : K, Module.End.maxGenEigenspace Ω.toLinearMap a) hw ?_ ?_ ?_
  · intro a w hw
    apply Submodule.mem_iSup_of_mem a
    change w ∈ Submodule.comap W.subtype (Module.End.maxGenEigenspace Ω.toLinearMap a)
    rw [← Module.End.genEigenspace_restrict Ω.toLinearMap W ⊤ a hi]
    exact hw
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem uniqueGen (Ω : LieModuleHom K g V V)
    (ht : (⨆ a : K, genEigenspaceSubmodule Ω a) = ⊤)
    (hn : Nontrivial V)
    (hc : ∀ U W : LieSubmodule K g V, IsCompl U W → U = ⊥ ∨ W = ⊥) :
    ∃! a : K, ∀ v : V, ∃ r : ℕ, ((Ω.toLinearMap - a • (1 : Module.End K V)) ^ r) v = 0 := by
  let := hn
  have hex : ∃ a : K, genEigenspaceSubmodule Ω a ≠ ⊥ := by
    by_contra! h
    simp [h] at ht
  obtain ⟨a, ha⟩ := hex
  have hind := independent Ω
  have hcompl : IsCompl (genEigenspaceSubmodule Ω a)
      (⨆ b : K, ⨆ _ : b ≠ a, genEigenspaceSubmodule Ω b) := by
    refine ⟨hind a, codisjoint_iff.mpr ?_⟩
    rw [← iSup_split_single, ht]
  have hb := (hc _ _ hcompl).resolve_left ha
  have hat : genEigenspaceSubmodule Ω a = ⊤ := by
    simpa [hb] using hcompl.sup_eq_top
  refine ⟨a, ?_, ?_⟩
  · intro v
    change v ∈ genEigenspaceSubmodule Ω a
    rw [hat]
    trivial
  · intro b h
    by_contra hne
    have hle : genEigenspaceSubmodule Ω b ≤ ⊥ := by
      rw [← hb]
      exact le_iSup_of_le b (le_iSup_of_le hne le_rfl)
    have hbt : genEigenspaceSubmodule Ω b = ⊤ := by
      apply top_unique
      intro v _
      exact h v
    rw [hbt] at hle
    exact top_ne_bot (le_antisymm hle bot_le)

end General

section Bilin

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

theorem bilineq (B : LinearMap.BilinForm K E) (hB : B.IsSymm) (l m r : E) :
    B (l + r) (l + r) - B (m + r) (m + r) =
      2 * B (l + r) (l - m) - B (l - m) (l - m) := by
  have h₁ : B m l = B l m := hB.eq _ _
  have h₂ : B r l = B l r := hB.eq _ _
  have h₃ : B r m = B m r := hB.eq _ _
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, h₁, h₂, h₃]
  ring

theorem eigenUnique (T : Module.End K V) (a b : K) (v : V)
    (hT : ∀ w : V, ∃ n : ℕ, ((T - a • (1 : Module.End K V)) ^ n) w = 0)
    (hv : v ≠ 0) (he : T v = b • v) : b = a := by
  have hpow : ∀ n : ℕ, ((T - a • (1 : Module.End K V)) ^ n) v = (b - a)^n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, he,
        ← sub_smul, smul_smul]
      rw [pow_succ]
  obtain ⟨n, hn⟩ := hT v
  rw [hpow] at hn
  rcases smul_eq_zero.mp hn with hz | hz
  · by_contra hne
    exact (pow_ne_zero n (sub_ne_zero.mpr hne)) hz
  · exact False.elim (hv hz)

end Bilin

end OMA.Aux_mo_358242

namespace OMA.Aux_mo_358242

open OMA.S_mo_358242

theorem actE (u : ℕ →₀ ℚ) : ⁅sl2E, u⁆ = vermaE u := by
  change sl2Act sl2E u = _
  simp [sl2Act, sl2E]

theorem actF (u : ℕ →₀ ℚ) : ⁅sl2F, u⁆ = vermaF u := by
  change sl2Act sl2F u = _
  simp [sl2Act, sl2F]

theorem actH (u : ℕ →₀ ℚ) : ⁅sl2H, u⁆ = vermaH u := by
  change sl2Act sl2H u = _
  simp [sl2Act, sl2H]

theorem proper_not_bot : vermaProperSub ≠ ⊥ := by
  intro h
  have hv : Finsupp.single 1 (1 : ℚ) ∈ vermaProperSub := by
    change Finsupp.single 1 (1 : ℚ) (0 : ℕ) = 0
    simp
  rw [h, LieSubmodule.mem_bot] at hv
  have hh := congrArg (fun u : ℕ →₀ ℚ => u 1) hv
  simp at hh

theorem proper_not_top : vermaProperSub ≠ ⊤ := by
  intro h
  have hv : Finsupp.single 0 (1 : ℚ) ∈ vermaProperSub := by rw [h]; trivial
  change Finsupp.single 0 (1 : ℚ) (0 : ℕ) = 0 at hv
  simp at hv

theorem f_zero (u : ℕ →₀ ℚ) : vermaF u 0 = 0 := by
  have h : (Finsupp.lapply 0).comp vermaF = 0 := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    simp [vermaF, Finsupp.single_eq_of_ne]
  exact congrFun (congrArg DFunLike.coe h) u

theorem f_one (u : ℕ →₀ ℚ) : vermaF u 1 = u 0 := by
  have h : (Finsupp.lapply 1).comp vermaF = (Finsupp.lapply 0) := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    cases k with
    | zero => simp [vermaF]
    | succ k => simp [vermaF, Finsupp.single_eq_of_ne]
  exact congrFun (congrArg DFunLike.coe h) u

theorem noCompl : ¬ ∃ W : LieSubmodule ℚ sl2Q (ℕ →₀ ℚ), IsCompl vermaProperSub W := by
  rintro ⟨W, hW⟩
  have hv : Finsupp.single 0 (1 : ℚ) ∈ vermaProperSub ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨p, hp, w, hw, he⟩ := (LieSubmodule.mem_sup _ _ _).mp hv
  have h0 : p 0 = 0 := hp
  have hw0 : w 0 = 1 := by
    have hh := congrArg (fun u : ℕ →₀ ℚ => u 0) he
    simpa [h0] using hh
  have hfw : vermaF w ∈ W := by
    rw [← actF]
    exact W.lie_mem hw
  have hfp : vermaF w ∈ vermaProperSub := f_zero w
  have hz : vermaF w ∈ vermaProperSub ⊓ W := ⟨hfp, hfw⟩
  rw [hW.inf_eq_bot, LieSubmodule.mem_bot] at hz
  have hh := congrArg (fun u : ℕ →₀ ℚ => u 1) hz
  simp [f_one, hw0] at hh

theorem casimir_zero (u : ℕ →₀ ℚ) : vermaCasimir u = 0 := by
  let C : Module.End ℚ (ℕ →₀ ℚ) :=
    (1 / 2 : ℚ) • vermaH.comp vermaH + vermaH + (2 : ℚ) • vermaF.comp vermaE
  have hC : C = 0 := by
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    cases k with
    | zero => simp [C, vermaH, vermaE, vermaF]
    | succ n =>
      simp only [C, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        Finsupp.lsingle_apply, vermaH, vermaE, vermaF, Finsupp.linearCombination_single,
        one_smul, map_smul, smul_smul, LinearMap.zero_apply]
      rw [← add_smul, ← add_smul]
      convert zero_smul ℚ (Finsupp.single (n+1) (1 : ℚ)) using 2
      push_cast
      ring
  exact congrFun (congrArg DFunLike.coe hC) u

end OMA.Aux_mo_358242

open OMA.S_mo_358242 OMA.Aux_mo_358242 in
theorem OMA.solution : type_of% @OMA.S_mo_358242.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K g V _ _ _ _ _ _ _ _ h hs hf Ω
    have hl := localFinite h hs hf Ω
    have ht := allGen Ω hl
    exact ⟨preserve h Ω, hl, ⟨independent Ω, ht⟩, uniqueGen Ω ht⟩
  · intro K E V _ _ _ _ _ B hB l m r
    have he := bilineq B hB l m r
    refine ⟨he, ?_, ?_⟩
    · constructor <;> intro h
      · rw [h, sub_self] at he
        exact sub_eq_zero.mp he.symm
      · rw [h, sub_self] at he
        exact sub_eq_zero.mp he
    · intro T a v₁ v₂ hT hv₁ hv₂ he₁ he₂
      have h₁ := eigenUnique T a _ v₁ hT hv₁ he₁
      have h₂ := eigenUnique T a _ v₂ hT hv₂ he₂
      have hm := sub_left_inj.mp (h₁.trans h₂.symm)
      rw [hm, sub_self] at he
      exact sub_eq_zero.mp he.symm
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, proper_not_bot, proper_not_top, noCompl, casimir_zero⟩
    · simp
    · simp
    · rw [actE]
      simp [vermaE]
    · rw [actH]
      simp [vermaH]
    · rw [actE]
      simp [vermaE]
    · rw [actH]
      simp only [vermaH, Finsupp.linearCombination_single, one_smul, Nat.cast_one, mul_one]
    · rw [actF]
      simp [vermaF]
