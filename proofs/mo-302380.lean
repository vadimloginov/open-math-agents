import OMAStatements.S_mo_302380
import Mathlib

-- Problem: mo-302380
-- Upstream: https://mathoverflow.net/questions/302380
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.key (I : Type) (j : ℂ → I) (hj : Function.Injective j) (H : Type)
    (coeffs : H → (ℕ → ℂ)) (hc : Function.Injective coeffs) :
    ¬ ∃ f : H → OMA.S_mo_302380.Dual I, Function.Surjective f := by
  rintro ⟨f, hf⟩
  have h1 := Cardinal.mk_le_of_surjective hf
  have h2 : Cardinal.mk (OMA.S_mo_302380.Dual I) = Cardinal.mk (I → ℂ) :=
    Cardinal.mk_congr (Finsupp.llift ℂ ℂ ℂ I).toEquiv.symm
  have h3 := Cardinal.mk_le_of_injective hc
  have h4 := Cardinal.mk_le_of_injective hj
  have h5 : Cardinal.mk (ℕ → ℂ) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_complex, Cardinal.mk_nat,
      Cardinal.continuum_power_aleph0]
  rw [Cardinal.mk_complex] at h4
  have h6 : Cardinal.mk (I → ℂ) = Cardinal.continuum ^ Cardinal.mk I := by
    rw [← Cardinal.power_def, Cardinal.mk_complex]
  have h7 : (2 : Cardinal) ^ Cardinal.mk I ≤ Cardinal.continuum ^ Cardinal.mk I :=
    Cardinal.power_le_power_right (le_of_lt (Cardinal.nat_lt_continuum 2))
  have h8 := Cardinal.cantor (Cardinal.mk I)
  have : Cardinal.mk (I → ℂ) ≤ Cardinal.mk I := by
    calc _ ≤ Cardinal.mk H := h2 ▸ h1
      _ ≤ _ := h3.trans h5.le
      _ ≤ _ := h4
  rw [h6] at this
  exact absurd (h8.trans_le (h7.trans this)) (lt_irrefl _)

theorem OMA.solution : type_of% @OMA.S_mo_302380.main := by
  refine ⟨fun I j hj => ⟨?_, ?_, fun H c hc => OMA.key I j hj H c hc⟩, ?_, ?_, ?_, ?_⟩
  · exact OMA.key I j hj ℂ (fun z _ => z) (fun a b h => congrFun h 0)
  · exact OMA.key I j hj _ (fun x : OMA.S_mo_302380.Fock => (x : ℕ → ℂ))
      (fun a b h => lp.ext h)
  · intro m n; unfold OMA.S_mo_302380.fieldEntry; rw [add_comm]
  · simp [OMA.S_mo_302380.fieldEntry]
  · simp [OMA.S_mo_302380.fieldEntry]
  · intro C
    refine ⟨⌈C⌉₊ ^ 2 + 1, ⌈C⌉₊ ^ 2, ?_⟩
    simp only [OMA.S_mo_302380.fieldEntry, if_true]
    have hk : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have : (⌈C⌉₊ : ℝ) < Real.sqrt (((⌈C⌉₊ ^ 2 : ℕ) : ℝ) + 1) := by
      rw [Real.lt_sqrt (by positivity)]; push_cast; linarith
    have hn : ¬ (⌈C⌉₊ ^ 2 = ⌈C⌉₊ ^ 2 + 1 + 1) := by omega
    rw [if_neg hn]; linarith
