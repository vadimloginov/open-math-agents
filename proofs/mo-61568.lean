import OMAStatements.S_mo_61568
import Mathlib

-- Problem: mo-61568
-- Upstream: https://mathoverflow.net/questions/61568
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_61568

noncomputable def rho : Representation ℂ ℂˣ ℂ where
  toFun g := (g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

theorem simple : rho.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h =>
    (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top S := by
    rcases eq_bot_or_eq_top S.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

theorem action (k : ℕ) (g : ℂˣ) (v : TensorPower ℂ k ℂ) :
    OMA.S_mo_61568.tensorPowerAction rho k g v = (g : ℂ)^k • v := by
  unfold OMA.S_mo_61568.tensorPowerAction
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm ((g : ℂ)^k)]
    congr 1
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using!
      (PiTensorProduct.tprod ℂ (s := fun _ : Fin k => ℂ)).map_smul_univ
        (fun _ => (g : ℂ)) x
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

end OMA.Aux_mo_61568

open OMA.Aux_mo_61568

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61568.main) := by
  intro h
  obtain ⟨k, hk, v, f, hf, hv, _⟩ := h ℂˣ ℂ rho simple
  have he := congrArg f (hv (Units.mk0 (2 : ℂ) (by norm_num)))
  rw [action, map_smul, hf, smul_eq_mul, mul_one, Units.val_mk0] at he
  have hn : (2 : ℝ)^k = 1 := by exact_mod_cast he
  exact (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : k ≠ 0)).ne' hn
