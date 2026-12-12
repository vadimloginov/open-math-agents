import OMAStatements.S_mo_13427
import Mathlib

-- Problem: mo-13427
-- Upstream: https://mathoverflow.net/questions/13427
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_13427
open OMA.S_mo_13427
variable {A : Type} {L : FreeMonoid A → ℝ}

lemma generate {P : contextSpace L → Prop}
    (gen : ∀ x, P (contextVecMem L x)) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (scale : ∀ (a : ℝ) u, P u → P (a • u)) (u : contextSpace L) : P u := by
  obtain ⟨f, hf⟩ := u
  refine Submodule.span_induction (R := ℝ) (s := Set.range (contextVec L))
    (p := fun g h => P ⟨g, h⟩) ?_ zero ?_ ?_ hf
  · rintro _ ⟨x, rfl⟩
    exact gen x
  · exact fun f g hf hg => add ⟨f, hf⟩ ⟨g, hg⟩
  · exact fun a f hf => scale a ⟨f, hf⟩

lemma onGen {F G : contextSpace L →ₗ[ℝ] contextSpace L}
    (h : ∀ x, F (contextVecMem L x) = G (contextVecMem L x)) : F = G := by
  apply LinearMap.ext
  intro u
  induction u using generate with
  | gen x => exact h x
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | scale a u hu => simp [hu]

noncomputable def shift (L : FreeMonoid A → ℝ) (x : FreeMonoid A) :
    contextSpace L →ₗ[ℝ] contextSpace L where
  toFun v := ⟨fun p => v.val (p.1 * x, p.2), by
    induction v using generate with
    | gen y =>
      have e : (fun p : FreeMonoid A × FreeMonoid A =>
          (contextVecMem L y).val (p.1 * x, p.2)) = contextVec L (x * y) := by
        funext p
        simp [contextVecMem, contextVec, mul_assoc]
      rw [e]
      exact (contextVecMem L _).property
    | zero => exact (contextSpace L).zero_mem
    | add u v hu hv => exact (contextSpace L).add_mem hu hv
    | scale a u hu => exact (contextSpace L).smul_mem a hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma productExists (u : contextSpace L) :
    ∃ F : contextSpace L →ₗ[ℝ] contextSpace L, ∀ y p,
      (F (contextVecMem L y)).val p = u.val (p.1, y * p.2) := by
  induction u using generate with
  | gen x =>
    refine ⟨shift L x, fun y p => ?_⟩
    change L (p.1 * x * y * p.2) = L (p.1 * x * (y * p.2))
    rw [mul_assoc]
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | add u v hu hv =>
    obtain ⟨F, hF⟩ := hu
    obtain ⟨G, hG⟩ := hv
    exact ⟨F + G, fun y p => congrArg₂ (· + ·) (hF y p) (hG y p)⟩
  | scale a u hu =>
    obtain ⟨F, hF⟩ := hu
    exact ⟨a • F, fun y p => congrArg (a • ·) (hF y p)⟩

end OMA.Aux_mo_13427

open OMA.Aux_mo_13427 OMA.S_mo_13427 in
theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  choose F h using (productExists (L := L))
  let m : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L :=
    { toFun := F
      map_add' := by
        intro u v
        apply onGen
        intro y
        apply Subtype.ext
        funext p
        exact (h (u + v) y p).trans (congrArg₂ (· + ·) (h u y p) (h v y p)).symm
      map_smul' := by
        intro a u
        apply onGen
        intro y
        apply Subtype.ext
        funext p
        exact (h (a • u) y p).trans (congrArg (a • ·) (h u y p)).symm }
  have hm : ∀ x y, m (contextVecMem L x) (contextVecMem L y) =
      contextVecMem L (x * y) := by
    intro x y
    apply Subtype.ext
    funext p
    refine (h (contextVecMem L x) y p).trans ?_
    simp [contextVecMem, contextVec, mul_assoc]
  refine ⟨m, ⟨hm, ?_, ?_, ?_⟩, ?_⟩
  · intro u v w
    induction u using generate with
    | gen x =>
      induction v using generate with
      | gen y =>
        induction w using generate with
        | gen z => simp only [hm, mul_assoc]
        | zero => simp
        | add a b ha hb => simp [ha, hb]
        | scale a b hb => simp [hb]
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | scale a b hb => simp [hb]
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | scale a b hb => simp [hb]
  · intro u
    induction u using generate with
    | gen x => simp [hm]
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | scale a b hb => simp [hb]
  · intro u
    induction u using generate with
    | gen x => simp [hm]
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | scale a b hb => simp [hb]
  · intro g hg
    apply LinearMap.ext
    intro u
    induction u using generate with
    | gen x => exact onGen fun y => (hg.1 x y).trans (hm x y).symm
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | scale a b hb => simp [hb]
