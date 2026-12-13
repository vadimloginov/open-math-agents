import OMAStatements.S_mo_360590
import Mathlib

-- Problem: mo-360590
-- Upstream: https://mathoverflow.net/questions/360590
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360590
open DirectSum

def A (i : ℕ) : Ideal (ℤ × ℤ) := if i = 0 then ⊤ else ⊥

lemma memZero (x : ℤ × ℤ) : x ∈ A 0 := by simp [A]

noncomputable instance : GradedRing A where
  one_mem := memZero _
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · subst i
      simpa using (A j).mul_mem_left x hy
    · simp [A, hi] at hx
      simp [hx]
  decompose' x := DirectSum.of (fun i => ↥(A i)) 0 ⟨x, memZero x⟩
  left_inv x := coeAddMonoidHom_of A 0 _
  right_inv := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
              exact map_zero (DirectSum.of (fun i => ↥(A i)) 0)
    | of i x =>
      rw [coeAddMonoidHom_of]
      by_cases h : i = 0
      · subst i
        rfl
      · have hx : x = 0 := Subtype.ext (by simpa [A, h] using x.property)
        subst x
        simp
        exact map_zero (DirectSum.of (fun i => ↥(A i)) 0)
    | add x y hx hy =>
      rw [map_add, ← hx, ← hy]
      simp
      exact map_add (DirectSum.of (fun i => ↥(A i)) 0) ⟨_, memZero (DirectSum.coeAddMonoidHom A x)⟩ ⟨_, memZero (DirectSum.coeAddMonoidHom A y)⟩

end OMA.Aux_mo_360590

open OMA.Aux_mo_360590 CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360590.main) := by
  intro h
  let I : Ideal (ℤ × ℤ) := RingHom.ker (RingHom.snd ℤ ℤ)
  have he : ((1, 0) : ℤ × ℤ) ∈ I := rfl
  have fix (x : ℤ × ℤ) (hx : x ∈ I) : x * (1, 0) = x := by
    change x.2 = 0 at hx
    ext <;> simp [hx]
  have hp : I ≠ ⊤ := by
    intro e
    have h1 : (1 : ℤ × ℤ) ∈ I := e.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ℤ) = 0 from h1)
  have hh : I.IsHomogeneous A := by
    intro i x hx
    rw [DirectSum.decompose_of_mem A (memZero x)]
    by_cases hi : i = 0
    · subst i
      simpa using hx
    · simp [DirectSum.of_eq_of_ne, hi]
  let p : (ℤ × ℤ) →ₗ[ℤ × ℤ] I := (LinearMap.id (R := ℤ × ℤ) (M := ℤ × ℤ)).smulRight ⟨(1,0), he⟩
  let : Module.Projective (ℤ × ℤ) I :=
    Module.Projective.of_split I.subtype p (by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (fix x x.property))
  have hd : HasProjectiveDimensionLE (ModuleCat.of (ℤ × ℤ) I) 0 :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mp
      (@ModuleCat.projective_of_categoryTheory_projective (ℤ × ℤ) _ _ ‹Module.Projective (ℤ × ℤ) I›)
  have hc : Subsingleton I.Cotangent := by
    apply I.cotangent_subsingleton_iff.mpr
    refine le_antisymm Ideal.mul_le_left ?_
    intro x hx
    exact fix x hx ▸ Ideal.mul_mem_mul hx he
  obtain ⟨rs, eq, reg, _⟩ := h _ (Ideal (ℤ × ℤ)) A I hp hh ⟨0, hd⟩
    ⟨Empty, Module.Basis.empty _, fun j => nomatch j⟩
  cases rs with
  | nil =>
    rw [← eq, Ideal.ofList_nil, Ideal.mem_bot] at he
    exact one_ne_zero (congrArg Prod.fst he : (1 : ℤ) = 0)
  | cons r rs =>
    have hr : r ∈ I := by
      rw [← eq, Ideal.ofList_cons]
      exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    change r.2 = 0 at hr
    have hinj := ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp reg).1
    have hz : ((0,1) : ℤ × ℤ) = 0 := hinj (by
      change r * (0,1) = r * 0
      ext <;> simp [hr])
    exact one_ne_zero (congrArg Prod.snd hz : (1 : ℤ) = 0)
