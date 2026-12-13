import OMAStatements.S_mo_283567
import Mathlib

-- Problem: mo-283567
-- Upstream: https://mathoverflow.net/questions/283567
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set


namespace OMA.Aux_mo_283567

open OMA.S_mo_283567
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}

lemma paste (hs : IsClosed S) (p u : Y → X) (hp : Continuous p)
    (hu : Continuous ((p ⁻¹' S).domRestrict u))
    (he : ∀ y, p y ∉ interior S → u y = p y) : Continuous u := by
  have ha := continuousOn_iff_continuous_domRestrict.mpr hu
  have hb : ContinuousOn u (p ⁻¹' (interior S)ᶜ) :=
    hp.continuousOn.congr fun y hy => he y hy
  have hc := ha.union_of_isClosed hb (hs.preimage hp)
    (isOpen_interior.isClosed_compl.preimage hp)
  have cover : p ⁻¹' S ∪ p ⁻¹' (interior S)ᶜ = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases h : p y ∈ interior S
    · exact Or.inl (show p y ∈ S from interior_subset h)
    · exact Or.inr h
  rwa [cover, continuousOn_univ] at hc

noncomputable def liftMap (f : S ≃ₜ S) (x : X) : X :=
  if h : x ∈ S then (f ⟨x,h⟩).val else x

lemma lift_cont (hs : IsClosed S) (f : HomeoRelBoundary S) :
    Continuous (liftMap f.val) := by
  apply paste hs id _ continuous_id
  · have e : (id ⁻¹' S).domRestrict (liftMap f.val) =
        fun x : S => (f.val x).val := by
      funext x
      exact dif_pos x.property
    rw [e]
    exact continuous_subtype_val.comp f.val.continuous
  · intro x hx
    by_cases h : x ∈ S
    · rw [liftMap, dif_pos h, f.property _ ⟨subset_closure h, hx⟩]
      rfl
    · exact dif_neg h

lemma cancel (f : S ≃ₜ S) (x : X) : liftMap f.symm (liftMap f x) = x := by
  by_cases h : x ∈ S
  · rw [show liftMap f x = (f ⟨x,h⟩).val from dif_pos h, liftMap, dif_pos (f ⟨x,h⟩).property, f.symm_apply_apply]
  · simp [liftMap, h]

noncomputable def extend (hs : IsClosed S) (f : HomeoRelBoundary S) : X ≃ₜ X where
  toFun := liftMap f.val
  invFun := liftMap f.val.symm
  left_inv := cancel f.val
  right_inv := cancel f.val.symm
  continuous_toFun := lift_cont hs f
  continuous_invFun := lift_cont hs ⟨f.val.symm, fun x hx =>
    f.val.symm_apply_eq.mpr (f.property x hx).symm⟩

lemma inside (hs : IsClosed S) (f : HomeoRelBoundary S) (x : X) (h : x ∈ S) :
    extend hs f x = (f.val ⟨x,h⟩).val := dif_pos h

lemma outside (hs : IsClosed S) (f : HomeoRelBoundary S) (x : X) (h : x ∉ S) :
    extend hs f x = x := dif_neg h

end OMA.Aux_mo_283567

open OMA.Aux_mo_283567

theorem OMA.solution : type_of% @OMA.S_mo_283567.main := by
  classical
  intro X _ S hs
  refine ⟨extend hs, inside hs, outside hs, ?_, ?_, ?_⟩
  · ext x
    by_cases h : x ∈ S
    · rw [inside hs _ x h]
      rfl
    · exact outside hs _ x h
  · intro f g
    ext x
    rw [Homeomorph.trans_apply]
    by_cases h : x ∈ S
    · rw [inside hs _ x h, inside hs f x h, inside hs g _ (f.val ⟨x,h⟩).property]
      rfl
    · rw [outside hs _ x h, outside hs f x h, outside hs g x h]
  · rintro f g ⟨H, hc, h0, h1, hb⟩
    let U : unitInterval × X → X := fun z =>
      if h : z.2 ∈ S then (H (z.1, ⟨z.2,h⟩)).val else z.2
    refine ⟨U, ?_, ?_, ?_⟩
    · apply paste hs Prod.snd U continuous_snd
      · let A : Set (unitInterval × X) := Prod.snd ⁻¹' S
        let k : A → unitInterval × S := fun z => (z.val.1, ⟨z.val.2,z.property⟩)
        have hk : Continuous k := by unfold k; fun_prop
        have e : A.domRestrict U = fun z => (H (k z)).val := by
          funext z
          exact dif_pos z.property
        rw [show (Prod.snd ⁻¹' S).domRestrict U = _ from e]
        exact continuous_subtype_val.comp (hc.comp hk)
      · intro z hz
        dsimp only [U]
        split
        next h => rw [hb _ _ ⟨subset_closure h, hz⟩]
        next => rfl
    · intro x
      by_cases h : x ∈ S
      · simp [U, h, h0, inside hs f x h]
      · simp [U, h, outside hs f x h]
    · intro x
      by_cases h : x ∈ S
      · simp [U, h, h1, inside hs g x h]
      · simp [U, h, outside hs g x h]
