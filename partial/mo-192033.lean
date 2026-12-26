import OMAStatements.S_mo_192033
import Mathlib
-- ID: mo-192033
-- UTC: 2026-12-26T13:43:47Z
-- SHA: 37121b073d6b2192f5bff0ab4d65d3bf9e8345ee
-- Model: GPT-6
-- It remains to construct or rule out a maximal example with trivial group-likes.
open TensorProduct Coalgebra

set_option maxHeartbeats 1200000 in
theorem OMA.partial_1 (H : Type) [NormedRing H] [StarRing H] [CStarRing H]
    [HopfAlgebra ℂ H] [StarModule ℂ H]
    (hs : ∀ x : H, comul (R := ℂ) (star x) = star (comul (R := ℂ) x))
    (hm : ∀ I : StarSubalgebra ℂ H,
        (∀ x ∈ I, comul (R := ℂ) x ∈
          LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) I.subtype.toLinearMap)) →
        I = ⊥ ∨ I = ⊤)
    (hn : ¬ ∃ (G : Type) (_ : Group G), Nonempty (H ≃ₐc[ℂ] MonoidAlgebra ℂ G)) :
    ∀ x : H, IsGroupLikeElem ℂ x → x = 1 := by
  let G := GroupLike ℂ H
  let f : MonoidAlgebra ℂ G →ₐc[ℂ] H := MonoidAlgebra.liftGroupLikeBialgHom
  have hf (g : G) : f (MonoidAlgebra.of ℂ G g) = g.val := by
    simp [f, MonoidAlgebra.liftGroupLikeBialgHom, G]
  let A := (f : MonoidAlgebra ℂ G →ₐ[ℂ] H).range
  have mem (g : G) : g.val ∈ A := ⟨_, hf g⟩
  have closed : ∀ x ∈ A, star x ∈ A := by
    rintro _ ⟨z, rfl⟩
    change star (f z) ∈ A
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      rw [hf]
      have h : comul (R := ℂ) (star g.val) = star g.val ⊗ₜ[ℂ] star g.val := by
        rw [hs, g.2.comul_eq_tmul_self]; rfl
      have e := congrArg (TensorProduct.lid ℂ H) (rTensor_counit_comul (R := ℂ) (star g.val))
      rw [h] at e
      have he : counit (R := ℂ) (star g.val) • star g.val = (1 : ℂ) • star g.val := by
        simpa using e
      exact mem ⟨_, smul_left_injective ℂ (star_ne_zero.mpr g.2.ne_zero) he, h⟩
    | add a b ha hb => rw [map_add, star_add]; exact A.add_mem ha hb
    | smul r a ha => rw [map_smul, star_smul]; exact Submodule.smul_mem A.toSubmodule _ ha
  let I : StarSubalgebra ℂ H := ⟨A, fun {x} hx => closed x hx⟩
  have hi : I = ⊥ ∨ I = ⊤ := by
    apply hm
    rintro _ ⟨z, rfl⟩
    change comul (R := ℂ) (f z) ∈ _
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      rw [hf, g.2.comul_eq_tmul_self]
      exact ⟨g.val ⊗ₜ[ℂ] (⟨g.val, mem g⟩ : I), rfl⟩
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
    | smul r a ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ ha
  rcases hi with h | h
  · intro x hx
    have hx' : x ∈ I := mem ⟨x, hx⟩
    rw [h, StarSubalgebra.mem_bot] at hx'
    obtain ⟨c, rfl⟩ := hx'
    have hc := hx.counit_eq_one
    simp at hc
    simp [hc]
  · exfalso
    apply hn
    refine ⟨G, inferInstance, ⟨(BialgEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩⟩
    · intro a b hab
      have li : LinearIndependent ℂ (GroupLike.val (R := ℂ) (A := H)) := linearIndep_groupLikeVal
      have eq (z : MonoidAlgebra ℂ G) :
          f z = Finsupp.linearCombination ℂ GroupLike.val z.coeff := by
        simp [f, MonoidAlgebra.liftGroupLikeBialgHom, MonoidAlgebra.lift_apply,
          Finsupp.linearCombination_apply, G]
      rw [eq, eq] at hab
      exact MonoidAlgebra.coeff_injective (li hab)
    · intro y
      have hy : y ∈ I := h.symm ▸ StarSubalgebra.mem_top
      exact hy
