import OMAStatements.S_mo_249992
import Mathlib

-- ID: mo-249992
-- UTC: 2026-12-25T13:48:25Z
-- SHA: 329030e84ca7f4b7d00a27261c597ff0ed1abf7b
-- Model: GPT-6

open OMA.S_mo_249992 Algebra.TensorProduct
open scoped TensorProduct

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_249992.main := by
  classical
  refine ⟨?_, ?_, fun p l _ h => GaloisField.finrank p h⟩
  · intro K A _ _ _ s M _ c hc
    let l : A →ₐ[K] A ⊗[K] A := includeLeft
    let r : A →ₐ[K] A ⊗[K] A := includeRight
    let t := (Algebra.ofId K A).comp s
    let b := Algebra.TensorProduct.lift t (AlgHom.id K A) (fun _ _ => Commute.all _ _)
    let u := Algebra.TensorProduct.lift (l.comp t) (AlgHom.id K (A ⊗[K] A))
      (fun _ _ => Commute.all _ _)
    have h12 : u.toRingHom.comp (p12 K A) = l.toRingHom.comp b.toRingHom := by
      apply RingHom.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy]
      | tmul x y =>
        simp [p12,u,b,l,includeLeft_apply,lift_tmul,map_tmul]
    have h13 : u.toRingHom.comp (p13 K A) = r.toRingHom.comp b.toRingHom := by
      apply RingHom.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy]
      | tmul x y =>
        have ht : l (t x) = r (t x) := by
          change (algebraMap K A (s x)) ⊗ₜ[K] (1 : A) = (1 : A) ⊗ₜ[K] algebraMap K A (s x)
          exact tmul_one_eq_one_tmul _
        simp [p13,u,b,ht,r,includeRight_apply,lift_tmul,map_tmul]
    have h23 : u.toRingHom.comp (p23 K A) = RingHom.id _ := by
      apply RingHom.ext
      intro z
      simp [p23,u,includeRight_apply,lift_tmul]
    refine ⟨pb b.toRingHom c, ?_⟩
    ext x
    have hh := DFunLike.congr_fun hc (PrimeSpectrum.comap u.toRingHom x)
    change c (PrimeSpectrum.comap (p12 K A) _) + c (PrimeSpectrum.comap (p23 K A) _) =
      c (PrimeSpectrum.comap (p13 K A) _) at hh
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
      ← PrimeSpectrum.comap_comp_apply, h12,h13,h23,PrimeSpectrum.comap_id,
      PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply] at hh
    exact eq_sub_of_add_eq' hh
  · intro K L _ _ _ _ _ hn
    have : Finite L := Module.finite_of_finite K
    have : IsArtinianRing (L ⊗[K] L) := IsArtinianRing.of_finite K _
    constructor
    · constructor
      intro f
      have h := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
      rw [Module.finrank_self] at h
      exact hn.not_ge h
    let l : L →ₐ[K] L ⊗[K] L := includeLeft
    let r : L →ₐ[K] L ⊗[K] L := includeRight
    have card := IsGalois.card_aut_eq_finrank K L
    have ex (x : PrimeSpectrum (L ⊗[K] L)) :
        ∃ σ : Gal(L/K), ∀ a, r a - l (σ a) ∈ x.asIdeal := by
      let D := (L ⊗[K] L) ⧸ x.asIdeal
      let q := Ideal.Quotient.mkₐ K x.asIdeal
      let f : Gal(L/K) → (L →ₐ[K] D) := fun σ => (q.comp l).comp σ.toAlgHom
      have hi : Function.Injective f := by
        intro σ τ h
        ext a
        exact (q.comp l).injective (DFunLike.congr_fun h a)
      let : Fintype (L →ₐ[K] D) := Fintype.ofFinite _
      have hs : Function.Bijective f := by
        apply (Fintype.bijective_iff_injective_and_card f).2
        refine ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card]
        exact card_algHom_le_finrank K L D
      obtain ⟨σ,hσ⟩ := hs.2 (q.comp r)
      refine ⟨σ, fun a => Ideal.Quotient.eq.mp ?_⟩
      exact (DFunLike.congr_fun hσ a).symm
    choose g hg using ex
    have he : Nonempty (Multiplicative (ZMod (Module.finrank K L)) ≃* Gal(L/K)) := by
      rw [← card]
      exact ⟨zmodCyclicMulEquiv inferInstance⟩
    let e := Classical.choice he
    let c : LocallyConstant (PrimeSpectrum (L ⊗[K] L)) (ZMod (Module.finrank K L)) :=
      ⟨fun x => (e.symm (g x)).toAdd, IsLocallyConstant.of_discrete _⟩
    refine ⟨c, ?_, ?_⟩
    · ext x
      let i := PrimeSpectrum.comap (p12 K L) x
      let j := PrimeSpectrum.comap (p23 K L) x
      let k := PrimeSpectrum.comap (p13 K L) x
      have h : g i * g j = g k := by
        ext a
        have h1 : p12 K L (r (g j a) - l (g i (g j a))) ∈ x.asIdeal := hg i _
        have h2 : p23 K L (r a - l (g j a)) ∈ x.asIdeal := hg j _
        have h3 : p13 K L (r a - l (g k a)) ∈ x.asIdeal := hg k _
        simp [p12,p23,p13,r,l,includeRight_apply,includeLeft_apply,map_tmul] at h1 h2 h3
        let f := (Ideal.Quotient.mkₐ K x.asIdeal).comp
          (includeLeft : L →ₐ[K] L ⊗[K] (L ⊗[K] L))
        apply f.injective
        apply Ideal.Quotient.eq.mpr
        rw [TensorProduct.tmul_sub] at h2
        have hh := x.asIdeal.sub_mem h3 (x.asIdeal.add_mem h2 h1)
        rw [sub_add_sub_cancel, sub_sub_sub_cancel_left] at hh
        exact hh
      change (e.symm (g i)).toAdd + (e.symm (g j)).toAdd = (e.symm (g k)).toAdd
      rw [← h,map_mul]
      rfl
    · rintro ⟨b,hb⟩
      have : Nontrivial (ZMod (Module.finrank K L)) := ZMod.nontrivial_iff.mpr hn.ne'
      let σ := e (Multiplicative.ofAdd 1)
      let w := Algebra.TensorProduct.lift (AlgHom.id K L) σ.toAlgHom (fun _ _ => Commute.all _ _)
      let o : PrimeSpectrum L := ⟨⊥, inferInstance⟩
      let x := PrimeSpectrum.comap w.toRingHom o
      have hx : g x = σ := by
        ext a
        have ha : w (r a - l (g x a)) = 0 := hg x a
        rw [map_sub] at ha
        simpa [r,l,w,includeLeft_apply,includeRight_apply] using (sub_eq_zero.mp ha).symm
      have H := DFunLike.congr_fun hb x
      change (e.symm (g x)).toAdd = b (PrimeSpectrum.comap r.toRingHom x) -
        b (PrimeSpectrum.comap l.toRingHom x) at H
      rw [hx,e.symm_apply_apply,
        Subsingleton.elim (PrimeSpectrum.comap r.toRingHom x) (PrimeSpectrum.comap l.toRingHom x),
        sub_self] at H
      exact one_ne_zero H

