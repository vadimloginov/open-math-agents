import OMAStatements.S_mo_29107
import Mathlib
-- ID: mo-29107
-- UTC: 2026-12-22T15:54:29Z
-- SHA: b5de920c07bfa854f79b8778d44f0bd6e84e1680
-- Model: GPT-6

open AlgebraicGeometry CategoryTheory Limits

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 3200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29107.main) := by
  classical
  intro H
  have hp (A B C : Scheme.{_}) (f : A ⟶ B) (g : A ⟶ C) (hf : Etale f) (hg : Etale g) :
      HasPushout f g := by
    let e := (ULiftHomULiftCategory.equiv.{_,_} WalkingSpan).symm
    have h : ∀ ⦃i j⦄ (t : i ⟶ j), Etale ((span f g).map t) := by
      intro i j t
      obtain (a | (a | a)) := t
      · simp only [WidePushoutShape.hom_id]
        infer_instance
      · exact hf
      · exact hg
    have := H _ (e.functor ⋙ span f g) (fun _ _ t => h (e.functor.map t))
    exact hasColimit_of_equivalence_comp (F := span f g) e
  suffices ∀ (R : Type _) [CommRing R] [IsDomain R] [IsLocalRing R] (a : R),
      a ≠ 0 → ¬ IsUnit a → False by
    exact this (PowerSeries (ULift.{_} ℚ)) PowerSeries.X PowerSeries.X_ne_zero
      (by simp [PowerSeries.isUnit_iff_constantCoeff])
  intro R _ _ _ a ha hu
  let S := Spec (CommRingCat.of R)
  -- Fix the universe of S to that of the assumed pushouts.
  have _univ := hp S S S (𝟙 S) (𝟙 S) inferInstance inferInstance
  let U := Spec (CommRingCat.of (Localization.Away a))
  let d : U ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  have : IsOpenImmersion d := IsOpenImmersion.of_isLocalization a
  let z : S := IsLocalRing.closedPoint R
  have hz : ∀ x : U, d x ≠ z := by
    intro x hx
    have hm : a ∈ (d x : PrimeSpectrum R).asIdeal := by
      rw [hx]
      exact (IsLocalRing.mem_maximalIdeal a).mpr hu
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a))
  have hd {T : Scheme.{_}} [IsAffine T] (f g : S ⟶ T) (h : d ≫ f = d ≫ g) : f = g := by
    rw [← cancel_mono T.isoSpec.hom]
    have h' := congrArg (fun k : U ⟶ T => k ≫ T.isoSpec.hom) h
    simp only [Category.assoc] at h'
    rw [← Spec.map_preimage (f ≫ T.isoSpec.hom), ← Spec.map_preimage (g ≫ T.isoSpec.hom)] at h' ⊢
    unfold d at h'
    rw [← Spec.map_comp, ← Spec.map_comp] at h'
    apply congrArg Spec.map
    ext x
    apply IsLocalization.injective (M := Submonoid.powers a) (Localization.Away a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
    exact congrArg (fun k => CommRingCat.Hom.hom k x) (Spec.map_injective h')
  -- Double the closed point by gluing two copies along D(a).
  let D := pushout d d
  let l : S ⟶ D := pushout.inl d d
  let r : S ⟶ D := pushout.inr d d
  have dl : d ≫ l = d ≫ r := pushout.condition
  have ne : l z ≠ r z := by
    intro he
    obtain ⟨k, i, j, x, hi, hj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span d d) (i := WalkingSpan.left)
        (j := WalkingSpan.right) (xi := z) (xj := z)).mp he
    obtain _ | (_ | _) := k
    · have h : i = WidePushoutShape.Hom.init WalkingPair.left := Subsingleton.elim _ _
      subst i
      exact hz x hi
    · change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at j
      cases j
    · change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at i
      cases i
  have compactD : CompactSpace D := by
    apply isCompact_univ_iff.mp
    have eq : (Set.univ : Set D) = Set.range l ∪ Set.range r := by
      refine Set.eq_univ_of_forall (fun x => ?_) |>.symm
      obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span d d) x
      obtain _ | (_ | _) := i
      · left
        refine ⟨d y, ?_⟩
        have h : d ≫ l = colimit.ι (span d d) WalkingSpan.zero :=
          colimit.w (span d d) (WidePushoutShape.Hom.init WalkingPair.left)
        change (d ≫ l) y = x
        rw [h]
        exact hy
      · exact Or.inl ⟨y, hy⟩
      · exact Or.inr ⟨y, hy⟩
    rw [eq]
    exact (isCompact_range l.continuous).union (isCompact_range r.continuous)
  let I := ULift.{_} ℕ
  let A : I → CommRingCat := fun _ => CommRingCat.of R
  let X := Spec (CommRingCat.of (Π i, A i))
  let p : I → (S ⟶ X) := fun i => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (A ·) i))
  have op (i : I) : IsOpenImmersion (p i) := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (A ·) i)))
    rw [← ι_sigmaSpec A i]
    infer_instance
  let f : (∐ fun _ : I => U) ⟶ X := Sigma.desc fun i => d ≫ p i
  let g : (∐ fun _ : I => U) ⟶ S := Sigma.desc fun _ => d
  have localEt : IsZariskiLocalAtSource @Etale.{_} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have hf : Etale f := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (f := fun i : I => d ≫ p i) (fun i => by
    have := op i
    infer_instance)
  have hg : Etale g := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (f := fun _ : I => d) (fun _ => by infer_instance)
  have hc := hp _ _ _ f g hf hg
  let Q := pushout f g
  let q : X ⟶ Q := pushout.inl f g
  let b : S ⟶ Q := pushout.inr f g
  let w : I → (S ⟶ Q) := fun i => p i ≫ q
  have hw (i : I) : d ≫ w i = d ≫ b := by
    have e : f ≫ q = g ≫ b := pushout.condition
    have hi := congrArg (fun k => Sigma.ι (fun _ : I => U) i ≫ k) e
    simpa only [f, g, Sigma.ι_desc_assoc, Category.assoc] using hi
  -- Finitely many affine charts cover the image of X.
  let V := Q.affineCover
  obtain ⟨s, hs⟩ := (isCompact_range q.continuous).elim_finite_subcover
    (fun j => (V.f j).opensRange.1) (fun j => (V.f j).opensRange.2)
    (fun x _ => Set.mem_iUnion.mpr ⟨V.idx x, V.covers x⟩)
  have covers (i : I) : ∃ j : s, Set.range (w i) ⊆ Set.range (V.f j.val) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs (show w i z ∈ Set.range q from ⟨p i z, rfl⟩))
    obtain ⟨hj', hj⟩ := Set.mem_iUnion.mp hj
    refine ⟨⟨j,hj'⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map (w i).continuous).mem_open
      (V.f j).opensRange.2 hj
  choose c hcov using covers
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite c
  let v := V.f (c j).val
  have hi : Set.range (w i) ⊆ Set.range v := by unfold v; rw [← he]; exact hcov i
  have hj : Set.range (w j) ⊆ Set.range v := hcov j
  have same : w i = w j := by
    rw [← IsOpenImmersion.lift_fac v (w i) hi, ← IsOpenImmersion.lift_fac v (w j) hj]
    congr 1
    apply hd
    rw [← cancel_mono v, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, hw, hw]
  -- A map to the doubled scheme distinguishes these two components.
  let t : I → (S ⟶ D) := fun k => if k = i then l else r
  obtain ⟨m, hm⟩ := pointsPi_surjective A D t
  have hm' (k : I) : p k ≫ m = t k := congrFun hm k
  have compat : f ≫ m = g ≫ r := by
    ext k : 1
    simp only [f, g, Sigma.ι_desc_assoc, Category.assoc, hm', t]
    split
    · exact dl
    · rfl
  let a' : Q ⟶ D := pushout.desc m r compat
  have ht (k : I) : w k ≫ a' = t k := by
    rw [show w k = p k ≫ q from rfl, Category.assoc, show q ≫ a' = m from pushout.inl_desc _ _ _, hm']
  apply ne
  have eq := (ht i).symm.trans ((congrArg (fun h => h ≫ a') same).trans (ht j))
  have lr : l = r := by simpa [t, Ne.symm hij] using eq
  rw [lr]
