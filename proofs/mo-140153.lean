import OMAStatements.S_mo_140153
import Mathlib

-- Problem: mo-140153
-- Upstream: https://mathoverflow.net/questions/140153
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits DerivedCategory OMA.S_mo_140153

namespace OMA.Aux_mo_140153

variable {C : Type*} [Category C] [Abelian C] {H : ℤ → C}
variable {A B X Y Z : C}

lemma post (f : A ⟶ B) (g : B ⟶ X) (m : X ⟶ Y) [Mono m]
    (w : f ≫ g = 0) (v : f ≫ g ≫ m = 0) :
    (ShortComplex.mk f g w).Exact ↔ (ShortComplex.mk f (g ≫ m) v).Exact := by
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f (g ≫ m) v :=
    ShortComplex.homMk (𝟙 A) (𝟙 B) m (by simp) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono m)
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ

lemma precomp (p : X ⟶ Y) (e : A ⟶ kernel p) [Epi e]
    (v : (e ≫ kernel.ι p) ≫ p = 0) :
    (ShortComplex.mk (e ≫ kernel.ι p) p v).Exact := by
  let φ : ShortComplex.mk (e ≫ kernel.ι p) p v ⟶ ShortComplex.kernelSequence p :=
    ShortComplex.homMk e (𝟙 X) (𝟙 Y) (by simp [ShortComplex.kernelSequence])
      (by simp [ShortComplex.kernelSequence])
  have : Epi φ.τ₁ := inferInstanceAs (Epi e)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 X))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 Y))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (ShortComplex.kernelSequence_exact p)

lemma compute (S : ShortComplex C) (i : Z ⟶ S.X₂) [mi : Mono i] (p : Z ⟶ Y) [Epi p]
    (e : S.X₁ ⟶ kernel p) [ee : Epi e] (hf : S.f = e ≫ kernel.ι p ≫ i)
    (w : i ≫ S.g = 0) (h : (ShortComplex.mk i S.g w).Exact) :
    Nonempty (S.homology ≅ Y) := by
  have : Mono (ShortComplex.mk i S.g w).f := inferInstanceAs (Mono i)
  let l : IsLimit (KernelFork.ofι i w) := h.fIsKernel
  have eq : l.lift (KernelFork.ofι _ S.zero) = e ≫ kernel.ι p := by
    apply (cancel_mono i).mp
    rw [Category.assoc, ← hf]
    exact Fork.IsLimit.lift_ι l
  have v : l.lift (KernelFork.ofι _ S.zero) ≫ p = 0 := by rw [eq]; simp
  let d : S.LeftHomologyData := ⟨Z, Y, i, p, w, l, v, by
    have a : (ShortComplex.mk (l.lift (KernelFork.ofι _ S.zero)) p v).Exact := by
      generalize_proofs hv
      simp only [eq]
      apply precomp
    have : Epi (ShortComplex.mk (l.lift (KernelFork.ofι _ S.zero)) p v).g :=
      inferInstanceAs (Epi p)
    exact a.gIsCokernel⟩
  exact ⟨d.homologyIso⟩

lemma diff (D : Recipe H) (i : ℤ) :
    D.splice.d i (i+1) = D.delta i :=
  CochainComplex.of_d D.T D.delta i

lemma result (D : Recipe H) (j : ℤ) : Nonempty (D.splice.homology j ≅ H j) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1, by omega⟩
  let S := D.splice.sc' i (i+1) (i+1+1)
  have : Mono (D.inc (i+1+1)) := (D.short _).mono_f
  have : Epi (D.p (i+1)) := D.epi _
  have g : S.g = D.delta (i+1) := diff D _
  have w : D.inc (i+1) ≫ S.g = 0 := by
    rw [g]
    change D.inc (i+1) ≫ D.delta (i+1) = 0
    rw [Recipe.delta, ← Category.assoc, D.zero, zero_comp]
  have h : (ShortComplex.mk (D.inc (i+1)) S.g w).Exact := by
    simp only [g, Recipe.delta]
    exact (post (D.inc (i+1)) (D.pr (i+1)) (kernel.ι _ ≫ D.inc (i+1+1)) (D.zero _) _).mp (D.short _).exact
  obtain ⟨e⟩ := compute (mi := (D.short (i+1)).mono_f) (ee := (D.short i).epi_g) S (D.inc (i+1)) (D.p (i+1)) (D.pr i) (diff D i) w h
  exact ⟨D.splice.homologyIsoSc' i (i+1) (i+1+1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl) ≪≫ e⟩

lemma build (K : CochainComplex C ℤ) (h : ∀ i, Nonempty (K.homology i ≅ H i)) :
    ∃ D : Recipe H, D.splice = K := by
  let e := fun i => (h i).some
  let p := fun i => K.homologyπ i ≫ (e i).hom
  have v (i : ℤ) : K.toCycles i (i+1) ≫ p (i+1) = 0 := by
    unfold p
    rw [← Category.assoc, K.toCycles_comp_homologyπ, zero_comp]
  let q := fun i => kernel.lift (p (i+1)) (K.toCycles i (i+1)) (v i)
  have d (i : ℤ) : q i ≫ kernel.ι (p (i+1)) ≫ K.iCycles (i+1) = K.d i (i+1) := by
    rw [← Category.assoc, kernel.lift_ι, K.toCycles_i]
  have z (i : ℤ) : K.iCycles i ≫ q i = 0 := by
    apply (cancel_mono (kernel.ι (p (i+1)) ≫ K.iCycles (i+1))).mp
    rw [Category.assoc, d, K.iCycles_d, zero_comp]
  have s (i : ℤ) : (ShortComplex.mk (K.iCycles i) (q i) (z i)).ShortExact := by
    have a := (post _ _ _ (K.toCycles_comp_homologyπ i (i+1)) (v i)).mp
      (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i (i+1)
        (ComplexShape.prev_eq' _ rfl)))
    have b : Epi (q i) := a.epi_kernelLift
    refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (K.iCycles i))) b
    apply (post _ _ (kernel.ι (p (i+1)) ≫ K.iCycles (i+1)) (z i)
      (by rw [d, K.iCycles_d])).mpr
    simp only [d]
    exact ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i (i+1)
      (ComplexShape.next_eq' _ rfl))
  let D : Recipe H := ⟨fun i => K.cycles i, p, fun i => by unfold p; infer_instance,
    K.X, fun i => K.iCycles i, q, z, s⟩
  refine ⟨D, HomologicalComplex.ext rfl ?_⟩
  intro i j hij
  change i+1 = j at hij
  subst j
  exact (Category.comp_id (D.splice.d i (i+1))).trans ((diff D i).trans
    ((d i).trans (Category.id_comp (K.d i (i+1))).symm))

end OMA.Aux_mo_140153

open OMA.Aux_mo_140153

theorem OMA.solution : type_of% @OMA.S_mo_140153.main := by
  intro C _ _ _ H
  refine ⟨fun K => ⟨build K, ?_⟩, ?_, ?_⟩
  · rintro ⟨D, rfl⟩
    exact result D
  · intro X
    constructor
    · intro h
      let K := Q.objPreimage X
      let e : Q.obj K ≅ X := Q.objObjPreimageIso X
      obtain ⟨D, hD⟩ := build (H := H) K (fun i =>
        ⟨((homologyFunctorFactors C i).app K).symm ≪≫
          (homologyFunctor C i).mapIso e ≪≫ (h i).some⟩)
      exact ⟨D, by rw [hD]; exact ⟨e⟩⟩
    · rintro ⟨D, ⟨e⟩⟩ i
      exact ⟨(homologyFunctor C i).mapIso e.symm ≪≫
        (homologyFunctorFactors C i).app D.splice ≪≫ (result D i).some⟩
  · intro D E
    constructor
    · rintro ⟨e⟩
      obtain ⟨K, a, ha, b, hb⟩ := right_fac e.hom
      have eq : Q.map b = Q.map a ≫ e.hom := by rw [hb, IsIso.hom_inv_id_assoc]
      have ib : IsIso (Q.map b) := by rw [eq]; infer_instance
      have qa := (isIso_Q_map_iff_quasiIso C a).mp ha
      have qb := (isIso_Q_map_iff_quasiIso C b).mp ib
      obtain ⟨F, rfl⟩ := build (H := H) K (fun i =>
        ⟨asIso (HomologicalComplex.homologyMap a i) ≪≫ (result D i).some⟩)
      exact ⟨F, a, b, qa, qb⟩
    · rintro ⟨F, a, b, ha, hb⟩
      exact ⟨(asIso (Q.map a)).symm ≪≫ asIso (Q.map b)⟩
