import OMAStatements.S_mo_361245
import Mathlib

-- Problem: mo-361245
-- Upstream: https://mathoverflow.net/questions/361245
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_361245
open CategoryTheory HomologicalComplex OMA.S_mo_361245
universe u
variable {k : Type u} [Field k]

lemma cyc {S T : ShortComplex (ModuleCat.{u} k)} (f : S ⟶ T)
    (s : T.X₂ ⟶ S.X₂) (hr : s ≫ f.τ₂ = 𝟙 _)
    (hl : ∀ x : S.X₂, S.g x = 0 → s (f.τ₂ x) = x)
    (hc : ∀ y : T.X₂, T.g y = 0 → S.g (s y) = 0) :
    IsIso (ShortComplex.cyclesMap f) := by
  have hz : T.iCycles ≫ s ≫ S.g = 0 := by
    ext x
    exact hc _ (ConcreteCategory.congr_hom T.iCycles_g x)
  let t := S.liftCycles (T.iCycles ≫ s) (by rw [Category.assoc, hz])
  have ht : t ≫ S.iCycles = T.iCycles ≫ s := S.liftCycles_i _ _
  refine ⟨t, ?_, ?_⟩
  · rw [← cancel_mono S.iCycles, Category.assoc, ht, ← Category.assoc,
      ShortComplex.cyclesMap_i, Category.id_comp]
    ext x
    exact hl _ (ConcreteCategory.congr_hom S.iCycles_g x)
  · rw [← cancel_mono T.iCycles, Category.assoc, ShortComplex.cyclesMap_i,
      ← Category.assoc, ht, Category.assoc, hr, Category.comp_id, Category.id_comp]

lemma fin (M : ℕ → ModuleCat.{u} k) (N : ℕ) (hf : ∀ i, Module.Finite k (M i))
    (hz : ∀ i, N < i → Subsingleton (M i)) :
    Module.Finite k (DirectSum ℕ (fun i => (M i : Type u))) := by
  let F := LinearMap.pi (fun i : Fin (N+1) =>
    DirectSum.component k ℕ (fun j => (M j : Type u)) i.val)
  have : ∀ i : Fin (N+1), Module.Finite k (M i.val) := fun i => hf _
  apply Module.Finite.of_injective F
  intro x y h
  apply DFinsupp.ext
  intro i
  by_cases hi : i < N+1
  · exact congrFun h ⟨i,hi⟩
  · exact (hz i (by omega)).elim _ _

lemma descend (A : CDGA k) (C : CochainComplex (ModuleCat.{u} k) ℕ)
    (f : A.toComplex ⟶ C)
    (p : ∀ i, A.toComplex.X i →ₗ[k] C.X i)
    (hp : ∀ i x, f.f i x = p i x)
    (sur : ∀ i, Function.Surjective (p i))
    (m : ∀ i j, C.X i →ₗ[k] C.X j →ₗ[k] C.X (i+j))
    (hm : ∀ i j x y, p (i+j) (A.mul i j x y) = m i j (p i x) (p j y)) :
    ∃ B : CDGA k, ∃ g : CDGAHom A B, B.toComplex = C ∧
      (∀ i, Function.Surjective (g.toHom.f i)) ∧ (QuasiIso f → QuasiIso g.toHom) := by
  have hd (i) (x : A.toComplex.X i) :
      p (i+1) (A.toComplex.d i (i+1) x) = C.d i (i+1) (p i x) := by
    simp only [← hp]
    exact (ConcreteCategory.congr_hom (f.comm i (i+1)) x).symm
  have fs : ∀ i, Function.Surjective (f.f i) := by
    intro i y
    obtain ⟨x,hx⟩ := sur i y
    exact ⟨x,(hp i x).trans hx⟩
  refine ⟨⟨C,m,p 0 A.one,?_,?_,?_,?_,?_⟩, ⟨f, hp _ _, ?_⟩, rfl, fs, id⟩
  · intro i a
    obtain ⟨x,rfl⟩ := sur i a
    simpa only [DirectSum.lmap_of, hm] using congrArg (DirectSum.lmap p) (A.one_mul i x)
  · intro i a
    obtain ⟨x,rfl⟩ := sur i a
    rw [← hm, A.mul_one]
    rfl
  · intro i j l a b c
    obtain ⟨x,rfl⟩ := sur i a
    obtain ⟨y,rfl⟩ := sur j b
    obtain ⟨z,rfl⟩ := sur l c
    simpa only [DirectSum.lmap_of, hm] using congrArg (DirectSum.lmap p) (A.mul_assoc i j l x y z)
  · intro i j a b
    obtain ⟨x,rfl⟩ := sur i a
    obtain ⟨y,rfl⟩ := sur j b
    simpa only [map_smul, DirectSum.lmap_of, hm] using congrArg (DirectSum.lmap p) (A.mul_comm i j x y)
  · intro i j a b
    obtain ⟨x,rfl⟩ := sur i a
    obtain ⟨y,rfl⟩ := sur j b
    simpa only [map_add, map_smul, DirectSum.lmap_of, hm, hd] using
      congrArg (DirectSum.lmap p) (A.d_mul i j x y)
  · intro i j x y
    change f.f (i+j) (A.mul i j x y) = m i j (f.f i x) (f.f j y)
    simp only [hp, hm]

lemma product (A : CDGA k) (N : ℕ)
    (conn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (M : ℕ → ModuleCat.{u} k)
    (p : ∀ i, A.toComplex.X i →ₗ[k] M i)
    (s : ∀ i, M i →ₗ[k] A.toComplex.X i)
    (r : ∀ i x, p i (s i x) = x)
    (l : ∀ i, i < N → ∀ x, s i (p i x) = x)
    (z : ∀ i, N < i → Subsingleton (M i))
    (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j) :
    p (i+j) (A.mul i j x y) =
      p (i+j) (A.mul i j (s i (p i x)) (s j (p j y))) := by
  have h (a b : ℕ) (u : A.toComplex.X a) (v : A.toComplex.X b) :
      p (a+b) (A.mul a b u v) = p (a+b) (A.mul a b (s a (p a u)) v) := by
    by_cases ha : a < N
    · rw [l a ha]
    by_cases hb : b = 0
    · subst b
      obtain ⟨c,rfl⟩ := conn v
      simp only [map_smul, A.mul_one, Nat.add_zero, r]
    exact (z _ (by omega)).elim _ _
  rw [h i j x y]
  apply DirectSum.of_injective (β := fun a => (M a : Type u)) (i+j)
  have hc := fun a b u v => congrArg (DirectSum.lmap p) (A.mul_comm a b u v)
  simp only [map_smul, DirectSum.lmap_of] at hc
  rw [hc, hc i j _ (s j _), h j i y]

lemma quasi {A C : CochainComplex (ModuleCat.{u} k) ℕ} (f : A ⟶ C)
    (N : ℕ) (s : ∀ i, C.X i ⟶ A.X i)
    (r : ∀ i, s i ≫ f.f i = 𝟙 _)
    (l : ∀ i, i ≤ N → ∀ x : A.X i, A.d i (i+1) x = 0 → s i (f.f i x) = x)
    (c : ∀ i, i ≤ N → ∀ y : C.X i, C.d i (i+1) y = 0 → A.d i (i+1) (s i y) = 0)
    (z : ∀ i, N < i → Subsingleton (C.X i))
    (ha : ∀ i, N < i → Subsingleton (A.homology i)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  by_cases hi : i ≤ N
  · have L := l i hi
    have H := c i hi
    rw [← CochainComplex.next ℕ i] at L H
    apply ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi
    · exact cyc ((shortComplexFunctor _ _ i).map f) (s i) (r i) L H
    · change Epi (f.f ((ComplexShape.up ℕ).prev i))
      exact epi_of_epi_fac (r _)
  · have h := lt_of_not_ge hi
    apply Limits.IsZero.isIso
    · exact ModuleCat.isZero_iff_subsingleton.mpr (ha i h)
    · apply (ShortComplex.exact_iff_isZero_homology _).mp
      exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.mpr (z i h))

lemma build (A : CDGA k) (N : ℕ)
    (conn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (hf : ∀ i, Module.Finite k (A.toComplex.X i))
    (ha : ∀ i, N < i → Subsingleton (A.toComplex.homology i))
    (M : ℕ → ModuleCat.{u} k)
    (p : ∀ i, A.toComplex.X i →ₗ[k] M i)
    (s : ∀ i, M i →ₗ[k] A.toComplex.X i)
    (r : ∀ i x, p i (s i x) = x)
    (l : ∀ i, i < N → ∀ x, s i (p i x) = x)
    (lc : ∀ i, i ≤ N → ∀ x, A.toComplex.d i (i+1) x = 0 → s i (p i x) = x)
    (top : ∀ y, A.toComplex.d N (N+1) (s N y) = 0)
    (z : ∀ i, N < i → Subsingleton (M i)) :
    ∃ (B : CDGA k) (φ : CDGAHom A B),
        (∀ n : ℕ, N < n → Subsingleton (B.toComplex.X n)) ∧
        Module.Finite k (DirectSum ℕ (fun n => (B.toComplex.X n : Type u))) ∧
        (∀ n : ℕ, Function.Surjective (φ.toHom.f n)) ∧ QuasiIso φ.toHom := by
  let d := fun i => A.toComplex.d i (i+1)
  let D : ∀ i, M i ⟶ M (i+1) := fun i =>
    ModuleCat.ofHom ((p (i+1)).comp ((d i).hom.comp (s i)))
  have sur (i) : Function.Surjective (p i) := fun y => ⟨s i y,r i y⟩
  have comm (i) (x : A.toComplex.X i) : D i (p i x) = p (i+1) (d i x) := by
    by_cases h : i < N
    · change p _ (d i (s i (p i x))) = _
      rw [l i h]
    exact (z _ (by omega)).elim _ _
  have sq (i) : D i ≫ D (i+1) = 0 := by
    ext y
    obtain ⟨x,rfl⟩ := sur i y
    change D (i+1) (D i (p i x)) = 0
    have e : d (i+1) (d i x) = 0 :=
      ConcreteCategory.congr_hom (A.toComplex.d_comp_d i (i+1) (i+1+1)) x
    rw [comm, comm, e, map_zero]
  let C := CochainComplex.of M D sq
  have ed (i) : C.d i (i+1) = D i := CochainComplex.of_d M D i
  let f : A.toComplex ⟶ C := CochainComplex.ofHom (fun i => ModuleCat.ofHom (p i)) (by
    intro i
    rw [ed]
    ext x
    exact comm i x)
  let m := fun i j => ((A.mul i j).compl₁₂ (s i) (s j)).compr₂ (p (i+j))
  obtain ⟨B,g,e,hs,hq⟩ := descend A C f p (fun _ _ => rfl) sur m
    (product A N conn M p s r l z)
  refine ⟨B,g,?_,?_,hs,hq ?_⟩
  · rw [e]
    exact z
  · rw [e]
    exact fin M N (fun i => Module.Finite.of_surjective (p i) (sur i)) z
  refine quasi f N (fun i => ModuleCat.ofHom (s i)) ?_ lc ?_ z ha
  · intro i
    ext x
    exact r i x
  · intro i hi y hy
    rcases hi.eq_or_lt with h|h
    · subst i
      exact top y
    rw [ed] at hy
    change d i (s i y) = 0
    have he : d (i+1) (d i (s i y)) = 0 :=
      ConcreteCategory.congr_hom (A.toComplex.d_comp_d i (i+1) (i+1+1)) _
    rw [← lc (i+1) h _ he]
    change p (i+1) (d i (s i y)) = 0 at hy
    rw [hy, map_zero]

end OMA.Aux_mo_361245

theorem OMA.solution : type_of% @OMA.S_mo_361245.main := by
  intro k inst N A conn hf ha
  let V : ∀ i, Submodule k (A.toComplex.X i) := fun i =>
    if i < N then ⊤ else if i = N then LinearMap.ker (A.toComplex.d i (i+1)).hom else ⊥
  choose p hp using fun i => (V i).subtype.exists_leftInverse_of_injective (V i).ker_subtype
  have r (i) (x : V i) : p i x.val = x := LinearMap.congr_fun (hp i) x
  have fix (i) (x : A.toComplex.X i) (hx : x ∈ V i) : (p i x).val = x :=
    congrArg Subtype.val (r i ⟨x,hx⟩)
  refine OMA.Aux_mo_361245.build A N conn hf ha (fun i => ModuleCat.of k (V i))
    p (fun i => (V i).subtype) r ?_ ?_ ?_ ?_
  · intro i hi x
    exact fix i x (by simp [V,hi])
  · intro i hi x hx
    apply fix
    rcases hi.eq_or_lt with h|h
    · subst i
      simpa only [V, lt_self_iff_false, if_false, if_true, LinearMap.mem_ker] using hx
    · simp [V,h]
  · intro y
    have h : y.val ∈ V N := y.property
    simp only [V, lt_self_iff_false, if_false, if_true, LinearMap.mem_ker] at h
    exact h
  · intro i hi
    change Subsingleton ↥(V i)
    simp only [V, if_neg (not_lt.mpr hi.le), if_neg hi.ne']
    infer_instance
