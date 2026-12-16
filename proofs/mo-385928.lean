import OMAStatements.S_mo_385928
import Mathlib

-- Problem: mo-385928
-- Upstream: https://mathoverflow.net/questions/385928
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P385928
open scoped TensorProduct
open OMA.S_mo_385928

noncomputable def spl (k R : Type) [CommRing k] [CommRing R] [Algebra k R] :
    R ⊗[k] (k × k) ≃ₐ[k] R × R :=
  (Algebra.TensorProduct.prodRight k k R k k).trans
    (AlgEquiv.prodCongr (Algebra.TensorProduct.rid k k R) (Algebra.TensorProduct.rid k k R))

theorem spl_tmul (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (r : R) (c : k × k) :
    spl k R (r ⊗ₜ c) = (c.1 • r, c.2 • r) := by
  obtain ⟨c, d⟩ := c
  change Prod.map (Algebra.TensorProduct.rid k k R) (Algebra.TensorProduct.rid k k R)
    (Algebra.TensorProduct.prodRight k k R k k (r ⊗ₜ (c, d))) = _
  rw [Algebra.TensorProduct.prodRight_tmul]
  simp

theorem spl_nat (k B R : Type) [CommRing k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
    (f : B →ₐ[k] R) (z : B ⊗[k] (k × k)) :
    spl k R (Algebra.TensorProduct.map f (AlgHom.id k (k × k)) z)
      = (f (spl k B z).1, f (spl k B z).2) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero]; rfl
  | tmul r c => simp [spl_tmul]
  | add a b ha hb => simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

noncomputable def io (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    A →ₐ[k] (A ⊗[k] A) ⊗[k] (k × k) :=
  (spl k (A ⊗[k] A)).symm.toAlgHom.comp
    (AlgHom.prod Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight)

theorem spl_io (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (a : A) :
    spl k (A ⊗[k] A) (io k A a) = (a ⊗ₜ 1, 1 ⊗ₜ a) := by
  simp [io]

theorem rep (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    Represents k A (k × k) (A ⊗[k] A) (io k A) := by
  intro R _ _
  constructor
  · intro f g h
    have h' : ∀ a : A, (f (a ⊗ₜ 1), f (1 ⊗ₜ a)) = (g (a ⊗ₜ 1), g (1 ⊗ₜ a)) := by
      intro a
      have := congrArg (spl k R) (DFunLike.congr_fun h a)
      simpa only [AlgHom.comp_apply, spl_nat, spl_io] using this
    apply Algebra.TensorProduct.ext
    · ext a; exact congrArg Prod.fst (h' a)
    · ext a; exact congrArg Prod.snd (h' a)
  · intro g
    refine ⟨Algebra.TensorProduct.lift
      ((AlgHom.fst k R R).comp ((spl k R).toAlgHom.comp g))
      ((AlgHom.snd k R R).comp ((spl k R).toAlgHom.comp g)) (fun _ _ => Commute.all _ _), ?_⟩
    apply AlgHom.ext
    intro a
    apply (spl k R).injective
    simp only [AlgHom.comp_apply, spl_nat, spl_io]
    simp

theorem sub_tensor (A M N : Type) [CommRing A] [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module A N] (h : Subsingleton N) : ∀ z : M ⊗[A] N, z = 0 := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul r c => rw [Subsingleton.elim c 0, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

theorem key (k A : Type) [CommRing k] [CommRing A] [Algebra k A] [Algebra.FinitePresentation k A]
    (hd : ∀ D : Derivation k A A, D = 0)
    (F : A →ₐ[k] TrivSqZeroExt (A ⊗[k] A) (A ⊗[k] A))
    (hF : ∀ a, (F a).fst = a ⊗ₜ 1) (a : A) (ha : (F a).snd ≠ 0)
    (H : type_of% @OMA.S_mo_385928.main) : False := by
  obtain ⟨e⟩ := H k A (k × k) (A ⊗[k] A) (io k A) (rep k A)
  have hs : Subsingleton (Module.Dual A (Ω[A⁄k])) := by
    constructor
    intro f g
    apply (KaehlerDifferential.linearMapEquivDerivation k A).injective
    rw [hd (KaehlerDifferential.linearMapEquivDerivation k A f),
      hd (KaehlerDifferential.linearMapEquivDerivation k A g)]
  have h0 : ∀ u v : Module.Dual (A ⊗[k] A) (Ω[(A ⊗[k] A)⁄k]), u = v := by
    intro u v
    apply e.injective
    exact (@sub_tensor A _ _ _ _ _ (_) _ hs (e u)).trans
      (@sub_tensor A _ _ _ _ _ (_) _ hs (e v)).symm
  let G : A ⊗[k] A →ₐ[k] TrivSqZeroExt (A ⊗[k] A) (A ⊗[k] A) :=
    Algebra.TensorProduct.lift F
      ((TrivSqZeroExt.inlAlgHom k (A ⊗[k] A) (A ⊗[k] A)).comp
        Algebra.TensorProduct.includeRight) (fun _ _ => Commute.all _ _)
  have hG : ∀ b, (G b).fst = b := by
    intro b
    have : (TrivSqZeroExt.fstHom k (A ⊗[k] A) (A ⊗[k] A)).comp G = AlgHom.id k _ := by
      apply Algebra.TensorProduct.ext
      · ext a; simp [G, hF]
      · ext a; simp [G]
    exact DFunLike.congr_fun this b
  let L : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
    { toFun := fun b => (G b).snd
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let D : Derivation k (A ⊗[k] A) (A ⊗[k] A) := Derivation.mk' L (by
    intro x y
    change (G (x * y)).snd = x • (G y).snd + y • (G x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hG, hG]
    simp [mul_comm])
  have hD : D = 0 := by
    apply (KaehlerDifferential.linearMapEquivDerivation k (A ⊗[k] A)).symm.injective
    exact h0 _ _
  have h1 : (G (a ⊗ₜ 1)).snd = 0 := DFunLike.congr_fun hD (a ⊗ₜ 1)
  apply ha
  simpa [G, ← Algebra.TensorProduct.one_def] using h1

abbrev kk := MvPolynomial (Fin 2) ℤ
abbrev AA := MvPolynomial Bool ℤ

noncomputable def ph : kk →+* AA :=
  MvPolynomial.eval₂Hom (Int.castRingHom AA)
    ![MvPolynomial.X false, MvPolynomial.X false * MvPolynomial.X true]

noncomputable instance ia : Algebra kk AA := ph.toAlgebra

theorem am0 : algebraMap kk AA (MvPolynomial.X 0) = MvPolynomial.X false := by
  change ph _ = _
  simp [ph]
theorem am1 : algebraMap kk AA (MvPolynomial.X 1)
    = MvPolynomial.X false * MvPolynomial.X true := by
  change ph _ = _
  simp [ph]

theorem adj : Algebra.adjoin kk {(MvPolynomial.X true : AA)} = ⊤ := by
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C n =>
    have : (MvPolynomial.C n : AA) = algebraMap kk AA (n : kk) := by simp
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | mul_X p i hp =>
    refine mul_mem (hp trivial) ?_
    cases i
    · rw [← am0]; exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin rfl

theorem fp : Algebra.FinitePresentation kk AA := by
  have : Algebra.FiniteType kk AA := ⟨⟨{MvPolynomial.X true}, by simpa using adj⟩⟩
  exact Algebra.FinitePresentation.of_finiteType.mp this

theorem der0 (D : Derivation kk AA AA) : D = 0 := by
  apply Derivation.ext_of_adjoin_eq_top _ adj
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have h := D.map_algebraMap (MvPolynomial.X 1)
  have h2 := D.map_algebraMap (MvPolynomial.X 0)
  rw [am1, D.leibniz] at h
  rw [am0] at h2
  rw [h2, smul_zero, add_zero, smul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (MvPolynomial.X_ne_zero _)
  · simpa using h

noncomputable def mm : AA ⊗[kk] AA :=
  (MvPolynomial.X true) ⊗ₜ 1 - 1 ⊗ₜ (MvPolynomial.X true)

theorem smm : ((MvPolynomial.X false : AA) ⊗ₜ[kk] (1 : AA)) * mm = 0 := by
  have e0 : ((MvPolynomial.X false : AA) ⊗ₜ[kk] (1 : AA)) = 1 ⊗ₜ (MvPolynomial.X false) := by
    rw [← am0, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have e1 : ((MvPolynomial.X false * MvPolynomial.X true : AA) ⊗ₜ[kk] (1 : AA))
      = 1 ⊗ₜ (MvPolynomial.X false * MvPolynomial.X true) := by
    rw [← am1, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  rw [mm, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, e1, e0,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, sub_self]

noncomputable def ev (b : ZMod 2) : AA →+* ZMod 2 :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => cond i b 0)

theorem mm_ne : mm ≠ 0 := by
  intro h
  let _ : Algebra kk (ZMod 2) := ((ev 0).comp ph).toAlgebra
  have hc : ∀ b : ZMod 2, (ev b).comp ph = (ev 0).comp ph := by
    intro b
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i; fin_cases i <;> simp [ev, ph]
  let f : ZMod 2 → (AA →ₐ[kk] ZMod 2) := fun b =>
    { ev b with commutes' := fun c => DFunLike.congr_fun (hc b) c }
  have hf : ∀ b, f b (MvPolynomial.X true) = b := by
    intro b
    change ev b _ = _
    simp [ev]
  have h2 := congrArg (Algebra.TensorProduct.lift (f 0) (f 1) (fun _ _ => Commute.all _ _)) h
  rw [mm, map_sub, map_zero, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    hf, hf, map_one, map_one] at h2
  revert h2
  decide

abbrev TT := TrivSqZeroExt (AA ⊗[kk] AA) (AA ⊗[kk] AA)

noncomputable def F0 : AA →+* TT :=
  MvPolynomial.eval₂Hom (Int.castRingHom TT) (fun i => cond i
    (TrivSqZeroExt.inl ((MvPolynomial.X true : AA) ⊗ₜ[kk] (1 : AA)) + TrivSqZeroExt.inr mm : TT)
    (TrivSqZeroExt.inl ((MvPolynomial.X false : AA) ⊗ₜ[kk] (1 : AA)) : TT))

theorem F0t : F0 (MvPolynomial.X true) =
    TrivSqZeroExt.inl ((MvPolynomial.X true) ⊗ₜ 1) + TrivSqZeroExt.inr mm := by
  simp [F0]
theorem F0f : F0 (MvPolynomial.X false) =
    TrivSqZeroExt.inl ((MvPolynomial.X false) ⊗ₜ 1) := by
  simp [F0]

theorem F0c : F0.comp (algebraMap kk AA) = algebraMap kk TT := by
  have ht : ∀ c : kk, algebraMap kk TT c = TrivSqZeroExt.inl ((algebraMap kk AA c) ⊗ₜ 1) :=
    fun c => rfl
  apply MvPolynomial.ringHom_ext
  · intro n; simp
  · intro i
    rw [ht, RingHom.comp_apply]
    fin_cases i
    · change F0 (algebraMap kk AA (MvPolynomial.X 0)) =
        TrivSqZeroExt.inl ((algebraMap kk AA (MvPolynomial.X 0)) ⊗ₜ 1)
      rw [am0, F0f]
    · change F0 (algebraMap kk AA (MvPolynomial.X 1)) =
        TrivSqZeroExt.inl ((algebraMap kk AA (MvPolynomial.X 1)) ⊗ₜ 1)
      rw [am1, map_mul, F0f, F0t, mul_add, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
        smul_eq_mul, smm, TrivSqZeroExt.inr_zero, add_zero,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]

noncomputable def FF : AA →ₐ[kk] TT :=
  { F0 with commutes' := fun c => DFunLike.congr_fun F0c c }

theorem FFt : FF (MvPolynomial.X true) =
    TrivSqZeroExt.inl ((MvPolynomial.X true) ⊗ₜ 1) + TrivSqZeroExt.inr mm := F0t

theorem FFfst (a : AA) : (FF a).fst = a ⊗ₜ 1 := by
  have : (TrivSqZeroExt.fstHom kk (AA ⊗[kk] AA) (AA ⊗[kk] AA)).comp FF
      = Algebra.TensorProduct.includeLeft := by
    apply AlgHom.ext_of_adjoin_eq_top adj
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change (FF _).fst = _
    rw [FFt]
    simp
  exact DFunLike.congr_fun this a

end OMA.P385928

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385928.main) := by
  intro H
  have := OMA.P385928.fp
  refine OMA.P385928.key OMA.P385928.kk OMA.P385928.AA OMA.P385928.der0 OMA.P385928.FF
    OMA.P385928.FFfst (MvPolynomial.X true) ?_ H
  rw [OMA.P385928.FFt]
  simpa using OMA.P385928.mm_ne
