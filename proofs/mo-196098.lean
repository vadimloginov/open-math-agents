import OMAStatements.S_mo_196098
import Mathlib

-- Problem: mo-196098
-- Upstream: https://mathoverflow.net/questions/196098
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_196098
open OMA.S_mo_196098
open scoped ENat

lemma integralExt (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K]
    [FiniteDimensional k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (s : Set L) :
    let A := Algebra.adjoin k s
    let B := Algebra.adjoin K s
    ∀ [Algebra A B] [IsScalarTower k A B],
      (∀ a : A, (algebraMap A B a : L) = (a : L)) → Algebra.IsIntegral A B := by
  intro A B _ _ he
  constructor
  rintro ⟨x, hx⟩
  refine Algebra.adjoin_induction (R := K) (s := s)
    (p := fun y hy => IsIntegral A (⟨y, hy⟩ : B)) ?_ ?_ ?_ ?_ hx
  · intro y hy
    let a : A := ⟨y, Algebra.subset_adjoin hy⟩
    have e : (⟨y, Algebra.subset_adjoin hy⟩ : B) = algebraMap A B a :=
      Subtype.ext (he a).symm
    rw [e]
    exact isIntegral_algebraMap
  · intro r
    exact ((IsIntegral.of_finite k r).algebraMap (B := B)).tower_top
  · exact fun _ _ _ _ u v => u.add v
  · exact fun _ _ _ _ u v => u.mul v

lemma tower (k K A B : Type) [Field k] [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra k K] [FiniteDimensional k K]
    [Algebra k A] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B] [Algebra.IsIntegral A B] :
    Algebra.trdeg K B = Algebra.trdeg k A := by
  have u := trdeg_add_eq k K (A := B)
  have v := trdeg_add_eq k A (A := B)
  rw [trdeg_eq_zero, zero_add] at u
  rw [trdeg_eq_zero (R := A), add_zero] at v
  exact u.trans v.symm

lemma viaInclusion (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K]
    [FiniteDimensional k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (A : Subalgebra k L) (B : Subalgebra K L) (h : ∀ y ∈ A, y ∈ B)
    (hi : ∀ [Algebra A B] [IsScalarTower k A B],
      (∀ a : A, (algebraMap A B a : L) = (a : L)) → Algebra.IsIntegral A B) :
    Algebra.trdeg K B = Algebra.trdeg k A := by
  let f : A →ₐ[k] B :=
    { toFun := fun a => ⟨a.val, h _ a.property⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2
    (fun _ _ e => Subtype.ext (congrArg (fun b : B => (b : L)) e))
  have : Algebra.IsIntegral A B := hi (fun _ => rfl)
  exact tower k K A B

lemma degree (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K]
    [FiniteDimensional k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (s : Set L) :
    Algebra.trdeg K (Algebra.adjoin K s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  let A := Algebra.adjoin k s
  let B := Algebra.adjoin K s
  have h : ∀ y ∈ A, y ∈ B := by
    intro y hy
    refine Algebra.adjoin_induction (R := k) (s := s) (p := fun z _ => z ∈ B) ?_ ?_ ?_ ?_ hy
    · exact fun _ hz => Algebra.subset_adjoin hz
    · intro r
      rw [IsScalarTower.algebraMap_apply k K L]
      exact B.algebraMap_mem _
    · exact fun _ _ _ _ u v => B.add_mem u v
    · exact fun _ _ _ _ u v => B.mul_mem u v
  exact viaInclusion k K L A B h (integralExt k K L s)

variable {k : Type} [Field k] {n : ℕ} (I : Equations k n) (x : Mat n (LaurentSeries k))

noncomputable def term (K L : Type) [Field K] [Field L] [Algebra K L]
    (a : Algebra k L) : WithBot ℕ∞ :=
    letI := a
    let y := x.map (fun a => HahnSeries.map a (algebraMap k L))
    ⨆ (g : Mat n (LaurentSeries L)) (_ : points I g) (_ : integral (g⁻¹ * y * g)),
      ⨅ (h : Mat n (LaurentSeries L)) (_ : points I h) (_ : integral h),
        (↑(Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K
          {a : L | ∃ i j m, ((g * h) i j).coeff m = a}))) : WithBot ℕ∞)

lemma compareTerm (K L : Type) [Field K] [Field L] [Algebra k K]
    [FiniteDimensional k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    term I x K L ((algebraMap K L).comp (algebraMap k K)).toAlgebra =
    term I x k L ((algebraMap k L).comp (algebraMap k k)).toAlgebra := by
  have e : ((algebraMap K L).comp (algebraMap k K)).toAlgebra = ‹Algebra k L› :=
    Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply k K L r).symm
  have d : ((algebraMap k L).comp (algebraMap k k)).toAlgebra = ‹Algebra k L› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [e, d]
  unfold term
  simp only [degree k K L]

end OMA.Aux_mo_196098

open OMA.S_mo_196098 OMA.Aux_mo_196098

theorem OMA.solution : type_of% @OMA.S_mo_196098.main := by
  intro k _ _ n I _ x _ K _ _ _
  unfold fiberDim
  apply le_antisymm
  · refine iSup_le fun L => iSup_le fun fl => iSup_le fun a => iSup_le fun cl => ?_
    let b := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine le_iSup_of_le L (le_iSup_of_le fl (le_iSup_of_le b (le_iSup_of_le cl ?_)))
    exact (compareTerm I x K L).le
  · refine iSup_le fun L => iSup_le fun fl => iSup_le fun a => iSup_le fun cl => ?_
    let f : K →ₐ[k] L := IsAlgClosed.lift
    let b := f.toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
    refine le_iSup_of_le L (le_iSup_of_le fl (le_iSup_of_le b (le_iSup_of_le cl ?_)))
    exact (compareTerm I x K L).ge
