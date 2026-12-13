import OMAStatements.S_mo_369971
import Mathlib

-- Problem: mo-369971
-- Upstream: https://mathoverflow.net/questions/369971
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_369971
open AddMonoidAlgebra OMA.S_mo_369971
variable {k : Type} [CommRing k] [IsDomain k]

omit [IsDomain k] in
lemma aug_single {M : Type} [AddMonoid M] (x : M) (c : k) :
    aug k M (single x c) = c := by
  simp [aug, lift_single]

lemma units_iff (f : AddMonoidAlgebra k ℤ) :
    IsUnit f ↔ ∃ (c : kˣ) (m : ℤ), f = single m (c : k) := by
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hu
    have hf' : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h => hu.ne_zero (coeff_inj.mp h)
    have hg' : g.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h
      rw [show g = 0 from coeff_inj.mp h, mul_zero] at hg
      exact zero_ne_one hg
    have edge (a b : ℤ) (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
        (h : UniqueAdd f.coeff.support g.coeff.support a b) : a + b = 0 := by
      have hn := mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
      rw [← coeff_mul_add_of_uniqueAdd h, hg, one_def] at hn
      by_contra he
      exact hn (Finsupp.single_eq_of_ne he)
    obtain ⟨a, ha, la⟩ := Finset.exists_min_image _ id hf'
    obtain ⟨b, hb, lb⟩ := Finset.exists_min_image _ id hg'
    obtain ⟨c, hc, uc⟩ := Finset.exists_max_image _ id hf'
    obtain ⟨d, hd, ud⟩ := Finset.exists_max_image _ id hg'
    simp only [id_eq] at la lb uc ud
    have h₁ := edge a b ha hb (by
      intro x y hx hy he
      have := la x hx
      have := lb y hy
      omega)
    have h₂ := edge c d hc hd (by
      intro x y hx hy he
      have := uc x hx
      have := ud y hy
      omega)
    have hs : f.coeff.support ⊆ {a} := by
      intro x hx
      rw [Finset.mem_singleton]
      have := la x hx
      have := uc x hx
      have := lb d hd
      omega
    obtain ⟨r, hr⟩ := Finsupp.support_subset_singleton'.mp hs
    have he : f = single a r := coeff_inj.mp hr
    have hu' := hu.map (aug k ℤ)
    rw [he, aug_single] at hu'
    exact ⟨hu'.unit, a, he⟩
  · rintro ⟨u, a, rfl⟩
    exact isUnit_iff_exists_inv.mpr ⟨single (-a) (↑u⁻¹ : k), by
      rw [single_mul_single, add_neg_cancel, Units.mul_inv, ← one_def]⟩

end OMA.Aux_mo_369971

open OMA.Aux_mo_369971 OMA.S_mo_369971 AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_369971.main := by
  intro k _ _ n
  refine ⟨units_iff, ?_⟩
  let P := {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
    (aug k ℤ).comp φ = aug k (Fin n → ℤ)}
  let F : ((Fin n → ℤ) →ₗ[ℤ] ℤ) → P := fun L =>
    ⟨mapDomainAlgHom k k L.toAddMonoidHom, by
      apply AddMonoidAlgebra.algHom_ext
      · intro x
        rw [AlgHom.comp_apply, mapDomainAlgHom_apply, mapDomain_single, aug_single, aug_single]
      · exact Subsingleton.elim _ _⟩
  have act (L : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x : Fin n → ℤ) :
      (F L).1 (single x 1) = single (L x) 1 := by
    change mapDomainAlgHom k k L.toAddMonoidHom _ = _
    rw [mapDomainAlgHom_apply, mapDomain_single]
    rfl
  have inj : Function.Injective F := by
    intro L G h
    apply LinearMap.ext
    intro x
    apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
    rw [← act, ← act, h]
  have sur : Function.Surjective F := by
    intro φ
    have ex (x : Fin n → ℤ) : ∃ m : ℤ, φ.1 (single x 1) = single m 1 := by
      have hu : IsUnit (single x 1 : AddMonoidAlgebra k (Fin n → ℤ)) :=
        isUnit_iff_exists_inv.mpr ⟨single (-x) 1, by
          rw [single_mul_single, add_neg_cancel, one_mul, ← one_def]⟩
      obtain ⟨c, m, hm⟩ := (units_iff _).mp (hu.map φ.1)
      have hc := DFunLike.congr_fun φ.2 (single x 1)
      rw [AlgHom.comp_apply, hm, aug_single, aug_single] at hc
      exact ⟨m, by rw [hm, hc]⟩
    choose f hf using ex
    let g : (Fin n → ℤ) →+ ℤ := {
      toFun := f
      map_zero' := by
        apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
        rw [← hf, ← one_def, map_one, ← one_def]
      map_add' := by
        intro x y
        apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
        have h := map_mul φ.1 (single x 1) (single y 1)
        rw [single_mul_single, one_mul, hf, hf, hf, single_mul_single, one_mul] at h
        exact h }
    refine ⟨g.toIntLinearMap, Subtype.ext ?_⟩
    apply AddMonoidAlgebra.algHom_ext
    · intro x
      rw [act]
      exact (hf x).symm
    · exact Subsingleton.elim _ _
  refine ⟨((Pi.basisFun ℤ (Fin n)).constr ℤ).toEquiv.trans
    (Equiv.ofBijective F ⟨inj, sur⟩), ?_⟩
  intro a i
  change (F (((Pi.basisFun ℤ (Fin n)).constr ℤ) a)).1 _ = _
  rw [act, ← Pi.basisFun_apply, Module.Basis.constr_basis]
