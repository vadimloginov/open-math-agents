import OMAStatements.S_mo_218835
import Mathlib

-- Problem: mo-218835
-- Upstream: https://mathoverflow.net/questions/218835
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_218835
open MvPolynomial IsLocalization.Away

lemma chart (A : Type) [CommRing A] {r : ℕ} (i : Fin r)
    (d : Fin r → Prop) [DecidablePred d] (hi : ¬ d i)
    (s : Set (Localization.Away (X i : MvPolynomial (Fin r) A)))
    (hs : ∀ j, d j → algebraMap (MvPolynomial (Fin r) A) _ (X j) *
      invSelf (X i : MvPolynomial (Fin r) A) ∈ s)
    (ht : ∀ x ∈ s, x = 1 ∨ ∃ j, d j ∧ x =
      algebraMap (MvPolynomial (Fin r) A) _ (X j) *
      invSelf (X i : MvPolynomial (Fin r) A)) :
    Nonempty (Algebra.adjoin (MvPolynomial (Fin r) A) s ≃ₐ[A] MvPolynomial (Fin r) A) := by
  let P := MvPolynomial (Fin r) A
  let L := Localization.Away (X i : P)
  let m := algebraMap P L
  let t : L := invSelf (X i : P)
  have ht1 : m (X i) * t = 1 := mul_invSelf _
  let f : P →ₐ[A] L := aeval fun j => if d j then m (X j) * t else m (X j)
  let g : P →ₐ[A] L := aeval fun j => if d j then m (X j) * m (X i) else m (X j)
  have fx (j : Fin r) : f (X j) = if d j then m (X j) * t else m (X j) := aeval_X _ _
  have gx (j : Fin r) : g (X j) = if d j then m (X j) * m (X i) else m (X j) := aeval_X _ _
  have gi : g (X i) = m (X i) := by simp [gx, hi]
  have hu : IsUnit (g.toRingHom (X i)) := by
    change IsUnit (g (X i))
    rw [gi]
    exact algebraMap_isUnit _
  let l : L →+* L := lift (X i : P) hu
  have lm (x : P) : l (m x) = g x := lift_eq _ _ _
  have lf (x : P) : l (f x) = m x := by
    induction x using MvPolynomial.induction_on with
    | C a =>
      change l (f (algebraMap A P a)) = m (algebraMap A P a)
      rw [f.commutes, IsScalarTower.algebraMap_apply A P L, show algebraMap P L = m from rfl,
        lm, g.commutes, IsScalarTower.algebraMap_apply A P L]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | mul_X x j hx =>
      rw [map_mul, map_mul, hx, map_mul]
      congr 1
      by_cases h : d j
      · have ht2 : m (X i) * l t = 1 := by rw [← gi, ← lm, ← map_mul, ht1, map_one]
        simp only [fx, if_pos h, map_mul, lm, gx, mul_assoc, ht2, mul_one]
      · simp only [fx, if_neg h, lm, gx]
  have inj : Function.Injective m := by
    apply IsLocalization.injective (M := Submonoid.powers (X i : P))
    rintro _ ⟨k, rfl⟩
    exact (isRegular_X_pow k).mem_nonZeroDivisors
  let U := Algebra.adjoin P s
  have fm (x : P) : f x ∈ U := by
    induction x using MvPolynomial.induction_on with
    | C a =>
      change f (algebraMap A P a) ∈ U
      rw [f.commutes, IsScalarTower.algebraMap_apply A P L]
      exact U.algebraMap_mem _
    | add x y hx hy => rw [map_add]; exact U.add_mem hx hy
    | mul_X x j hx =>
      rw [map_mul]
      apply U.mul_mem hx
      simp only [fx]
      split
      · exact Algebra.subset_adjoin (hs j ‹_›)
      · exact U.algebraMap_mem _
  have mr (x : P) : m x ∈ f.range := by
    induction x using MvPolynomial.induction_on with
    | C a => exact ⟨C a, (f.commutes a).trans (IsScalarTower.algebraMap_apply A P L a)⟩
    | add x y hx hy => rw [map_add]; exact f.range.add_mem hx hy
    | mul_X x j hx =>
      rw [map_mul]
      apply f.range.mul_mem hx
      by_cases h : d j
      · refine ⟨X j * X i, ?_⟩
        change f (X j * X i) = _
        rw [map_mul]; simp only [fx, if_pos h, if_neg hi, mul_assoc, mul_comm t (m (X i)), ht1, mul_one]
      · exact ⟨X j, by simp [fx, h]⟩
  have ur (x : L) (hx : x ∈ U) : x ∈ f.range := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases ht x hx with rfl | ⟨j, hj, rfl⟩
      · exact f.range.one_mem
      · exact ⟨X j, by change f (X j) = _; rw [fx, if_pos hj]⟩
    | algebraMap a => exact mr a
    | add _ _ _ _ ha hb => exact f.range.add_mem ha hb
    | mul _ _ _ _ ha hb => exact f.range.mul_mem ha hb
  refine ⟨(AlgEquiv.ofBijective (f.codRestrict (U.restrictScalars A) fm) ⟨?_, ?_⟩).symm⟩
  · intro x y h
    apply inj
    rw [← lf, ← lf]
    exact congrArg l (congrArg Subtype.val h)
  · intro x
    obtain ⟨y, hy⟩ := ur x.val x.property
    exact ⟨y, Subtype.ext hy⟩

open TrivSqZeroExt

lemma obstruction {R U : Type} [CommRing R] [Nontrivial R] [CommRing U] [Algebra R U]
    (p : MvPolynomial (Fin 1) R →ₐ[R] U) (q : U →ₐ[R] R)
    (x y z : U) (hp : p (X 0) = x * (1 - y) + z ^ 2)
    (hx : q x = 0) (hy : q y = 1) (hz : q z = 0) :
    ¬ @Algebra.Smooth (MvPolynomial (Fin 1) R) _ U _ p.toRingHom.toAlgebra := by
  let B := MvPolynomial (Fin 1) R
  let e : MvPolynomial (Fin 1) R →ₐ[R] (TrivSqZeroExt R R) := aeval fun _ => inr (1 : R)
  have he (j : Fin 1) : e (X j) = inr (1 : R) := aeval_X _ _
  let a := fstHom R R R
  have eq : q.comp p = a.comp e := by
    ext j
    rw [Subsingleton.elim j (0 : Fin 1), AlgHom.comp_apply, hp, AlgHom.comp_apply, he]
    simp [hx, hz, a]
  let : Algebra B U := p.toRingHom.toAlgebra
  let : Algebra B (TrivSqZeroExt R R) := e.toRingHom.toAlgebra
  let : Algebra B R := (a.comp e).toRingHom.toAlgebra
  let b : (TrivSqZeroExt R R) →ₐ[B] R := { a.toRingHom with commutes' := fun _ => rfl }
  let c : U →ₐ[B] R := { q.toRingHom with commutes' := fun w => AlgHom.congr_fun eq w }
  have sur : Function.Surjective b := fun w => ⟨inl w, rfl⟩
  have nil : IsNilpotent (RingHom.ker b) := ⟨2, kerIdeal_sq R R⟩
  intro h
  let F := Algebra.FormallySmooth.liftOfSurjective c b sur nil
  have hf (w : U) : (F w).fst = q w :=
    Algebra.FormallySmooth.liftOfSurjective_apply c b sur nil w
  have hh : F (p (X 0)) = e (X 0) := F.commutes (X 0)
  rw [hp, he, map_add, map_mul, map_sub, map_one, pow_two, map_mul] at hh
  have h1 := congrArg TrivSqZeroExt.snd hh
  simp [hf, hx, hy, hz] at h1

lemma point (R : Type) [CommRing R]
    (U : Subalgebra (MvPolynomial (Fin 3) R)
      (Localization.Away (X (1 : Fin 3) : MvPolynomial (Fin 3) R))) :
    ∃ q : U →ₐ[R] R, ∀ j : Fin 3, q (algebraMap (MvPolynomial (Fin 3) R) U (X j)) =
      if j = 1 then 1 else 0 := by
  let S := MvPolynomial (Fin 3) R
  let L := Localization.Away (X (1 : Fin 3) : S)
  let v : Fin 3 → R := fun j => if j = 1 then 1 else 0
  let a : S →ₐ[R] R := aeval v
  have ha (j : Fin 3) : a (X j) = v j := aeval_X _ _
  have hu : IsUnit (a.toRingHom (X 1)) := by
    change IsUnit (a (X 1))
    rw [ha]
    exact isUnit_one
  let l : L →+* R := lift (X (1 : Fin 3) : S) hu
  have hl (x : S) : l (algebraMap S L x) = a x := lift_eq _ _ _
  refine ⟨{ l.comp U.val.toRingHom with commutes' := ?_ }, fun j => (hl (X j)).trans (ha j)⟩
  intro w
  rw [IsScalarTower.algebraMap_apply R S U]
  exact (hl (algebraMap R S w)).trans (a.commutes w)

end OMA.Aux_mo_218835

open OMA.Aux_mo_218835 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_218835.main := by
  constructor
  · intro R _ _ B S π σ L U p
    have hu : Nonempty (U ≃ₐ[R] S) := by
      apply chart R (1 : Fin 3) (fun j => j = 2) (by decide)
      · rintro j rfl
        exact Set.mem_singleton _
      · rintro x rfl
        exact Or.inr ⟨2, rfl, rfl⟩
    obtain ⟨e⟩ := hu
    have : Algebra.Smooth R B := by constructor <;> infer_instance
    have : Algebra.Smooth R S := by constructor <;> infer_instance
    refine ⟨inferInstance, inferInstance, ?_, Algebra.Smooth.of_equiv e.symm, ?_⟩
    · ext j
      rw [Subsingleton.elim j (0 : Fin 1)]
      simp [π, σ, B, S]
    · obtain ⟨q, hq⟩ := point R U
      let m := algebraMap S U
      refine obstruction p q (m (X 0)) (m (X 1)) (m (X 2)) ?_ (hq 0) (hq 1) (hq 2)
      change m (π (X 0)) = _
      have hπ : π (X 0) = X 0 * (1 - X 1) + X 2 ^ 2 := aeval_X _ _
      rw [hπ, map_add, map_mul, map_sub, map_one, map_pow]
  · intro R A _ _ _ _ r i P L U
    have hu : Nonempty (U ≃ₐ[A] P) := by
      apply chart A i (fun j => j ≠ i) (by simp)
      · exact fun j _ => ⟨j, rfl⟩
      · rintro _ ⟨j, rfl⟩
        by_cases h : j = i
        · subst j
          exact Or.inl (IsLocalization.Away.mul_invSelf _)
        · exact Or.inr ⟨j, h, rfl⟩
    obtain ⟨e⟩ := hu
    have : Algebra.Smooth A P := by constructor <;> infer_instance
    have : Algebra.Smooth A U := Algebra.Smooth.of_equiv e.symm
    have : Algebra.Smooth R U := Algebra.Smooth.comp R A U
    refine ⟨⟨e⟩, inferInstance, inferInstance, ?_⟩
    intro D _ _ _
    exact ⟨Algebra.Smooth.comp A U _, Algebra.Smooth.comp R U _⟩
