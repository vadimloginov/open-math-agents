import OMAStatements.S_mo_351425
import Mathlib

-- Problem: mo-351425
-- Upstream: https://mathoverflow.net/questions/351425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_351425
namespace OMA.Aux_mo_351425

open Matrix.GeneralLinearGroup Polynomial

lemma torsion {G : Type} [CommGroup G] (x a b : G) {q : ℕ} (hq : 0 < q) :
    x ^ q = a * x * b⁻¹ ↔ x ^ (q - 1) = a * b⁻¹ := by
  rw [iff_comm, ← mul_left_inj x, ← pow_succ, Nat.sub_add_cancel hq]
  rw [mul_right_comm a x]

lemma detF {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) R) :
    det (frobGL R p s n A) = det A ^ (p ^ s) := by
  apply Units.ext
  exact ((iterateFrobenius R p s).map_det A.val).symm.trans (iterateFrobenius_def p s _)

lemma inj {R : Type} [CommRing R] :
    Function.Injective (det (n := Fin 1) (R := R)) := by
  intro A B h
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  have e : A.val.det = B.val.det := congrArg Units.val h
  rw [Matrix.det_fin_one, Matrix.det_fin_one] at e
  exact e

lemma bound (p : ℕ) [hp : Fact p.Prime] (S : Type) [CommRing S] [IsDomain S]
    (s : ℕ) (hs : 0 < s) :
    (frobFixSet S p s).Finite ∧ Set.ncard (frobFixSet S p s) ≤ p ^ s := by
  classical
  let f : S[X] := X ^ (p ^ s) - X
  have hd : f.natDegree = p ^ s := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using Nat.one_lt_pow hs.ne' hp.out.one_lt
  have hf : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    exact (pow_pos hp.out.pos s).ne hd
  have he : frobFixSet S p s = ↑f.roots.toFinset := by
    ext x
    simp [frobFixSet, mem_roots hf, show f.eval x = x ^ (p ^ s) - x by simp [f], sub_eq_zero]
  rw [he, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hd.le)⟩

lemma period (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K]
    [alg : Algebra.IsAlgebraic (ZMod p) K] {I : Type} [Finite I] (v : I → K) :
    ∃ s : ℕ, 0 < s ∧ ∀ i, v i ^ (p ^ s) = v i := by
  let L := IntermediateField.adjoin (ZMod p) (Set.range v)
  have : FiniteDimensional (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => alg.isIntegral.1 x
  have : Finite L := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite L
  obtain ⟨s, _, h⟩ := FiniteField.card L p
  refine ⟨s, ?_, fun i => ?_⟩
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
    exact (Fintype.one_lt_card (α := L)).ne h.symm
  · let x : L := ⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
    rw [← h]
    exact congrArg L.subtype (FiniteField.pow_card x)

end OMA.Aux_mo_351425

open OMA.Aux_mo_351425 Matrix.GeneralLinearGroup Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_351425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p _ R _ _ ι s n g g₁ g₂
    constructor
    · intro hg i j k
      rw [← map_mul, hg]
    · rintro ⟨h, hh⟩
      exact ⟨fun i => frobGL R p s n (h i), fun i j => by simp only [hh, map_mul, map_inv]⟩
  · intro p hp R _ _ ι s g
    unfold Cohomologous IsTrivialCocycle
    apply exists_congr
    intro h
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [← inj.eq_iff, detF, map_mul, map_mul, map_inv,
      torsion _ _ _ (pow_pos hp.out.pos s), ← map_inv, ← map_mul, ← map_pow, inj.eq_iff]
  · intro p _ R S _ _ _ _ φ ι s n g h hg hh
    have move (i j : ι) (A : Matrix.GeneralLinearGroup (Fin n) S)
        (ha : frobGL S p s n A = mapGL φ n (h i) * A) :
        frobGL S p s n ((mapGL φ n (g i j))⁻¹ * A) =
          mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * A) := by
      have e : frobGL S p s n (mapGL φ n (g i j)) =
          mapGL φ n (frobGL R p s n (g i j)) := by
        apply Units.ext
        ext u v
        exact (map_pow φ ((g i j).val u v) (p ^ s)).symm
      rw [map_mul, map_inv, e, hh, map_mul, map_mul, map_inv, ha]
      group
    refine ⟨move, ?_⟩
    rintro ⟨k, A, ha⟩
    refine ⟨fun i => (mapGL φ n (g k i))⁻¹ * A, fun i j => ?_, fun j => move k j A ha⟩
    dsimp only
    rw [← hg k i j, map_mul]
    group
  · intro p _ S _ _ _ s n hs h A B ha hb
    have e : frobGL S p s n (A⁻¹ * B) = A⁻¹ * B := by
      rw [map_mul, map_inv, ha, hb]
      group
    refine ⟨e, fun i j => ?_, bound p S s hs⟩
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) S => M.val i j) e
  · intro p _ R _ _ s hs a
    have hd : derivative (X ^ (p ^ s) - C (a : R) * X) = - C (a : R) := by
      simp [derivative_X_pow, zero_pow hs.ne']
    rw [hd]
    exact ⟨rfl, (a.isUnit.map C).neg⟩
  · intro p _ K _ _ _ _ G _ _ n ρ
    obtain ⟨s, hs, h⟩ := period p K (fun t : G × Fin n × Fin n => (ρ t.1).val t.2.1 t.2.2)
    refine ⟨s, hs, fun g => ?_⟩
    apply Units.ext
    ext i j
    exact h (g, i, j)
  · intro p hp R _ _ ι s n g hg
    obtain ⟨h, hh⟩ := hg
    dsimp only at hh
    refine ⟨fun i => det (h i), fun i j => ?_⟩
    rw [← torsion _ _ _ (pow_pos hp.out.pos s), ← detF, hh, map_mul, map_mul, map_inv]
  · intro p hp s hs he
    have e := congrArg natDegree he
    simp only [natDegree_X_pow, natDegree_X] at e
    exact (Nat.one_lt_pow hs.ne' hp.out.one_lt).ne e.symm
