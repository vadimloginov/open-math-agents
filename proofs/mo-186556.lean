import OMAStatements.S_mo_186556
import Mathlib

-- Problem: mo-186556
-- Upstream: https://mathoverflow.net/questions/186556
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_186556
namespace OMA.Aux_mo_186556
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {m : Ideal A} {q : K} (D : Dilation m q)

lemma graded (n : ℕ) (x : A) (hx : x ∈ m^n) :
    D.d x - q^n • x ∈ m^(n+1) := by
  induction n generalizing x with
  | zero => simpa using D.fixed x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      have hd : D.d v ∈ m := by
        simpa using m.add_mem (D.fixed v) hv
      have h := Ideal.mul_mem_mul (ih u hu) hd
      have k := Ideal.mul_mem_mul (show q^n • u ∈ m^n from
        Submodule.smul_of_tower_mem _ _ hu) (D.tangent v hv)
      rw [← pow_succ] at h
      rw [← pow_add] at k
      convert (m^(n+2)).add_mem h k using 1
      rw [map_mul, pow_succ q, mul_smul, sub_mul, mul_sub,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      abel
    · intro u v hu hv
      rw [map_add, smul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu hv

include D in
lemma weight (sep : ∀ x : A, (∀ n : ℕ, x ∈ m^n) → x = 0)
    (i : ℕ) (x : A) (e : D.d x = q^i • x) :
    x ∈ m^i ∧ (x ∈ m^(i+1) → x = 0) := by
  have step (n : ℕ) (hne : i ≠ n) (h : x ∈ m^n) : x ∈ m^(n+1) := by
    have t := graded D n x h
    rw [e, ← sub_smul] at t
    have nz : q^i - q^n ≠ 0 := sub_ne_zero.mpr (D.distinct.ne hne)
    simpa [inv_smul_smul₀ nz] using
      (Submodule.smul_of_tower_mem (m^(n+1)) (q^i - q^n)⁻¹ t)
  constructor
  · suffices ∀ n : ℕ, n ≤ i → x ∈ m^n from this i le_rfl
    intro n hn
    induction n with
    | zero => simp
    | succ n ih => exact step n (by omega) (ih (by omega))
  · intro hx
    apply sep
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases h : i = n
      · exact h ▸ hx
      exact step n h ih


lemma remainder_mem (sep : ∀ x : A, (∀ n : ℕ, x ∈ m^n) → x = 0)
    (x : A) (i : ℕ) (hx : x ∈ m^i) : x - D.parts x i ∈ m^(i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let t := insert i (D.parts x).support
    have ht : ∑ j ∈ t, D.parts x j = x := by
      by_cases h : i ∈ (D.parts x).support
      · simpa [t, h] using D.expand x
      · have z := Finsupp.notMem_support_iff.mp h
        simp [t, Finset.sum_insert h, z, D.expand x]
    have he := Finset.sum_erase_add t (D.parts x) (show i ∈ t by simp [t])
    rw [ht] at he
    rw [← eq_sub_of_add_eq he]
    apply Submodule.sum_mem
    intro j hj
    have w := weight D sep j _ (D.eigen x j)
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with l | l
    · have h' : x ∈ m^(j+1) := Ideal.pow_le_pow_right l hx
      have r := ih j l (Ideal.pow_le_pow_right l.le hx)
      have z := w.2 (by simpa using (m^(j+1)).sub_mem h' r)
      rw [z]
      exact Submodule.zero_mem _
    exact Ideal.pow_le_pow_right l w.1

end OMA.Aux_mo_186556
open OMA.Aux_mo_186556

theorem OMA.solution : type_of% @OMA.S_mo_186556.main := by
  intro K A G _ _ _ _ _ a b m hm sep q D C
  let f : A →ₗ[K] G := (Finsupp.lsum K C.s).comp D.parts
  have pureF (i : ℕ) (x : A) (h : D.d x = q^i • x) : f x = C.s i x := by
    simp only [f, LinearMap.comp_apply, D.purePart i x h, Finsupp.lsum_single]
  have mem (x : A) (i : ℕ) := (weight D sep i _ (D.eigen x i)).1
  have one : f 1 = 1 := (pureF 0 1 (by simp)).trans C.unit
  have mul (x y : A) : f (x*y) = f x * f y := by
    conv_lhs => rw [← D.expand x, ← D.expand y]
    conv_rhs => rw [← D.expand x, ← D.expand y]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [pureF i _ (D.eigen x i), pureF j _ (D.eigen y j),
      pureF (i+j) _ (by rw [map_mul, D.eigen, D.eigen, pow_add, mul_smul,
        smul_mul_assoc, mul_smul_comm]), C.product _ _ _ _ (mem x i) (mem y j)]
  let F : A →ₐ[K] G := AlgHom.mk' { f.toAddMonoidHom with
    map_one' := one
    map_mul' := mul } (fun c x => f.map_smul c x)

  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).2 ?_
    intro x h
    change f x = 0 at h
    have hz := C.direct (D.parts x).support (D.parts x) (fun i _ => mem x i) h
    refine (D.expand x).symm.trans (Finset.sum_eq_zero fun i hi => ?_)
    exact (weight D sep i _ (D.eigen x i)).2 ((C.ker i _ (mem x i)).mp (hz i hi))
  have sur : Function.Surjective F := by
    intro g
    obtain ⟨t, v, hv, he⟩ := C.span g
    refine ⟨∑ i ∈ t, D.parts (v i) i, ?_⟩
    change f _ = g
    rw [map_sum, ← he]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pureF i _ (D.eigen (v i) i)]
    symm
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (C.ker i _ ((m^i).sub_mem (hv i hi) (mem (v i) i))).mpr
      (remainder_mem D sep _ i (hv i hi))
  refine ⟨AlgEquiv.ofBijective F ⟨inj, sur⟩, fun x => ?_⟩
  change b (f x) = a x
  rw [← D.expand x, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pureF i _ (D.eigen x i)]
  cases i with
  | zero => exact C.vertex _
  | succ i =>
    rw [C.positive i _ (mem x _)]
    symm
    apply (hm _).mp
    simpa using (Ideal.pow_le_pow_right (I := m) (show 1 ≤ i+1 by omega) (mem x (i+1)))

