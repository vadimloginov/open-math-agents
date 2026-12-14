import OMAStatements.S_mo_486207
import Mathlib

-- Problem: mo-486207
-- Upstream: https://mathoverflow.net/questions/486207
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_486207
namespace OMA.Aux_mo_486207
noncomputable section
variable {A : Type} [CommRing A] {r s : ℕ} (D : Matrix (Fin s) (Fin r) A)
variable (M : Type) [AddCommGroup M] [Module A M]

def q := (LinearMap.range (Matrix.mulVecLin D.transpose)).mkQ

def gen (j : Fin r) : repMod D := q D (Pi.single j 1)

lemma expand (w : Fin r → A) : q D w = ∑ j, w j • gen D j := by
  unfold gen
  all_goals
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Pi.single_apply]

def ev : (repMod D →ₗ[A] M) →ₗ[A] H0 D M where
  toFun f := ⟨fun j => f (gen D j), by
    rw [LinearMap.mem_ker]
    ext i
    change ∑ j, D i j • f (gen D j) = 0
    simp_rw [← map_smul, ← map_sum]
    rw [← expand D (D i)]
    have h : q D (D i) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp
    rw [h, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evBij : Function.Bijective (ev D M) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := (LinearMap.range (Matrix.mulVecLin D.transpose)).mkQ_surjective x
    change f (q D w) = g (q D w)
    rw [expand, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, map_smul]
      exact congrArg (w j • ·) (congrFun (congrArg Subtype.val h) j)
  · intro v
    let l : (Fin r → A) →ₗ[A] M :=
      { toFun := fun w => ∑ j, w j • v.val j
        map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
    have hl : LinearMap.range (Matrix.mulVecLin D.transpose) ≤ LinearMap.ker l := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ j, (∑ i, D i j * y i) • v.val j = 0
      simp_rw [Finset.sum_smul, mul_comm _ (y _), mul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.smul_sum]
      have hv : ∑ j, D i j • v.val j = 0 := congrFun (LinearMap.mem_ker.mp v.property) i
      rw [hv, smul_zero]
    refine ⟨Submodule.liftQ _ l hl, ?_⟩
    ext i
    change ∑ j, ((Pi.single i 1 : Fin r → A) j) • v.val j = v.val i
    simp [Pi.single_apply, ite_smul]

lemma compat (u : H0 D A) (m : M) :
    ev D M ((LinearMap.toSpanSingleton A M m).comp (dualUnit D u)) = pullbackMap D u M m := by
  ext i
  change (∑ j, (Pi.single i 1 : Fin r → A) j * u.val j) • m = u.val i • m
  simp [Pi.single_apply]

lemma detect {P : Type} [AddCommGroup P] [Module A P] [Module.Finite A P]
    (N : Submodule A P)
    (h : ∀ (I : Ideal A) [I.IsMaximal] (f : P →ₗ[A] A ⧸ I),
      (∀ x ∈ N, f x = 0) → ∀ x, f x = 0) : N = ⊤ := by
  by_contra hn
  obtain ⟨L, hl, hle⟩ := (eq_top_or_exists_le_coatom N).resolve_left hn
  obtain ⟨I, hi, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hl)
  apply hl.1
  apply Submodule.eq_top_iff'.mpr
  intro x
  have he := h I (e.toLinearMap.comp L.mkQ) (fun y hy => by
    change e (L.mkQ y) = 0
    rw [show L.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero L).mpr (hle hy), map_zero]) x
  exact (Submodule.Quotient.mk_eq_zero L).mp (e.injective (he.trans (map_zero e).symm))

variable (u : H0 D A)

lemma dualBij (h : ∀ (I : Ideal A) [I.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ I))) :
    Function.Bijective (dualUnit D u) := by
  let p := dualUnit D u
  have hs : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    apply detect
    intro I hi f hf x
    have hz : f 1 = 0 := by
      apply (h I).1
      rw [← compat, map_zero]
      have he : (LinearMap.toSpanSingleton A (A ⧸ I) (f 1)).comp p = 0 := by
        apply LinearMap.ext
        intro y
        change p y • f 1 = 0
        rw [← map_smul, smul_eq_mul, mul_one]
        exact hf _ ⟨y, rfl⟩
      exact (congrArg (ev D (A ⧸ I)) he).trans (map_zero _)
    simpa [hz] using (map_smul f x (1 : A))
  obtain ⟨z, hz⟩ := hs 1
  have ht : LinearMap.range (LinearMap.toSpanSingleton A (repMod D) z) = ⊤ := by
    apply detect
    intro I hi f hf x
    obtain ⟨m, hm⟩ := (h I).2 (ev D _ f)
    have he := (evBij D _).1 ((compat D _ u m).trans hm)
    have hfx (y) : p y • m = f y := DFunLike.congr_fun he y
    have hzero := hf z ⟨1, one_smul A z⟩
    have hme := hfx z
    rw [hz, one_smul, hzero] at hme
    rw [← hfx, hme, smul_zero]
  refine ⟨?_, hs⟩
  have hrep (x) : p x • z = x := by
    obtain ⟨a, rfl⟩ := LinearMap.range_eq_top.mp ht x
    change p (a • z) • z = a • z
    rw [map_smul, hz, smul_eq_mul, mul_one]
  intro x y he
  exact (hrep x).symm.trans ((congrArg (· • z) he).trans (hrep y))

lemma allBij (h : Function.Bijective (dualUnit D u)) :
    Function.Bijective (pullbackMap D u M) := by
  obtain ⟨z, hz⟩ := h.2 1
  constructor
  · intro a b hab
    rw [← compat, ← compat] at hab
    have he := DFunLike.congr_fun ((evBij D M).1 hab) z
    change dualUnit D u z • a = dualUnit D u z • b at he
    simpa [hz] using he
  · intro v
    obtain ⟨f, rfl⟩ := (evBij D M).2 v
    refine ⟨f z, ?_⟩
    rw [← compat]
    apply congrArg (ev D M)
    apply LinearMap.ext
    intro x
    change dualUnit D u x • f z = f x
    rw [← map_smul]
    apply congrArg f
    apply h.1
    rw [map_smul, hz, smul_eq_mul, mul_one]

open scoped Fin.CommRing
lemma cycleDiff {k : ℕ} [NeZero k] (v : Fin k → M) (i : Fin k) :
    dM (neronGonDiff A k) M v i = v i - v (i + 1) := by
  simp [dM, neronGonDiff, sub_smul, Finset.sum_sub_distrib]

lemma cycleZero (A : Type) [CommRing A] (k : ℕ) [NeZero k]
    (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (pullbackMap (neronGonDiff A k) (neronGonUnit A k) M) := by
  constructor
  · intro a b h
    have he := congrFun (congrArg Subtype.val h) 0
    change (1 : A) • a = (1 : A) • b at he
    simpa using he
  · intro v
    refine ⟨v.val 0, ?_⟩
    ext i
    change (1 : A) • v.val 0 = v.val i
    rw [one_smul]
    have hc (n : ℕ) : v.val 0 = v.val (n : Fin k) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        apply ih.trans
        apply sub_eq_zero.mp
        rw [← cycleDiff M (A := A), LinearMap.mem_ker.mp v.property]
        rfl
    simpa using hc i.val

lemma cycleOne (A : Type) [CommRing A] (k : ℕ) [NeZero k]
    (M : Type) [AddCommGroup M] [Module A M] :
    Nonempty (((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) ≃ₗ[A] M) := by
  let t : (Fin k → M) →ₗ[A] M :=
    { toFun := fun v => ∑ i, v i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have hs : Function.Surjective t := by
    intro m
    refine ⟨Pi.single 0 m, ?_⟩
    simp [t, Pi.single_apply]
  have he : LinearMap.range (dM (neronGonDiff A k) M) = LinearMap.ker t := by
    ext v
    rw [LinearMap.mem_ker]
    change _ ↔ ∑ i, v i = 0
    constructor
    · rintro ⟨w, rfl⟩
      simp_rw [cycleDiff, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin k)) w).symm
    · intro hv
      cases k with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n =>
        let f := fun j : ℕ => v (j : Fin (n+1))
        have hf (i : Fin (n+1)) : f i.val = v i := by simp [f]
        have hsum : ∑ j ∈ Finset.range (n+1), f j = 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp_rw [hf]
          exact hv
        refine ⟨fun i => -(∑ j ∈ Finset.range i.val, f j), ?_⟩
        ext i
        rw [cycleDiff, Fin.val_add_one]
        have hstep := Finset.sum_range_succ f i.val
        rw [hf i] at hstep
        split
        · subst i
          rw [Fin.val_last, hsum] at hstep
          simp only [Fin.val_last, Finset.range_zero, Finset.sum_empty]
          rw [eq_neg_of_add_eq_zero_left hstep.symm]
          abel
        · rw [hstep]
          abel
  rw [he]
  exact ⟨t.quotKerEquivOfSurjective hs⟩

def four : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ => 2

lemma fourFiber (I : Ideal (ZMod 4)) [hi : I.IsMaximal] :
    Nonempty (H0 four (ZMod 4 ⧸ I) ≃ₗ[ZMod 4] (ZMod 4 ⧸ I)) := by
  have ht : (2 : ZMod 4) ∈ I := by
    apply hi.isPrime.mem_of_pow_mem 2
    rw [show (2 : ZMod 4)^2 = 0 by decide]
    exact I.zero_mem
  have hz (x : ZMod 4 ⧸ I) : (2 : ZMod 4) • x = 0 := by
    change Ideal.Quotient.mk I 2 * x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_mul]
  refine ⟨{ toFun := fun v => v.val 0
            invFun := fun x => ⟨fun _ => x, ?_⟩
            left_inv := ?_
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩
  · rw [LinearMap.mem_ker]
    ext i
    simp [four, dM, hz]
  · intro v
    ext i
    exact congrArg v.val (Subsingleton.elim 0 i)

lemma fourFail (v : H0 four (ZMod 4)) :
    ¬ Function.Bijective (pullbackMap four v (ZMod 4)) := by
  intro h
  apply (show (2 : ZMod 4) ≠ 0 by decide)
  apply h.1
  rw [map_zero]
  ext i
  change v.val i * 2 = 0
  rw [mul_comm]
  simpa [dM, four, Fin.eq_zero i] using congrFun (LinearMap.mem_ker.mp v.property) 0

end
end OMA.Aux_mo_486207

open OMA.Aux_mo_486207

theorem OMA.solution : type_of% @OMA.S_mo_486207.main := by
  refine ⟨?_, ?_, ⟨?_, ⟨fourFiber, fourFail⟩⟩, ?_⟩
  · intro A _ r s D M _ _
    exact ⟨⟨(LinearEquiv.ofBijective _ (evBij D M)).symm⟩, inferInstance⟩
  · intro A _ r s D u h
    have hb := dualBij D u h
    exact ⟨hb, fun M _ _ => allBij D M u hb, fun B _ _ => allBij D B u hb⟩
  · intro A _ r s D u h I _
    exact h (A ⧸ I)
  · intro A _ k _ M _ _
    exact ⟨cycleZero A k M, cycleOne A k M⟩
