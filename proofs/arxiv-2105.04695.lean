import OMAStatements.S_arxiv_2105_04695
import Mathlib
-- ID: arxiv-2105.04695
-- UTC: 2026-12-25T08:03:16Z
-- SHA: 641a08b20f7484a6a10bb0fbd0b761c36868b784
-- Model: GPT-6
open OMA.S_arxiv_2105_04695 TensorProduct ExteriorAlgebra
open scoped Pointwise
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04695.main := by
  classical
  intro n k
  have cast (v : H1Q n) : complexify n (ι ℚ v) = ι ℂ (castH1 n v) :=
    lift_ι_apply ℚ (((ι ℂ).restrictScalars ℚ).comp (castH1 n))
      (fun m => ι_sq_zero (castH1 n m)) v
  have swap (a b : Fin n) : dbarzC n b * dzC n a = -(dzC n a * dbarzC n b) := by
    apply eq_neg_of_add_eq_zero_left
    unfold dbarzC dzC dxQ dyQ
    simp only [cast, ← map_smul, ← map_add, ← map_sub]
    exact ι_add_mul_swap _ _
  let T := TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ (ι ℚ (M := H1Q n))
  let e := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin n ⊕ Fin n)
  have anti (x y : ℂ ⊗[ℚ] H1Q n) : T x * T y + T y * T x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hz, zero_add]
    | tmul a u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, add_mul, mul_add, add_add_add_comm, hy, hz, zero_add]
      | tmul b v =>
        simp only [T, AlgebraTensorModule.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [mul_comm b a, ← tmul_add, ι_add_mul_swap, tmul_zero]
  let L := T.comp e.symm.toLinearMap
  have sq (v : H1C n) : L v * L v = 0 := by
    change T (e.symm v) * T (e.symm v) = 0
    generalize e.symm v = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a u => simp [T, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy =>
      rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero, anti]
  let F := ExteriorAlgebra.lift ℂ ⟨L, sq⟩
  have compat : (F.restrictScalars ℚ).comp (complexify n) =
      (Algebra.TensorProduct.includeRight : CohomQ n →ₐ[ℚ] ℂ ⊗[ℚ] CohomQ n) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change F (complexify n (ι ℚ v)) = (1 : ℂ) ⊗ₜ[ℚ] (ι ℚ v)
    rw [cast]
    change F (ι ℂ (castH1 n v)) = _
    have hv : castH1 n v = e ((1 : ℂ) ⊗ₜ[ℚ] v) := by
      ext i
      simp [castH1, e, Rat.smul_def]
    rw [hv]
    unfold F
    rw [lift_ι_apply]
    simp [L, T]
  have descent (S : Set (CohomQ n)) (x : CohomQ n)
      (hx : complexify n x ∈ Submodule.span ℂ (complexify n '' S)) :
      x ∈ Submodule.span ℚ S := by
    let P := Submodule.span ℚ S
    let D := (AlgebraTensorModule.lTensor ℂ ℂ P.mkQ).comp F.toLinearMap
    have d (y : CohomQ n) : D (complexify n y) = (1 : ℂ) ⊗ₜ[ℚ] P.mkQ y := by
      have hy : F (complexify n y) = (1 : ℂ) ⊗ₜ[ℚ] y := DFunLike.congr_fun compat y
      simp [D, hy]
    have h : Submodule.span ℂ (complexify n '' S) ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, d, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span hy), tmul_zero]
    have hh := LinearMap.mem_ker.mp (h hx)
    rw [d, Module.FaithfullyFlat.one_tmul_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hh
    exact hh
  let B : Set (CohomC n) := {x | ∃ a b, x = dzC n a * dbarzC n b}
  have pair (a b : Fin n) : dzC n a * dbarzC n b =
      complexify n (alphaClass n a b) + Complex.I • complexify n (betaClass n a b) := by
    simp only [dzC, dbarzC, alphaClass, betaClass, map_add, map_sub, map_mul, add_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have ac (x y : H1Q n) : ι ℚ x * ι ℚ y = -(ι ℚ y * ι ℚ x) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have rev (a b : Fin n) : dzC n b * dbarzC n a =
      -complexify n (alphaClass n a b) + Complex.I • complexify n (betaClass n a b) := by
    have ha : alphaClass n b a = -alphaClass n a b := by
      unfold alphaClass dxQ dyQ
      rw [ac (Pi.single (Sum.inl b) 1), ac (Pi.single (Sum.inr b) 1)]
      abel
    have hb : betaClass n b a = betaClass n a b := by
      unfold betaClass dxQ dyQ
      rw [ac (Pi.single (Sum.inr b) 1), ac (Pi.single (Sum.inl b) 1)]
      abel
    rw [pair, ha, hb, map_neg]
  have base : Submodule.span ℂ (complexify n '' divisorCycleClasses n) =
      Submodule.span ℂ B := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, ⟨a,b,h⟩, rfl⟩
      have m (i j : Fin n) : dzC n i * dbarzC n j ∈ Submodule.span ℂ B :=
        Submodule.subset_span ⟨i,j,rfl⟩
      have u := m a b
      have v := m b a
      rw [pair] at u
      rw [rev a b] at v
      rcases h with rfl | rfl
      · have w := (Submodule.span ℂ B).sub_mem u v
        rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℂ] at w
        exact (Submodule.smul_mem_iff _ (by norm_num : (2 : ℂ) ≠ 0)).mp w
      · have w := (Submodule.span ℂ B).add_mem u v
        rw [add_add_add_comm, add_neg_cancel, zero_add, ← two_smul ℂ] at w
        exact (Submodule.smul_mem_iff _ Complex.I_ne_zero).mp
          ((Submodule.smul_mem_iff _ (by norm_num : (2 : ℂ) ≠ 0)).mp w)
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,b,rfl⟩
      rw [pair]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, ⟨a,b,Or.inl rfl⟩,rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a,b,Or.inr rfl⟩,rfl⟩))
  let Z (m : ℕ) (a : Fin m → Fin n) := (List.ofFn fun i => dzC n (a i)).prod
  let W (m : ℕ) (a : Fin m → Fin n) := (List.ofFn fun i => dbarzC n (a i)).prod
  let G (m : ℕ) : Set (CohomC n) := {x | ∃ a b, x = Z m a * W m b}
  have move (b : Fin n) (m : ℕ) (a : Fin m → Fin n) :
      dbarzC n b * Z m a = Z m a * dbarzC n b ∨
      dbarzC n b * Z m a = -(Z m a * dbarzC n b) := by
    induction m with
    | zero => simp [Z]
    | succ m ih =>
      have hz : Z (m+1) a = dzC n (a 0) * Z m (fun i => a i.succ) := by
        simp only [Z, List.ofFn_succ, List.prod_cons]
      rw [hz, ← mul_assoc, swap, neg_mul, mul_assoc, mul_assoc]
      rcases ih (fun i => a i.succ) with h | h
      · right; rw [h]
      · left; rw [h, mul_neg, neg_neg]
  have step (m : ℕ) (i j : Fin n) (a b : Fin m → Fin n) :
      let x := dzC n i * dbarzC n j * (Z m a * W m b)
      let y := Z (m+1) (Fin.cons i a) * W (m+1) (Fin.cons j b)
      x = y ∨ x = -y := by
    have hz : Z (m+1) (Fin.cons i a) = dzC n i * Z m a := by
      simp only [Z, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
    have hw : W (m+1) (Fin.cons j b) = dbarzC n j * W m b := by
      simp only [W, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
    dsimp only
    rw [hz, hw, mul_assoc (dzC n i) (dbarzC n j), ← mul_assoc (dbarzC n j)]
    rcases move j m a with h | h
    · left; simp only [h, mul_assoc]
    · right; rw [h]; simp only [neg_mul, mul_neg, mul_assoc]
  have power (m : ℕ) : Submodule.span ℂ (G m) = (Submodule.span ℂ B) ^ m := by
    induction m with
    | zero =>
      have g : G 0 = {1} := by
        ext x
        constructor
        · rintro ⟨a,b,rfl⟩; simp [Z,W]
        · rintro (rfl : x = 1)
          exact ⟨Fin.elim0,Fin.elim0,by simp [Z,W]⟩
      rw [g, pow_zero, Submodule.one_eq_span]
    | succ m ih =>
      rw [pow_succ', ← ih, Submodule.span_mul_span]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨a,b,rfl⟩
        have h := step m (a 0) (b 0) (Fin.tail a) (Fin.tail b)
        dsimp only at h
        rw [Fin.cons_self_tail, Fin.cons_self_tail] at h
        have u : dzC n (a 0) * dbarzC n (b 0) * (Z m (Fin.tail a) * W m (Fin.tail b)) ∈
            Submodule.span ℂ (B * G m) :=
          Submodule.subset_span ⟨_,⟨a 0,b 0,rfl⟩,_,⟨_,_,rfl⟩,rfl⟩
        rcases h with h | h
        · rw [h] at u; exact u
        · rw [h] at u; exact (Submodule.neg_mem_iff _).mp u
      · apply Submodule.span_le.mpr
        rintro _ ⟨_,⟨i,j,rfl⟩,_,⟨a,b,rfl⟩,rfl⟩
        dsimp only
        rcases step m i j a b with h | h
        · rw [h]; exact Submodule.subset_span ⟨_,_,rfl⟩
        · rw [h]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨_,_,rfl⟩)
  let P (S : Set (CohomQ n)) (m : ℕ) : Set (CohomQ n) :=
    {x | ∃ f : Fin m → CohomQ n, (∀ r, f r ∈ S) ∧ x = (List.ofFn f).prod}
  have products (S : Set (CohomQ n)) (m : ℕ) :
      Submodule.span ℂ (complexify n '' P S m) =
        (Submodule.span ℂ (complexify n '' S)) ^ m := by
    induction m with
    | zero =>
      have g : complexify n '' P S 0 = {1} := by
        ext x
        constructor
        · rintro ⟨_,⟨f,_,rfl⟩,rfl⟩; simp
        · rintro (rfl : x = 1)
          exact ⟨1,⟨Fin.elim0,fun r => r.elim0,by simp⟩,map_one _⟩
      rw [g, pow_zero, Submodule.one_eq_span]
    | succ m ih =>
      rw [pow_succ', ← ih, Submodule.span_mul_span]
      congr 1
      ext x
      constructor
      · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
        rw [List.ofFn_succ, List.prod_cons, map_mul]
        exact ⟨_,⟨_,hf 0,rfl⟩,_,⟨_,⟨_,fun i => hf i.succ,rfl⟩,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨f,hf,rfl⟩,rfl⟩,rfl⟩
        refine ⟨_,⟨Fin.cons x f,?_,rfl⟩,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => simpa using hx
          | succ i => simpa using hf i
        · simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ, map_mul]
  have finish (S : Set (CohomQ n))
      (hs : Submodule.span ℂ (complexify n '' S) = Submodule.span ℂ B) :
      hodgeClasses n k = kFoldProductSpan n k S := by
    have eq : hodgeSubspace n k k = Submodule.span ℂ (complexify n '' P S k) := by
      rw [products, hs, ← power]
      rfl
    apply le_antisymm
    · intro x hx
      change complexify n x ∈ hodgeSubspace n k k at hx
      rw [eq] at hx
      exact descent (P S k) x hx
    · apply Submodule.span_le.mpr
      intro x hx
      change complexify n x ∈ hodgeSubspace n k k
      rw [eq]
      exact Submodule.subset_span ⟨x,hx,rfl⟩
  have one : hodgeSubspace n 1 1 = Submodule.span ℂ B := by
    change Submodule.span ℂ (G 1) = _
    rw [power, pow_one]
  refine ⟨finish _ base, finish _ ?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← one]
    exact hx
  · rw [← base]
    apply Submodule.span_mono
    apply Set.image_mono
    intro x hx
    change complexify n x ∈ hodgeSubspace n 1 1
    rw [one, ← base]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
