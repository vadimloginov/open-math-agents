import OMAStatements.S_mo_108852
import Mathlib

-- Problem: mo-108852
-- Upstream: https://mathoverflow.net/questions/108852
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_108852

open OMA.S_mo_108852 Matrix Polynomial
open scoped BigOperators

noncomputable def minorMatrix {R : Type} [CommRing R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Subsets n k) (Subsets n k) R :=
  fun S T => Matrix.det (fun i j : Fin k =>
    A ((S.val.orderIsoOfFin S.property i).val) ((T.val.orderIsoOfFin T.property j).val))

lemma minorMatrix_eq {R : Type} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    minorMatrix k A =
      LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower k)
        ((Pi.basisFun R (Fin n)).exteriorPower k)
        (exteriorPower.map k (Matrix.toLin (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) A)) := by
  classical
  ext S T
  change minorMatrix k A S T = LinearMap.toMatrix _ _ _ (S : Set.powersetCard (Fin n) k) (T : Set.powersetCard (Fin n) k)
  erw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  unfold minorMatrix
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply]
  let b := Pi.basisFun R (Fin n)
  have hh := LinearMap.toMatrix_toLin b b A
  have he := congrFun (congrFun hh ((S.val.orderIsoOfFin S.property i).val))
    ((T.val.orderIsoOfFin T.property j).val)
  rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply] at he
  exact he.symm

lemma minorMatrix_mul {R : Type} [CommRing R] {n k : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    minorMatrix k (A * B) = minorMatrix k A * minorMatrix k B := by
  classical
  let b := Pi.basisFun R (Fin n)
  let c := b.exteriorPower k
  have h₁ := minorMatrix_eq (k := k) (A * B)
  have h₂ := minorMatrix_eq (k := k) A
  have h₃ := minorMatrix_eq (k := k) B
  have h₄ : LinearMap.toMatrix c c (exteriorPower.map k (Matrix.toLin b b (A * B))) =
      LinearMap.toMatrix c c (exteriorPower.map k (Matrix.toLin b b A)) *
        LinearMap.toMatrix c c (exteriorPower.map k (Matrix.toLin b b B)) := by
    rw [Matrix.toLin_mul b b b, exteriorPower.map_comp, LinearMap.toMatrix_comp c c c]
  apply Matrix.ext
  intro S T
  have h₅ := congrFun (congrFun h₄ (S : Set.powersetCard (Fin n) k)) (T : Set.powersetCard (Fin n) k)
  have h₆ := congrFun (congrFun h₁ S) T
  erw [Matrix.mul_apply] at h₅
  rw [Matrix.mul_apply]
  refine h₆.trans (h₅.trans ?_)
  apply Finset.sum_congr
  · exact congrArg (@Fintype.elems (Set.powersetCard (Fin n) k)) (Subsingleton.elim _ _)
  · intro U _
    have hA := congrFun (congrFun h₂ S) U
    have hB := congrFun (congrFun h₃ U) T
    exact congrArg₂ (· * ·) hA.symm hB.symm

lemma minorMatrix_one {R : Type} [CommRing R] {n k : ℕ} :
    minorMatrix k (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  rw [minorMatrix_eq, Matrix.toLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  rfl

lemma minorMatrix_map {R S : Type} [CommRing R] [CommRing S] {n k : ℕ}
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    minorMatrix k (A.map f) = (minorMatrix k A).map f := by
  classical
  ext U V
  change Matrix.det _ = f (Matrix.det _)
  exact (RingHom.map_det f _).symm

noncomputable def pencil {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (A : Matrix ι ι R) : Matrix ι ι (Polynomial R) :=
  1 + (Polynomial.X : Polynomial R) • (A.map Polynomial.C)

lemma pencil_apply {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (A : Matrix ι ι R) (i j : ι) :
    pencil A i j = (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (A i j) := by
  simp [pencil, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

lemma additive_eq {R : Type} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    additiveCompound k A = (minorMatrix k (pencil A)).map (fun p => p.coeff 1) := by
  classical
  ext S T
  change additiveCompound k A S T = (minorMatrix k (pencil A) S T).coeff 1
  unfold additiveCompound minorMatrix
  simp only [pencil_apply]

lemma pencil_intertwine {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B P : Matrix ι ι R) (h : A * P = P * B) :
    pencil A * (P.map Polynomial.C) = (P.map Polynomial.C) * pencil B := by
  unfold pencil
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, h]

lemma additive_intertwine {R : Type} [CommRing R] {n k : ℕ} (A B P : Matrix (Fin n) (Fin n) R)
    (h : A * P = P * B) :
    additiveCompound k A * minorMatrix k P = minorMatrix k P * additiveCompound k B := by
  classical
  have H := congrArg (minorMatrix k) (pencil_intertwine A B P h)
  rw [minorMatrix_mul, minorMatrix_mul, minorMatrix_map] at H
  have H' := congrArg (fun M : Matrix (Subsets n k) (Subsets n k) (Polynomial R) =>
      M.map (fun p => p.coeff 1)) H
  rw [additive_eq, additive_eq]
  ext S T
  have he := congrFun (congrFun H' S) T
  simpa only [Matrix.map_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    Polynomial.coeff_C_mul] using he

lemma det_pencil_eq {R : Type} [CommRing R] {n k : ℕ} (A B P : Matrix (Fin n) (Fin n) R)
    (h : A * P = P * B) (hu : IsUnit P.det) :
    (pencil (additiveCompound k A)).det = (pencil (additiveCompound k B)).det := by
  classical
  have H := congrArg Matrix.det (pencil_intertwine _ _ _ (additive_intertwine (k := k) A B P h))
  rw [Matrix.det_mul, Matrix.det_mul] at H
  have hP : IsUnit (minorMatrix k P).det := by
    have h' := congrArg Matrix.det (minorMatrix_mul (k := k) P P⁻¹)
    rw [Matrix.mul_nonsing_inv _ hu, minorMatrix_one, Matrix.det_one, Matrix.det_mul] at h'
    exact isUnit_iff_exists_inv.mpr ⟨_, h'.symm⟩
  have hP' : IsUnit (((minorMatrix k P).map Polynomial.C).det) := by
    have h := hP.map (Polynomial.C : R →+* Polynomial R)
    rw [RingHom.map_det] at h
    exact h
  rw [mul_comm _ (pencil (additiveCompound k B)).det] at H
  exact hP'.mul_right_cancel H


lemma minorMatrix_diag {R : Type} [CommRing R] {n k : ℕ} (x : Fin n → R) :
    minorMatrix k (Matrix.diagonal x) =
      Matrix.diagonal (fun S : Subsets n k => ∏ i : Fin k, x ((S.val.orderIsoOfFin S.property i).val)) := by
  classical
  ext S T
  by_cases h : S = T
  · subst T
    rw [Matrix.diagonal_apply_eq]
    unfold minorMatrix
    have he : (fun i j : Fin k => Matrix.diagonal x
        ((S.val.orderIsoOfFin S.property i).val) ((S.val.orderIsoOfFin S.property j).val)) =
        Matrix.diagonal (fun i : Fin k => x ((S.val.orderIsoOfFin S.property i).val)) := by
      ext i j
      have hh : (S.val.orderIsoOfFin S.property i).val =
          (S.val.orderIsoOfFin S.property j).val ↔ i = j :=
        ⟨fun e => (S.val.orderIsoOfFin S.property).injective (Subtype.ext e), fun e => by rw [e]⟩
      simp only [Matrix.diagonal_apply, hh]
    rw [he, Matrix.det_diagonal]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨a, ha, hb⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne
      (S : Set.powersetCard (Fin n) k) (T : Set.powersetCard (Fin n) k)).mp h
    have ha' : a ∈ S.val := ha
    have hb' : a ∉ T.val := hb
    obtain ⟨i, hi⟩ := (S.val.orderIsoOfFin S.property).surjective ⟨a, ha'⟩
    unfold minorMatrix
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hij : (S.val.orderIsoOfFin S.property i).val ≠
        (T.val.orderIsoOfFin T.property j).val := by
      intro e
      apply hb'
      have he : (S.val.orderIsoOfFin S.property i).val = a := congrArg Subtype.val hi
      rw [← he, e]
      exact (T.val.orderIsoOfFin T.property j).property
    exact Matrix.diagonal_apply_ne _ hij

lemma pencil_diag {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (x : ι → R) :
    pencil (Matrix.diagonal x) = Matrix.diagonal (fun i => 1 + Polynomial.X * Polynomial.C (x i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [pencil_apply]
  · simp [pencil_apply, h]

lemma coeff_one_prod_linear {R : Type} [CommRing R] {ι : Type} (s : Finset ι) (x : ι → R) :
    (∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (x i))).coeff 1 = ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul, one_mul,
      Polynomial.coeff_add, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero_prod]
    rw [ih]
    simp [Polynomial.coeff_one, add_comm]

lemma additive_diag {R : Type} [CommRing R] {n k : ℕ} (x : Fin n → R) :
    additiveCompound k (Matrix.diagonal x) =
      Matrix.diagonal (fun S : Subsets n k => ∑ i ∈ S.val, x i) := by
  classical
  rw [additive_eq, pencil_diag, minorMatrix_diag]
  ext S T
  change (Matrix.diagonal (fun U : Subsets n k => ∏ i : Fin k,
    (1 + Polynomial.X * Polynomial.C (x ((U.val.orderIsoOfFin U.property i).val)))) S T).coeff 1 =
    Matrix.diagonal (fun U : Subsets n k => ∑ i ∈ U.val, x i) S T
  by_cases h : S = T
  · subst T
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, coeff_one_prod_linear]
    rw [Finset.sum_subtype S.val (fun _ => Iff.rfl) x]
    exact Fintype.sum_equiv (S.val.orderIsoOfFin S.property).toEquiv _ _ (fun _ => rfl)
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, Polynomial.coeff_zero]

lemma pencil_map {R S : Type} [CommRing R] [CommRing S] {ι : Type} [DecidableEq ι]
    (f : R →+* S) (A : Matrix ι ι R) :
    pencil (A.map f) = (pencil A).map (Polynomial.mapRingHom f) := by
  apply Matrix.ext
  intro i j
  change pencil (A.map f) i j = Polynomial.map f (pencil A i j)
  rw [pencil_apply, pencil_apply]
  by_cases h : i = j <;> simp [h, Matrix.map_apply]

lemma additive_map {R S : Type} [CommRing R] [CommRing S] {n k : ℕ} (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    additiveCompound k (A.map f) = (additiveCompound k A).map f := by
  classical
  rw [additive_eq, pencil_map, minorMatrix_map, additive_eq]
  ext U V
  exact Polynomial.coeff_map f 1

lemma chernPoly_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (x : Fin n → R) :
    chernPoly (f ∘ x) = (chernPoly x).map f := by
  unfold chernPoly
  change _ = Polynomial.mapRingHom f _
  rw [map_prod]
  simp

lemma companion_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (x : Fin n → R) :
    companion n (chernPoly (f ∘ x)).coeff = (companion n (chernPoly x).coeff).map f := by
  ext i j
  change companion n (chernPoly (f ∘ x)).coeff i j = f (companion n (chernPoly x).coeff i j)
  rw [chernPoly_map]
  unfold companion
  split_ifs <;> simp [Polynomial.coeff_map]

noncomputable def lhs {R : Type} [CommRing R] {n : ℕ} (k : ℕ) (x : Fin n → R) : Polynomial R :=
  (pencil (additiveCompound k (companion n (chernPoly x).coeff))).det

noncomputable def rhs {R : Type} [CommRing R] {n : ℕ} (k : ℕ) (x : Fin n → R) : Polynomial R :=
  ∏ S : Subsets n k, (1 + Polynomial.X * Polynomial.C (∑ i ∈ S.val, x i))

lemma lhs_map {R S : Type} [CommRing R] [CommRing S] {n k : ℕ} (f : R →+* S) (x : Fin n → R) :
    lhs k (f ∘ x) = (lhs k x).map f := by
  unfold lhs
  rw [companion_map, additive_map, pencil_map]
  exact (RingHom.map_det (Polynomial.mapRingHom f) _).symm

lemma rhs_map {R S : Type} [CommRing R] [CommRing S] {n k : ℕ} (f : R →+* S) (x : Fin n → R) :
    rhs k (f ∘ x) = (rhs k x).map f := by
  unfold rhs
  change _ = Polynomial.mapRingHom f _
  rw [map_prod]
  simp [← map_sum]


lemma reflect_prod_linear {R : Type} [Field R] {ι : Type} (s : Finset ι) (x : ι → R) :
    Polynomial.reflect s.card (∏ i ∈ s, (Polynomial.X + Polynomial.C (x i))) =
      ∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha, add_comm s.card 1]
    have hd : (∏ i ∈ s, (Polynomial.X + Polynomial.C (x i))).natDegree ≤ s.card := by
      simp only [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
        le_refl]
    have hd' : (Polynomial.X + Polynomial.C (x a)).natDegree ≤ 1 := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.reflect_mul _ _ hd' hd, ih]
    simp [Polynomial.reflect_add]

lemma neg_sign_pow {R : Type} [CommRing R] (a : R) {i n : ℕ} (hi : i ≤ n) :
    (-1 : R)^n * (-a)^i = (-1 : R)^(n-i) * a^i := by
  have he : (-1 : R)^n = (-1 : R)^(n-i) * (-1 : R)^i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [he, mul_assoc, ← mul_pow]
  simp

lemma companion_root_sum {R : Type} [Field R] {n : ℕ} (x : Fin n → R) (r : Fin n) :
    (∑ i : Fin n, x r ^ i.val * -((-1 : R) ^ (n - i.val) * (chernPoly x).coeff (n-i.val))) =
      x r ^ n := by
  classical
  let p : Polynomial R := ∏ i, (Polynomial.X + Polynomial.C (x i))
  have hd : p.natDegree = n := by
    dsimp [p]
    simp only [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]
  have hm : p.Monic := by
    dsimp [p]
    simp only [← sub_neg_eq_add, ← Polynomial.C_neg]
    exact Polynomial.monic_prod_X_sub_C _ _
  have hr : Polynomial.reflect n p = chernPoly x := by
    simpa [p, chernPoly] using reflect_prod_linear (Finset.univ : Finset (Fin n)) x
  have hc (i : Fin n) : p.coeff i.val = (chernPoly x).coeff (n - i.val) := by
    rw [← hr, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le n i.val)]
    congr 1
    omega
  have he : p.eval (-x r) = 0 := by
    dsimp [p]
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    simp
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < n + 1 by omega), Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range, ← hd, hm.coeff_natDegree, one_mul] at he
  rw [hd] at he
  have he' := congrArg (fun v : R => (-1 : R)^n * v) he
  change (-1 : R)^n * (_ + _) = _ at he'
  rw [mul_add, Finset.mul_sum, mul_zero, neg_sign_pow (x r) (le_refl n), Nat.sub_self,
    pow_zero, one_mul] at he'
  have hs : (∑ i : Fin n, (-1 : R)^n * (p.coeff i.val * (-x r)^i.val)) =
      ∑ i : Fin n, x r ^ i.val * ((-1 : R)^(n-i.val) * (chernPoly x).coeff (n-i.val)) := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ((-1 : R)^n * (-x r)^i.val) * p.coeff i.val := by ring
      _ = _ := by
        rw [neg_sign_pow (x r) i.isLt.le, hc]
        ring
  rw [hs] at he'
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  linear_combination -he'

lemma companion_vandermonde {R : Type} [Field R] {n : ℕ} (x : Fin n → R) :
    Matrix.vandermonde x * companion n (chernPoly x).coeff =
      Matrix.diagonal x * Matrix.vandermonde x := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Matrix.vandermonde_apply]
  by_cases hj : j.val + 1 = n
  · simp only [companion, hj, if_pos, Matrix.vandermonde_apply]
    rw [companion_root_sum]
    calc
      x i ^ n = x i ^ (j.val + 1) := congrArg (fun m => x i ^ m) hj.symm
      _ = x i * x i ^ j.val := by rw [pow_succ, mul_comm]
  · have hj' : j.val + 1 < n := by omega
    let t : Fin n := ⟨j.val+1, hj'⟩
    rw [Finset.sum_eq_single t]
    · simp [companion, hj, t, Matrix.vandermonde_apply, pow_succ, mul_comm]
    · intro b _ hb
      have hbt : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
      simp [companion, hj, hbt]
    · simp

lemma field_identity {R : Type} [Field R] {n : ℕ} (k : ℕ) (x : Fin n → R)
    (hx : Function.Injective x) : lhs k x = rhs k x := by
  classical
  unfold lhs rhs
  rw [← det_pencil_eq (k := k) (Matrix.diagonal x) (companion n (chernPoly x).coeff)
      (Matrix.vandermonde x) (companion_vandermonde x).symm
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))]
  rw [additive_diag, pencil_diag, Matrix.det_diagonal]

lemma general_identity {R : Type} [CommRing R] {n : ℕ} (k : ℕ) (x : Fin n → R) :
    lhs k x = rhs k x := by
  let M := MvPolynomial (Fin n) ℤ
  let K := FractionRing M
  let a : Fin n → M := MvPolynomial.X
  let f : M →+* K := algebraMap M K
  have hf : Function.Injective f := IsFractionRing.injective M K
  have ha : Function.Injective a := MvPolynomial.X_injective
  have H := field_identity k (f ∘ a) (hf.comp ha)
  rw [lhs_map, rhs_map] at H
  have H' := Polynomial.map_injective f hf H
  let e : M →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have he : e ∘ a = x := by
    funext i
    simp [e, a, M]
  have H'' := congrArg (Polynomial.map e) H'
  rw [← lhs_map, ← rhs_map, he] at H''
  exact H''

end OMA.Aux_mo_108852

theorem OMA.solution : type_of% @OMA.S_mo_108852.main := by
  intro R inst n k x
  classical
  have h := OMA.Aux_mo_108852.general_identity k x
  unfold OMA.Aux_mo_108852.lhs OMA.Aux_mo_108852.rhs at h
  convert h using 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro S T
  exact (OMA.Aux_mo_108852.pencil_apply _ S T).symm
