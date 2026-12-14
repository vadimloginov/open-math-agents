import OMAStatements.S_mo_449132
import Mathlib

-- Problem: mo-449132
-- Upstream: https://mathoverflow.net/questions/449132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449132
open OMA.S_mo_449132

lemma zp (v : ℚ) (k : ℤ) : ratZPow v k = v ^ k := by
  have hn (n : ℕ) : ratNPow v n = v ^ n := by
    induction n with
    | zero => simp [ratNPow]
    | succ n ih => rw [ratNPow, ih, pow_succ']
  cases k with
  | ofNat n => simp [ratZPow, hn]
  | negSucc n => rw [ratZPow, hn, zpow_negSucc]

variable {r n : ℕ} {D : RootDatum r n} {v : ℚ} {A : Type}
  (Q : ReductiveQGAlg D v A)

lemma pair (i j : Fin n) :
    cPair (ssCoroot D i) (D.simpleRoot j) = D.d i * cartanEntry D i j := by
  unfold ssCoroot cartanEntry cPair cSmul
  generalize List.finRange r = l
  suffices ∀ a : ℤ, l.foldl (fun acc k => acc + D.d i * D.simpleCoroot i k *
      D.simpleRoot j k) (D.d i * a) = D.d i * l.foldl
        (fun acc k => acc + D.simpleCoroot i k * D.simpleRoot j k) a by
    simpa using this 0
  induction l with
  | nil => exact fun _ => rfl
  | cons k l ih =>
    intro a
    simp only [List.foldl_cons, mul_assoc, ← mul_add]
    simp only [mul_assoc] at ih
    exact ih _

lemma invK (m : Cochar r) :
    Q.mul (Q.K (cNeg m)) (Q.K m) = Q.one ∧
    Q.mul (Q.K m) (Q.K (cNeg m)) = Q.one := by
  constructor <;> rw [Q.K_add, ← Q.K_zero] <;> congr 1 <;> funext k <;>
    simp [cAdd, cNeg, cZero]

lemma kk (m p : Cochar r) : Q.mul (Q.K m) (Q.K p) = Q.mul (Q.K p) (Q.K m) := by
  rw [Q.K_add, Q.K_add]
  congr 1
  funext k
  exact add_comm _ _

lemma moveK (m : Cochar r) (x : A) (a : ℚ)
    (h : Q.mul (Q.mul (Q.K m) x) (Q.K (cNeg m)) = Q.smul a x) :
    Q.mul (Q.K m) x = Q.smul a (Q.mul x (Q.K m)) ∧
    Q.mul x (Q.K (cNeg m)) = Q.smul a (Q.mul (Q.K (cNeg m)) x) := by
  constructor
  · rw [← Q.smul_mul_left, ← h, Q.mul_assoc, (invK Q m).1, Q.mul_one]
  · rw [← Q.smul_mul_right, ← h, ← Q.mul_assoc, ← Q.mul_assoc, (invK Q m).1, Q.one_mul]

lemma central (m : Cochar r) (h : IsCentralCochar D m) :
    CommutesWithAllGens Q (Q.K m) := by
  refine ⟨kk Q m, fun i => ?_, fun i => ?_⟩
  · simpa only [h i, zp, zpow_zero, Q.one_smul] using (moveK Q m _ _ (Q.K_E_conj m i)).1
  · simpa only [h i, neg_zero, zp, zpow_zero, Q.one_smul] using
      (moveK Q m _ _ (Q.K_F_conj m i)).1

lemma den (hv : v ≠ 0) (hh : v * v ≠ 1) : v - v⁻¹ ≠ 0 := by
  intro h
  apply hh
  calc
    v * v = v * v⁻¹ := congrArg (v * ·) (sub_eq_zero.mp h)
    _ = 1 := mul_inv_cancel₀ hv

open Matrix
abbrev M (s : ℕ) := Matrix (Fin s) (Fin s) ℚ

def diag (v : ℚ) (m : Cochar r) : M r := diagonal fun i => v ^ m i

lemma conjM (hv : v ≠ 0) (m : Cochar r) (a b : Fin r) :
    diag v m * single a b 1 * diag v (cNeg m) =
      (v ^ (m a - m b)) • (single a b 1 : M r) := by
  ext i j
  simp only [diag, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, single_apply, cNeg]
  split
  · next h => rw [h.1, h.2, zpow_sub₀ hv, _root_.zpow_neg, div_eq_mul_inv, mul_one, mul_one]
  · simp

lemma mm : (fun x y : M r => x * y) = @matMul r := by
  funext x y i j
  change (∑ k, x i k * y k j) = _
  have h := List.sum_toFinset (fun k => x i k * y k j) (List.nodup_finRange r)
  rw [List.toFinset_finRange, List.sum_eq_foldl, List.foldl_map] at h
  exact h

structure Model (D : RootDatum r n) where
  a : Fin n → Fin r
  b : Fin n → Fin r
  ia : Function.Injective a
  ib : Function.Injective b
  ne : ∀ i, a i ≠ b i
  d : ∀ i, D.d i = 1
  root : ∀ m i, cPair m (D.simpleRoot i) = m (a i) - m (b i)
  cor : ∀ i k, ssCoroot D i k = if a i = k then 1 else if b i = k then -1 else 0

variable (T : Model D)

lemma bracket (hv : v ≠ 0) (hh : v * v ≠ 1) (i : Fin n) :
    (single (T.a i) (T.a i) 1 : M r) + -(single (T.b i) (T.b i) 1) =
      (v - v⁻¹)⁻¹ • (diag v (ssCoroot D i) + -diag v (cNeg (ssCoroot D i))) := by
  ext k l
  by_cases e : k = l
  · subst l
    simp only [Matrix.add_apply, Matrix.neg_apply, single_apply, and_self, Matrix.smul_apply, smul_eq_mul,
      diag, diagonal_apply_eq, cNeg, T.cor]
    by_cases ha : T.a i = k
    · have hb : T.b i ≠ k := fun h => T.ne i (ha.trans h.symm)
      simp [ha, hb, ← sub_eq_add_neg, inv_mul_cancel₀ (den hv hh)]
    · by_cases hb : T.b i = k
      · simp [ha, hb]
        rw [← sub_eq_add_neg, ← neg_sub v, mul_neg, inv_mul_cancel₀ (den hv hh)]
      · simp [ha, hb]
  · have aux (a : Fin r) : ¬ (a = k ∧ a = l) := fun h => e (h.1.symm.trans h.2)
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, single_apply, if_neg (aux _), diag, diagonal_apply_ne _ e, neg_zero, add_zero, smul_zero]

def model (T : Model D) (hv : v ≠ 0) (hh : v * v ≠ 1) : ReductiveQGAlg D v (M r) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_zero := smul_zero
  smul_add := smul_add
  smul_mul_left := Matrix.smul_mul
  smul_mul_right c x y := Matrix.mul_smul x c y
  smul_smul := smul_smul
  add_smul := add_smul
  one_smul := one_smul ℚ
  K := diag v
  E i := single (T.a i) (T.b i) 1
  F i := single (T.b i) (T.a i) 1
  K_zero := by simp [diag, cZero]
  K_add := by
    intro m p
    simp [diag, diagonal_mul_diagonal, cAdd, zpow_add₀ hv]
  K_E_conj := by
    intro m i
    rw [zp, T.root]
    exact conjM hv _ _ _
  K_F_conj := by
    intro m i
    rw [zp, T.root, neg_sub]
    exact conjM hv _ _ _
  E_F_comm := by
    intro i j
    split
    · next e =>
        subst j
        rw [single_mul_single_same, single_mul_single_same, mul_one, T.d, zp, zp,
          _root_.zpow_neg, zpow_one]
        exact bracket T hv hh i
    · next e =>
        rw [single_mul_single_of_ne _ _ _ _ (T.ib.ne e),
          single_mul_single_of_ne _ _ _ _ (T.ia.ne (Ne.symm e)), neg_zero, add_zero]

def D2 : RootDatum 2 1 where
  simpleRoot _ := vec2 1 (-1)
  simpleCoroot _ := vec2 1 (-1)
  d _ := 1
  d_pos := by decide
  cartan_diag := by decide
  cartan_off_nonpos := by decide
  symm := by decide

def rt (i : Fin 2) := if i = 0 then vec3 1 (-1) 0 else vec3 0 1 (-1)

def D3 : RootDatum 3 2 where
  simpleRoot := rt
  simpleCoroot := rt
  d _ := 1
  d_pos := by decide
  cartan_diag := by decide
  cartan_off_nonpos := by decide
  symm := by decide

def T2 : Model D2 where
  a _ := 0
  b _ := 1
  ia := fun _ _ _ => Subsingleton.elim _ _
  ib := fun _ _ _ => Subsingleton.elim _ _
  ne := by decide
  d := by decide
  root := by
    intro m i
    change 0 + m 0 * 1 + m 1 * (-1) = m 0 - m 1
    ring
  cor := by decide

def T3 : Model D3 where
  a := Fin.castSucc
  b := Fin.succ
  ia := Fin.castSucc_injective _
  ib := Fin.succ_injective _
  ne := by decide
  d := by decide
  root := by
    intro m i
    fin_cases i
    · change 0 + m 0 * 1 + m 1 * (-1) + m 2 * 0 = m 0 - m 1
      ring
    · change 0 + m 0 * 0 + m 1 * 1 + m 2 * (-1) = m 1 - m 2
      ring
  cor := by decide

lemma negSm (x : A) : Q.neg x = Q.smul (-1) x := by
  have z : Q.smul 0 x = Q.zero := by
    have h := Q.add_smul 0 0 x
    rw [add_zero] at h
    calc
      _ = Q.add (Q.smul 0 x) Q.zero := by rw [Q.add_comm, Q.zero_add]
      _ = Q.add (Q.smul 0 x) (Q.add (Q.smul 0 x) (Q.neg (Q.smul 0 x))) := by rw [Q.add_neg]
      _ = _ := by rw [← Q.add_assoc, ← h, Q.add_neg]
  calc
    _ = Q.add Q.zero (Q.neg x) := (Q.zero_add _).symm
    _ = Q.add (Q.add (Q.smul (-1) x) x) (Q.neg x) := by
      have e := Q.add_smul (-1) 1 x
      rw [neg_add_cancel, z, Q.one_smul] at e
      rw [← e]
    _ = _ := by rw [Q.add_assoc, Q.add_neg, Q.add_comm, Q.zero_add]

lemma expandEF (i : Fin n) (hd : D.d i = 1) :
    Q.mul (Q.E i) (Q.F i) = Q.add (Q.mul (Q.F i) (Q.E i))
      (Q.smul (v - v⁻¹)⁻¹ (Q.add (Q.K (ssCoroot D i))
        (Q.smul (-1) (Q.K (cNeg (ssCoroot D i)))))) := by
  have h := Q.E_F_comm i i
  rw [if_pos rfl, hd, zp, zp, _root_.zpow_neg, zpow_one, negSm Q (Q.K _)] at h
  rw [← h, Q.add_comm (Q.mul (Q.E i) (Q.F i)), ← Q.add_assoc, Q.add_neg, Q.zero_add]

lemma coeff (hv : v ≠ 0) (hh : v * v ≠ 1) (x y : A) :
    let a := (v - v⁻¹)⁻¹
    let c := ((v - v⁻¹) * (v - v⁻¹))⁻¹
    let t := v ^ (2 : ℤ)
    Q.add (Q.smul (c * v * t) x) (Q.smul (c * v⁻¹) y) =
      Q.add (Q.add (Q.smul (a * t) x) (Q.smul (a * -1) y))
        (Q.add (Q.smul (c * v) x) (Q.smul (c * v⁻¹ * t) y)) := by
  dsimp only
  rw [Q.add_assoc, ← Q.add_assoc (Q.smul (_ * -1) y), Q.add_comm (Q.smul (_ * -1) y),
    Q.add_assoc (Q.smul (_ * v) x), ← Q.add_assoc, ← Q.add_smul, ← Q.add_smul]
  have h : v ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [sq])
  congr 2 <;> norm_num <;> field_simp <;> ring

lemma cas (Q : ReductiveQGAlg D2 v A) (hv : v ≠ 0) (hh : v * v ≠ 1) :
    CommutesWithAllGens Q (gl2Casimir Q) := by
  let k := ssCoroot D2 0
  have he := moveK Q k _ _ (Q.K_E_conj k 0)
  have hf := moveK Q (cNeg k) _ _ (Q.K_F_conj (cNeg k) 0)
  have nk : cNeg (cNeg k) = k := by funext i; simp [cNeg]
  rw [show cPair k (D2.simpleRoot 0) = 2 by decide, zp] at he
  rw [show -cPair (cNeg k) (D2.simpleRoot 0) = 2 by decide, zp, nk] at hf
  unfold gl2Casimir
  rw [show (⟨0, by omega⟩ : Fin 1) = 0 by rfl]
  unfold k at he hf
  refine ⟨fun m => ?_, fun i => ?_, fun i => ?_⟩
  · have h : Q.mul (Q.K m) (Q.mul (Q.F 0) (Q.E 0)) =
        Q.mul (Q.mul (Q.F 0) (Q.E 0)) (Q.K m) := by
      rw [← Q.mul_assoc, (moveK Q m _ _ (Q.K_F_conj m 0)).1, Q.smul_mul_left,
        Q.mul_assoc, (moveK Q m _ _ (Q.K_E_conj m 0)).1, Q.smul_mul_right,
        Q.smul_smul, zp, zp, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv),
        Q.one_smul, Q.mul_assoc]
    simp only [Q.right_distrib, Q.left_distrib, Q.smul_mul_left, Q.smul_mul_right,
      h, kk Q m]
  · rw [Subsingleton.elim i 0]
    rw [Q.right_distrib, Q.left_distrib, ← Q.mul_assoc (Q.E 0), expandEF Q 0 rfl,
      Q.right_distrib, Q.add_assoc]
    apply congrArg (Q.add _)
    simp only [Q.smul_mul_left, Q.smul_mul_right, Q.right_distrib, Q.left_distrib,
      he.1, he.2, Q.smul_add, Q.smul_smul]
    exact coeff Q hv hh _ _
  · rw [Subsingleton.elim i 0]
    rw [Q.right_distrib, Q.left_distrib, Q.mul_assoc (Q.F 0), expandEF Q 0 rfl,
      Q.left_distrib, Q.add_assoc]
    apply congrArg (Q.add _)
    simp only [Q.smul_mul_left, Q.smul_mul_right, Q.right_distrib, Q.left_distrib,
      hf.1, hf.2, Q.smul_add, Q.smul_smul]
    exact (coeff Q hv hh _ _).symm

lemma serre (hv : v ≠ 0) (hh : v * v ≠ 1) (a b c d : Fin r)
    (hab : a ≠ b) (h : b ≠ c ∨ d ≠ a) :
    qSerreExpr (model T hv hh) (single a b 1) (single c d 1) = 0 := by
  let x : M r := single a b 1
  let y : M r := single c d 1
  have xx : x * x = 0 := single_mul_single_of_ne _ _ _ _ (Ne.symm hab) _
  have xyx : x * y * x = 0 := by
    unfold x y
    rcases h with e | e
    · rw [single_mul_single_of_ne _ _ _ _ e, zero_mul]
    · rw [mul_assoc, single_mul_single_of_ne _ _ _ _ e, mul_zero]
  change x * x * y + (-((v + v⁻¹) • (x * y * x)) + y * (x * x)) = 0
  rw [xx, xyx, zero_mul, mul_zero, smul_zero, neg_zero, add_zero, add_zero]

lemma entry (hv : v ≠ 0) (hh : v * v ≠ 1) (m : Cochar r) (i : Fin r) :
    (model T hv hh).K m i i = v ^ m i := diagonal_apply_eq _ _

end OMA.Aux_mo_449132

open OMA.S_mo_449132 OMA.Aux_mo_449132

theorem OMA.solution : type_of% @OMA.S_mo_449132.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r n D v A Q _
    refine ⟨central Q, fun i j => ?_⟩
    rw [← pair]
    exact ⟨Q.K_E_conj _ _, Q.K_F_conj _ _⟩
  · intro r n D v A Q hv
    refine ⟨invK Q, fun i => ?_, fun i j => ?_⟩
    · rw [Q.mul_one, Q.one_mul, Q.add_comm (Q.neg _), Q.add_neg, Q.add_neg]
      exact ⟨rfl, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [← pair]
        exact (moveK Q _ _ _ (Q.K_F_conj _ _)).1
      · rw [← pair]
        exact (moveK Q _ _ _ (Q.K_E_conj _ _)).2
      · unfold cartanEntry
        rw [D.symm i j, zp, zp, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv)]
  · refine ⟨D2, rfl, rfl, rfl, ?_, fun _ _ Q => cas Q, ?_⟩
    · unfold IsCentralCochar
      decide
    intro v hv hh
    refine ⟨model T2 hv hh, mm, fun m => ?_, fun m => ?_, ?_, ?_, ?_⟩
    · rw [entry, zp]
    · rw [entry, zp]
    · rw [entry]
      exact zpow_one v
    · rw [entry]
      exact zpow_one v
    · rw [entry, entry]
      change v ^ (1 : ℤ) ≠ v ^ (0 : ℤ)
      rw [zpow_one, zpow_zero]
      exact fun e => hh (by rw [e, one_mul])
  · refine ⟨D3, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · unfold IsCentralCochar
      decide
    intro v hv hh
    refine ⟨model T3 hv hh, mm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [entry]
      exact zpow_one v
    · rw [entry]
      exact zpow_one v
    · rw [entry]
      exact zpow_one v
    · exact serre T3 hv hh 0 1 1 2 (by decide) (by decide)
    · exact serre T3 hv hh 1 2 0 1 (by decide) (by decide)
    · exact serre T3 hv hh 1 0 2 1 (by decide) (by decide)
    · exact serre T3 hv hh 2 1 1 0 (by decide) (by decide)
