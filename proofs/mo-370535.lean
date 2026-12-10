import OMAStatements.S_mo_370535
import Mathlib

-- Problem: mo-370535
-- Upstream: https://mathoverflow.net/questions/370535
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_370535
open OMA.S_mo_370535
open scoped BigOperators Matrix

theorem sum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

theorem mul_eq {m n p : Nat} (A : Matrix (Fin m) (Fin n) Int)
    (B : Matrix (Fin n) (Fin p) Int) (i j) :
    matMul A B i j = (A * B) i j := by
  exact sum_eq _

theorem delta_eq {n : Nat} (i j : Fin n) :
    kronDelta i j = (1 : Matrix (Fin n) (Fin n) Int) i j := by
  simp [kronDelta, Matrix.one_apply, Fin.ext_iff]

theorem trace_eq {n : Nat} (A : Matrix (Fin n) (Fin n) Int) :
    matTrace A = Matrix.trace A := sum_eq _

def C (L : CartanLattice) : Matrix (Fin L.rank) (Fin L.rank) Int := L.cartan
def D (L : CartanLattice) : Matrix (Fin L.rank) (Fin L.rank) Int := L.cartanInv
def F (L : CartanLattice) : Matrix (Fin L.rank) (Fin L.rank) Int := coxeterMat L

theorem cd (L : CartanLattice) : C L * D L = 1 := by
  ext i j
  rw [← mul_eq, ← delta_eq]
  exact L.mul_inv i j

theorem dc (L : CartanLattice) : D L * C L = 1 := by
  ext i j
  rw [← mul_eq, ← delta_eq]
  exact L.inv_mul i j

theorem f_eq (L : CartanLattice) : F L = -(D L * (C L)ᵀ) := by
  ext i j
  exact congrArg Neg.neg (mul_eq _ _ i j)

theorem cf (L : CartanLattice) : C L * F L = -(C L)ᵀ := by
  rw [f_eq, Matrix.mul_neg, ← Matrix.mul_assoc, cd, Matrix.one_mul]

theorem tr (L : CartanLattice) : coxeterTrace L = Matrix.trace (F L) := trace_eq _

theorem invariant (L1 L2 : CartanLattice) (e : EulerIsometry L1 L2) :
    L1.rank = L2.rank ∧
      (∀ i j : Fin L1.rank,
        matMul L1.cartan (coxeterMat L1) i j = -(matTranspose L1.cartan i j)) ∧
      (∀ i j : Fin L2.rank,
        matMul (matMul e.inv (coxeterMat L1)) e.mat i j = coxeterMat L2 i j) ∧
      coxeterTrace L1 = coxeterTrace L2 := by
  let P : Matrix (Fin L1.rank) (Fin L2.rank) Int := e.mat
  let Q : Matrix (Fin L2.rank) (Fin L1.rank) Int := e.inv
  have pq : P * Q = 1 := by
    ext i j
    rw [← mul_eq, ← delta_eq]
    exact e.mul_inv i j
  have qp : Q * P = 1 := by
    ext i j
    rw [← mul_eq, ← delta_eq]
    exact e.inv_mul i j
  have hC : Pᵀ * C L1 * P = C L2 := by
    ext i j
    rw [← mul_eq]
    have h : (Pᵀ * C L1) = matMul (matTranspose e.mat) L1.cartan := by
      ext a b
      exact (mul_eq _ _ a b).symm
    rw [h]
    exact e.preserves_cartan i j
  have hct : Pᵀ * (C L1)ᵀ * P = (C L2)ᵀ := by
    have h := congrArg Matrix.transpose hC
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h
  have hF : Q * F L1 * P = F L2 := by
    have h : C L2 * (Q * F L1 * P) = C L2 * F L2 := by
      rw [cf, ← hct, ← hC]
      calc
        Pᵀ * C L1 * P * (Q * F L1 * P) =
            Pᵀ * C L1 * (P * Q) * F L1 * P := by simp only [Matrix.mul_assoc]
        _ = -(Pᵀ * (C L1)ᵀ * P) := by
          rw [pq, Matrix.mul_one, Matrix.mul_assoc (Pᵀ) (C L1) (F L1),
            cf, Matrix.mul_neg, Matrix.neg_mul]
    have hh := congrArg (fun X => D L2 * X) h
    simpa only [← Matrix.mul_assoc, dc, Matrix.one_mul] using hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Matrix.trace_mul_comm P Q
    rw [pq, qp, Matrix.trace_one, Matrix.trace_one] at h
    simpa using h
  · intro i j
    change matMul (C L1) (F L1) i j = _
    rw [mul_eq]
    exact congrFun (congrFun (cf L1) i) j
  · intro i j
    have h : matMul e.inv (coxeterMat L1) = Q * F L1 := by
      ext a b
      exact mul_eq _ _ a b
    rw [h]
    change matMul (Q * F L1) P i j = _
    rw [mul_eq]
    exact congrFun (congrFun hF i) j
  · rw [tr, tr, ← hF, Matrix.trace_mul_comm (Q * F L1) P,
      ← Matrix.mul_assoc, pq, Matrix.one_mul]

def kprod {m n : Nat} (A : Matrix (Fin m) (Fin m) Int)
    (B : Matrix (Fin n) (Fin n) Int) : Matrix (Fin (m*n)) (Fin (m*n)) Int :=
  (Matrix.kronecker A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem kprod_eq {m n : Nat} (hn : 0 < n) (A : Matrix (Fin m) (Fin m) Int)
    (B : Matrix (Fin n) (Fin n) Int) (i j) :
    kprod A B i j = kronMat hn A B i j := rfl

theorem kprod_mul {m n : Nat} (A A' : Matrix (Fin m) (Fin m) Int)
    (B B' : Matrix (Fin n) (Fin n) Int) :
    kprod A B * kprod A' B' = kprod (A * A') (B * B') := by
  unfold kprod
  rw [Matrix.submatrix_mul_equiv]
  exact congrArg (fun (M : Matrix (Fin m × Fin n) (Fin m × Fin n) Int) => M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
    (Matrix.mul_kronecker_mul A A' B B').symm

theorem kprod_one {m n : Nat} :
    kprod (1 : Matrix (Fin m) (Fin m) Int) (1 : Matrix (Fin n) (Fin n) Int) = 1 := by
  unfold kprod
  unfold Matrix.kronecker
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem kprod_trans {m n : Nat} (A : Matrix (Fin m) (Fin m) Int)
    (B : Matrix (Fin n) (Fin n) Int) :
    (kprod A B)ᵀ = kprod Aᵀ Bᵀ := rfl

theorem kprod_neg_neg {m n : Nat} (A : Matrix (Fin m) (Fin m) Int)
    (B : Matrix (Fin n) (Fin n) Int) :
    kprod (-A) (-B) = kprod A B := by
  ext i j
  change (- A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1) *
      (- B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) = _
  rw [neg_mul_neg]
  rfl

theorem kprod_trace {m n : Nat} (A : Matrix (Fin m) (Fin m) Int)
    (B : Matrix (Fin n) (Fin n) Int) :
    Matrix.trace (kprod A B) = Matrix.trace A * Matrix.trace B := by
  rw [← Matrix.trace_kronecker]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun i => Matrix.kronecker A B i i)

def tensor (L1 L2 : CartanLattice) : CartanLattice where
  rank := L1.rank * L2.rank
  cartan := kprod (C L1) (C L2)
  cartanInv := kprod (D L1) (D L2)
  mul_inv i j := by
    rw [mul_eq, kprod_mul, cd, cd, kprod_one, delta_eq]
  inv_mul i j := by
    rw [mul_eq, kprod_mul, dc, dc, kprod_one, delta_eq]

theorem tensor_is (L1 L2 : CartanLattice) (h2 : 0 < L2.rank) :
    IsTensorProduct (tensor L1 L2) L1 L2 h2 := ⟨rfl, fun _ _ => rfl⟩

theorem tensor_f (L1 L2 : CartanLattice) :
    F (tensor L1 L2) = - kprod (F L1) (F L2) := by
  rw [f_eq]
  change -(kprod (D L1) (D L2) * (kprod (C L1) (C L2))ᵀ) = _
  rw [kprod_trans, kprod_mul, f_eq L1, f_eq L2, kprod_neg_neg]

theorem tensor_tr (L1 L2 : CartanLattice) :
    coxeterTrace (tensor L1 L2) = -(coxeterTrace L1 * coxeterTrace L2) := by
  rw [tr, tensor_f]
  change Matrix.trace (- kprod (F L1) (F L2)) = _
  rw [Matrix.trace_neg, kprod_trace, tr, tr]

theorem tensor_unique (L L1 L2 : CartanLattice) (h2 : 0 < L2.rank)
    (h : IsTensorProduct L L1 L2 h2) : L = tensor L1 L2 := by
  rcases L with ⟨n, A, B, ab, ba⟩
  obtain ⟨hn, hA⟩ := h
  dsimp at hn
  subst n
  have ha : A = kprod (C L1) (C L2) := by
    funext i j
    exact hA i j
  subst A
  let B' : Matrix (Fin (L1.rank * L2.rank)) (Fin (L1.rank * L2.rank)) Int := B
  have hb : (B : Matrix (Fin (L1.rank * L2.rank)) (Fin (L1.rank * L2.rank)) Int) =
      kprod (D L1) (D L2) := by
    have h1 : B' * kprod (C L1) (C L2) = 1 := by
      ext i j
      rw [← mul_eq, ← delta_eq]
      exact ba i j
    have h2' : kprod (C L1) (C L2) * kprod (D L1) (D L2) = 1 := by
      rw [kprod_mul, cd, cd, kprod_one]
    calc
      B' = B' * 1 := (Matrix.mul_one _).symm
      _ = B' * (kprod (C L1) (C L2) * kprod (D L1) (D L2)) := by rw [h2']
      _ = kprod (D L1) (D L2) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  subst B
  rfl

theorem prime_ind (L : CartanLattice) (hp : IsPrimeNat L.rank) :
    IsDerivedIndecomposable L := by
  rintro ⟨L1, L2, T, h2, a, b, ht, ⟨e⟩⟩
  have hr := (invariant L T e).1
  obtain ⟨ht, _⟩ := ht
  have h := hp.2 L1.rank L2.rank (ht.symm.trans hr.symm)
  omega

theorem decomposable_tr (L : CartanLattice) (h : IsDerivedTensorDecomposable L) :
    ∃ L1 L2 : CartanLattice,
        2 ≤ L1.rank ∧ 2 ≤ L2.rank ∧ L.rank = L1.rank * L2.rank ∧
        coxeterTrace L = -(coxeterTrace L1 * coxeterTrace L2) := by
  obtain ⟨L1, L2, T, h2, a, b, ht, ⟨e⟩⟩ := h
  have he := invariant L T e
  have hu := tensor_unique T L1 L2 h2 ht
  refine ⟨L1, L2, a, b, ?_, ?_⟩
  · rw [he.1, hu]
    rfl
  · rw [he.2.2.2, hu, tensor_tr]

end OMA.Aux_mo_370535

namespace OMA.Aux_mo_370535
open OMA.S_mo_370535
open scoped Matrix

def A2 : CartanLattice where
  rank := 2
  cartan := cartanA2
  cartanInv := !![1, -1; 0, 1]
  mul_inv := by decide
  inv_mul := by decide

def A3 : CartanLattice where
  rank := 3
  cartan := cartanA3
  cartanInv := !![1, -1, 0; 0, 1, -1; 0, 0, 1]
  mul_inv := by decide
  inv_mul := by decide

def D4 : CartanLattice where
  rank := 4
  cartan := cartanD4
  cartanInv := !![1, -1, -1, -1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  mul_inv := by decide
  inv_mul := by decide

def d4iso : EulerIsometry D4 (tensor A2 A2) where
  mat := !![-1, 0, 0, 1; 0, -1, 0, -1; 0, 0, -1, -1; 1, 0, 0, 0]
  inv := !![0, 0, 0, 1; -1, -1, 0, -1; -1, 0, -1, -1; 1, 0, 0, 1]
  mul_inv := by decide
  inv_mul := by decide
  preserves_cartan := by decide

theorem d4dec : IsDerivedTensorDecomposable D4 :=
  ⟨A2, A2, tensor A2 A2, by decide, by decide, by decide,
    tensor_is _ _ (by decide), ⟨d4iso⟩⟩

theorem small_prime (n : Nat) (hn : Nat.Prime n) : IsPrimeNat n := by
  refine ⟨hn.two_le, ?_⟩
  intro a b h
  rcases hn.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with ha | ha
  · exact Or.inl ha
  · right
    rw [ha] at h
    exact (Nat.mul_eq_left hn.ne_zero).mp h

end OMA.Aux_mo_370535

open OMA.S_mo_370535 OMA.Aux_mo_370535 in
theorem OMA.solution : type_of% @OMA.S_mo_370535.main := by
  refine ⟨invariant, ?_, prime_ind, decomposable_tr, ?_⟩
  · intro L1 L2 h2
    refine ⟨tensor L1 L2, tensor_is L1 L2 h2, rfl, ?_, tensor_tr L1 L2⟩
    intro i j
    exact congrFun (congrFun (tensor_f L1 L2) i) j
  · refine ⟨A2, A3, D4, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩,
      ⟨rfl, fun _ _ => rfl⟩, ?_, ?_, d4dec, ?_, ?_, ?_⟩
    · exact prime_ind _ (small_prime 2 (by decide))
    · exact prime_ind _ (small_prime 3 (by decide))
    · decide
    · decide
    · decide
