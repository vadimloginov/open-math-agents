import OMAStatements.S_mo_284298
import Mathlib

-- Problem: mo-284298
-- Upstream: https://mathoverflow.net/questions/284298
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_284298
open OMA.S_mo_284298
variable (K : OMA.S_mo_284298.Field)

lemma az (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

lemma mz (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.left_distrib, K.zero_add]
  have e := congrArg (fun x => K.add x (K.neg (K.mul a K.zero))) h
  rw [K.add_assoc, K.add_neg, az] at e
  exact e.symm

lemma zm (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mz]

lemma mo (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

def s : Fin 4 → Int := ![0,0,1,0]

lemma fw (m : Nat) (hm : 4 ≤ m) :
    let x := iterMap coxeterMap m s
    0 ≤ x 0 ∧ x 3 ≤ x 1 ∧ x 3 < x 2 ∧ 0 ≤ x 3 ∧ x 2 < x 0 + x 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    change let x := iterMap coxeterMap m s
           0 ≤ 2*x 1 - x 3 ∧ x 1 + x 2 - x 3 ≤ x 0 + 2*x 1 + x 2 - 2*x 3 ∧
           x 1 + x 2 - x 3 < x 0 + 2*x 1 - x 3 ∧ 0 ≤ x 1 + x 2 - x 3 ∧
           x 0 + 2*x 1 - x 3 < 2*x 1 - x 3 + (x 0 + 2*x 1 + x 2 - 2*x 3)
    dsimp only at ih ⊢
    omega

lemma bw (m : Nat) (hm : 2 ≤ m) :
    let x := iterMap coxeterInv m s
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ 0 < x 3 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    simp only [iterMap, coxeterInv, Fin.isValue] at *
    omega

def M : Q4Rep K where
  dim := ![0,0,1,0]
  f02 := fun _ _ => K.zero
  f12 := fun _ _ => K.zero
  f13 := fun _ _ => K.zero
  f23 := fun _ _ => K.zero

def A : Q4Rep K where
  dim := ![0,1,0,1]
  f02 := fun _ _ => K.zero
  f12 := fun _ _ => K.zero
  f13 := fun _ _ => K.one
  f23 := fun _ _ => K.zero

def B : Q4Rep K where
  dim := ![1,0,1,0]
  f02 := fun _ _ => K.one
  f12 := fun _ _ => K.zero
  f13 := fun _ _ => K.zero
  f23 := fun _ _ => K.zero

def C : Q4Rep K where
  dim := ![0,2,1,1]
  f02 := fun _ _ => K.zero
  f12 := fun _ j => if j.val = 1 then K.one else K.zero
  f13 := fun _ j => if j.val = 0 then K.one else K.zero
  f23 := fun _ _ => K.one

def r1 : RepHom K (projRep K 3) (projRep K 2) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm23 := by funext i j; change Fin 0 at j; exact Fin.elim0 j

def r2 : RepHom K (projRep K 2) (M K) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i


def r3 : RepHom K (A K) (injRep K 3) where
  map := fun v i j => if i.val = 0 then K.one else K.zero
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [A, injRep, matMul, sumFin, K.one_mul, mo, K.zero_add]
  comm13 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [A, injRep, matMul, sumFin, K.one_mul, az, K.zero_add, mz]
  comm23 := by funext i j; change Fin 0 at j; exact Fin.elim0 j

def r4 : RepHom K (injRep K 3) (injRep K 2) where
  map := fun v i j => if v.val ≠ 1 ∨ j.val = 1 then K.one else K.zero
  comm02 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [injRep, matMul, sumFin, K.one_mul, az]
  comm12 := by funext i j; change Fin 1 at i; change Fin 2 at j; fin_cases i; fin_cases j <;> simp [injRep, matMul, sumFin, K.one_mul, az, K.zero_add]
  comm13 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i

def r5 : RepHom K (projRep K 2) (projRep K 1) where
  map := fun v i j => if v.val ≠ 3 ∨ i.val = 1 then K.one else K.zero
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm23 := by funext i j; change Fin 2 at i; change Fin 1 at j; fin_cases i <;> fin_cases j <;> simp [projRep, matMul, sumFin, K.one_mul, mo, az, K.zero_add]

def r6 : RepHom K (projRep K 1) (A K) where
  map := fun v i j => if j.val = 0 then K.one else K.zero
  comm02 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm12 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm13 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [A, projRep, matMul, sumFin, K.one_mul, az, K.zero_add, mz]
  comm23 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [A, projRep, matMul, sumFin, K.one_mul, mo, K.zero_add]

def r7 : RepHom K (B K) (injRep K 2) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [B, injRep, matMul, sumFin, K.one_mul, az]
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i

def r8 : RepHom K (injRep K 2) (injRep K 1) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm12 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm13 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i

def r9 : RepHom K (projRep K 3) (projRep K 0) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm23 := by funext i j; change Fin 0 at j; exact Fin.elim0 j

def r10 : RepHom K (projRep K 0) (B K) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [B, projRep, matMul, sumFin, K.one_mul, az]
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i

def r11 : RepHom K (C K) (injRep K 3) where
  map := fun v i j => if i.val = j.val then K.one else K.zero
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 1 at i; change Fin 2 at j; fin_cases i; fin_cases j <;> simp [C, injRep, matMul, sumFin, K.one_mul, mo, az, K.zero_add, mz]
  comm13 := by funext i j; change Fin 1 at i; change Fin 2 at j; fin_cases i; fin_cases j <;> simp [C, injRep, matMul, sumFin, K.one_mul, mo, az, K.zero_add, mz]
  comm23 := by funext i j; change Fin 1 at i; change Fin 1 at j; fin_cases i; fin_cases j; simp [C, injRep, matMul, sumFin, K.one_mul, az]

def r12 : RepHom K (injRep K 3) (injRep K 0) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm12 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm13 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i

def inc : RepHom K (M K) (B K) where
  map := fun _ _ _ => K.one
  comm02 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm12 := by funext i j; change Fin 0 at j; exact Fin.elim0 j
  comm13 := by funext i j; change Fin 0 at i; exact Fin.elim0 i
  comm23 := by funext i j; change Fin 0 at i; exact Fin.elim0 i

lemma ex1 : IsExact3 K (r1 K) (r2 K) := by
  intro v
  fin_cases v <;> simp [r1, r2, funext_iff, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, matVec, M, projRep, sumFin, K.one_mul, az]
  all_goals have hn : Nonempty K.Carrier := ⟨K.zero⟩; simp [hn, eq_comm]

lemma ex3 : IsExact3 K (r3 K) (r4 K) := by
  intro v
  fin_cases v <;> simp [r3, r4, funext_iff, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, matVec, A, injRep, sumFin, K.one_mul, az, K.zero_add, zm]
  all_goals have hn : Nonempty K.Carrier := ⟨K.zero⟩; simp [hn, eq_comm]

lemma ex5 : IsExact3 K (r5 K) (r6 K) := by
  intro v
  fin_cases v <;> simp [r5, r6, funext_iff, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, matVec, A, projRep, sumFin, K.one_mul, az, K.zero_add, zm]
  all_goals have hn : Nonempty K.Carrier := ⟨K.zero⟩; simp [hn, eq_comm]

lemma ex7 : IsExact3 K (r7 K) (r8 K) := by
  intro v
  fin_cases v <;> simp [r7, r8, funext_iff, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, matVec, B, injRep, sumFin, K.one_mul, az]
  all_goals have hn : Nonempty K.Carrier := ⟨K.zero⟩; simp [hn, eq_comm]

lemma ex9 : IsExact3 K (r9 K) (r10 K) := by
  intro v
  fin_cases v <;> simp [r9, r10, funext_iff, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, matVec, B, projRep, sumFin, K.one_mul, az]
  all_goals have hn : Nonempty K.Carrier := ⟨K.zero⟩; simp [hn, eq_comm]

lemma ex11 : IsExact3 K (r11 K) (r12 K) := by
  intro v
  fin_cases v <;> simp [r11, r12, funext_iff, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, matVec, C, injRep, sumFin, K.one_mul, az, K.zero_add, zm]
  all_goals have hn : Nonempty K.Carrier := ⟨K.zero⟩; simp [hn, eq_comm]

lemma entries {p q : Nat} {a b : Mat K p q} (h : a = b) : ∀ i j, a i j = b i j := by rw [h]; intros; rfl

lemma brickM : IsBrick K (M K) := by
  refine ⟨⟨2, by exact Nat.zero_lt_one⟩, fun h => ⟨h.map 2 ⟨0,Nat.zero_lt_one⟩ ⟨0,Nat.zero_lt_one⟩, ?_⟩⟩
  intro v
  fin_cases v <;> simp [M, Fin.forall_fin_succ]

lemma brickA : IsBrick K (A K) := by
  refine ⟨⟨3, by exact Nat.zero_lt_one⟩, fun h => ⟨h.map 3 ⟨0,Nat.zero_lt_one⟩ ⟨0,Nat.zero_lt_one⟩, ?_⟩⟩
  have e := entries K h.comm13
  simp [A, Fin.forall_fin_succ, matMul, sumFin, K.one_mul, mo, az] at e
  intro v
  fin_cases v <;> simp [A, Fin.forall_fin_succ, e]

lemma brickB : IsBrick K (B K) := by
  refine ⟨⟨2, by exact Nat.zero_lt_one⟩, fun h => ⟨h.map 2 ⟨0,Nat.zero_lt_one⟩ ⟨0,Nat.zero_lt_one⟩, ?_⟩⟩
  have e := entries K h.comm02
  simp [B, Fin.forall_fin_succ, matMul, sumFin, K.one_mul, mo, az] at e
  intro v
  fin_cases v <;> simp [B, Fin.forall_fin_succ, e]

lemma brickC : IsBrick K (C K) := by
  refine ⟨⟨3, by exact Nat.zero_lt_one⟩, fun h => ⟨h.map 3 ⟨0,Nat.zero_lt_one⟩ ⟨0,Nat.zero_lt_one⟩, ?_⟩⟩
  have e := entries K h.comm12
  have f := entries K h.comm13
  have g := entries K h.comm23
  simp [C, Fin.forall_fin_succ, matMul, sumFin, K.one_mul, mo, az, mz, zm, K.zero_add] at e f g
  intro v
  fin_cases v <;> simp [C, Fin.forall_fin_succ, e, f, g]

lemma noA : ¬ HasNonzeroHom K (M K) (A K) := by
  rintro ⟨h,v,i,j,ne⟩
  revert i j
  fin_cases v <;> simp [M,A]

lemma noC : ¬ HasNonzeroHom K (M K) (C K) := by
  rintro ⟨h,v,i,j,ne⟩
  have e := entries K h.comm23
  simp [M, C, Fin.forall_fin_succ, matMul, sumFin, K.one_mul, az] at e
  revert i j
  fin_cases v <;> simp [M,C,Fin.forall_fin_succ,e]

lemma regular (m : Nat) :
    (∀ v, 0 ≤ iterMap coxeterMap m s v) ∧
    (∀ v, 0 ≤ iterMap coxeterInv m s v) ∧
    0 < iterMap coxeterMap m s 0 + iterMap coxeterMap m s 1 +
        iterMap coxeterMap m s 2 + iterMap coxeterMap m s 3 ∧
    0 < iterMap coxeterInv m s 0 + iterMap coxeterInv m s 1 +
        iterMap coxeterInv m s 2 + iterMap coxeterInv m s 3 := by
  by_cases hm : 4 ≤ m
  · have h := fw m hm
    have i := bw m (by omega)
    have nn (x : Fin 4 → Int) (a : 0 ≤ x 0) (b : 0 ≤ x 1) (c : 0 ≤ x 2) (d : 0 ≤ x 3) : ∀ v, 0 ≤ x v := by
      intro v
      fin_cases v
      · exact a
      · exact b
      · exact c
      · exact d
    exact ⟨nn _ (by omega) (by omega) (by omega) (by omega),
      nn _ (by omega) (by omega) (by omega) (by omega), by omega, by omega⟩
  · interval_cases m <;> decide

lemma positive (m : Nat) (hm : 4 ≤ m) : 0 < eulerForm s (iterMap coxeterMap m s) := by
  have h := (fw m hm).2.2.1
  have eq (y : Fin 4 → Int) : eulerForm s y = y 2 - y 3 := by
    norm_num [eulerForm,s,wildQ4Arrows]
    change 1 * y 2 + 0 * y 3 - 1 * y 3 = y 2 - y 3
    ring
  rw [eq]
  exact sub_pos.mpr h

end OMA.Aux_mo_284298

open OMA.S_mo_284298 OMA.Aux_mo_284298

theorem OMA.solution : type_of% @OMA.S_mo_284298.main := by
  refine ⟨⟨![1,2,2,2], by decide⟩, ?_, ?_, ?_⟩
  · intro x
    constructor <;> funext i <;> fin_cases i <;> simp [coxeterMap, coxeterInv] <;> ring
  · intro x y
    norm_num [eulerForm, wildQ4Arrows, coxeterMap]
    ring
  intro K
  have ds : dimVec (M K) = s := by funext i; fin_cases i <;> rfl
  refine ⟨M K, A K, B K, C K, rfl, brickM K, rfl, by rw [ds]; exact regular,
    ⟨3, 2, r1 K, r2 K, r3 K, r4 K, ex1 K, ex3 K⟩,
    ⟨2, 1, r5 K, r6 K, r7 K, r8 K, ex5 K, ex7 K⟩,
    ⟨3, 0, r9 K, r10 K, r11 K, r12 K, ex9 K, ex11 K⟩,
    brickA K, brickB K, brickC K, ?_, ?_, ?_, noA K,
    ⟨inc K, 2, ⟨0,Nat.zero_lt_one⟩, ⟨0,Nat.zero_lt_one⟩, K.zero_ne_one.symm⟩,
    rfl, noC K, by rw [ds]; exact positive⟩
  all_goals funext i; fin_cases i <;> rfl
