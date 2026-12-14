import OMAStatements.S_mo_379064
import Mathlib

-- Problem: mo-379064
-- Upstream: https://mathoverflow.net/questions/379064
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_379064
open OMA.S_mo_379064 Complex
noncomputable section

def U : Bend
  | (false,true) => 1
  | (true,false) => I
  | _ => 0

def A : Bend
  | (false,true) => -I
  | (true,false) => 1
  | _ => 0

def R (x : ℂ) : Crossing := fun p q =>
  match p, q with
  | (false,false), (false,false) => x
  | (true,true), (true,true) => x
  | (false,true), (false,true) => 2*x
  | (false,true), (true,false) => I*x
  | (true,false), (false,true) => I*x
  | _, _ => 0

def S (x : ℂ) : Crossing := fun p q =>
  match p, q with
  | (false,false), (false,false) => I*x
  | (true,true), (true,true) => I*x
  | (true,false), (true,false) => 2*I*x
  | (false,true), (true,false) => x
  | (true,false), (false,true) => x
  | _, _ => 0

abbrev T := Matrix Triple Triple ℂ

lemma leftMul (M : T) (B : Crossing) (a b c : Bool) (p : Triple) :
    (onLeft B * M) (a,b,c) p =
    ∑ i : Bool, ∑ j : Bool, B (a,b) (i,j) * M (i,j,c) p := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onLeft, ite_mul]

lemma rightMul (M : T) (B : Crossing) (a b c : Bool) (p : Triple) :
    (onRight B * M) (a,b,c) p =
    ∑ i : Bool, ∑ j : Bool, B (b,c) (i,j) * M (a,i,j) p := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onRight, ite_mul]


lemma braid0 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (false,false,false) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (false,false,false) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R]

lemma braid1 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (false,false,true) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (false,false,true) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R] <;> grind +ring

lemma braid2 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (false,true,false) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (false,true,false) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R]
  grind +ring

lemma braid3 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (false,true,true) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (false,true,true) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R] <;> grind +ring

lemma braid4 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (true,false,false) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (true,false,false) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R]
  grind +ring

lemma braid5 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (true,false,true) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (true,false,true) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R]
  grind +ring

lemma braid6 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (true,true,false) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (true,true,false) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R]
  grind +ring

lemma braid7 (x : ℂ) (p : Triple) :
    (onLeft (R x) * (onRight (R x) * onLeft (R x))) (true,true,true) p =
    (onRight (R x) * (onLeft (R x) * onRight (R x))) (true,true,true) p := by
  have hi := I_sq
  simp only [leftMul, rightMul, Fintype.sum_bool, R, zero_mul, zero_add, add_zero]
  rcases p with ⟨_|_, _|_, _|_⟩ <;> simp [onLeft, onRight, R]

lemma braid (x : ℂ) :
    onLeft (R x) * onRight (R x) * onLeft (R x) =
    onRight (R x) * onLeft (R x) * onRight (R x) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc (onRight _)]
  ext ⟨a,b,c⟩ p
  cases a <;> cases b <;> cases c
  · exact braid0 x p
  · exact braid1 x p
  · exact braid2 x p
  · exact braid3 x p
  · exact braid4 x p
  · exact braid5 x p
  · exact braid6 x p
  · exact braid7 x p

lemma sl : snakeLeft U A = 1 := by
  have hi := I_sq
  ext a b
  cases a <;> cases b <;>
    simp [snakeLeft, A, U]

lemma sr : snakeRight U A = 1 := by
  have hi := I_sq
  ext a b
  cases a <;> cases b <;>
    simp [snakeRight, A, U]

lemma cl (x : ℂ) : capLeft A (R x) = capRight A (S x) := by
  have hi := I_sq
  ext a ⟨b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [capLeft, capRight, A, R, S] <;> grind +ring

lemma cr (x : ℂ) : capLeft A (S x) = capRight A (R x) := by
  have hi := I_sq
  ext a ⟨b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [capLeft, capRight, A, R, S] <;> grind +ring

lemma lr (x : ℂ) : curlLeft U A (R x) = (I*x) • (1 : Matrix Bool Bool ℂ) := by
  have hi := I_sq
  ext a b
  cases a <;> cases b <;>
    simp [curlLeft, A, U, R, Matrix.smul_apply]
  grind +ring

lemma rr (x : ℂ) : curlRight U A (R x) = (I*x) • (1 : Matrix Bool Bool ℂ) := by
  have hi := I_sq
  ext a b
  cases a <;> cases b <;>
    simp [curlRight, A, U, R, Matrix.smul_apply]
  grind +ring

lemma ls (x : ℂ) : curlLeft U A (S x) = x • (1 : Matrix Bool Bool ℂ) := by
  have hi := I_sq
  ext a b
  cases a <;> cases b <;>
    simp [curlLeft, A, U, S, Matrix.smul_apply] <;> grind +ring

lemma rs (x : ℂ) : curlRight U A (S x) = x • (1 : Matrix Bool Bool ℂ) := by
  have hi := I_sq
  ext a b
  cases a <;> cases b <;>
    simp [curlRight, A, U, S, Matrix.smul_apply] <;> grind +ring

lemma invR (x : ℂ) (hx : x^2 = -I) : R x * S x = 1 := by
  have hi := I_sq
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, R, S] <;> grind +ring

lemma invS (x : ℂ) (hx : x^2 = -I) : S x * R x = 1 := by
  have hi := I_sq
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, R, S] <;> grind +ring

lemma skein (x : ℂ) : R x + S x = (I*x+x) • (1 + cupCap U A) := by
  have hi := I_sq
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.add_apply, cupCap, A, U, R, S, Matrix.smul_apply] <;> grind +ring

lemma loop_zero : loop U A = 0 := by
  simp [loop, Fintype.sum_prod_type, U, A]

end
end OMA.Aux_mo_379064

open OMA.Aux_mo_379064 OMA.S_mo_379064 Complex

theorem OMA.solution : type_of% @OMA.S_mo_379064.main := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-I) (n := 2) (by decide)
  have hi := I_sq
  have ht : I*x ≠ 0 := by grind +ring
  have hz : I*x+x ≠ 0 := by grind +ring
  have hinv : (I*x)⁻¹ = x := by
    apply inv_eq_of_mul_eq_one_right
    grind +ring
  refine ⟨I*x+x, I*x, 0, U, A, R x, S x, hz, ht, ?_, sl, sr, cl x, cr x,
    lr x, rr x, ?_, ?_, invR x hx, invS x hx, braid x, skein x, loop_zero, ?_⟩
  · rw [hinv, div_self hz, sub_self]
  · rw [hinv, ls]
  · rw [hinv, rs]
  · intro a h
    have e := congrArg (fun M : Crossing => M (false,true) (true,false)) h
    apply ht
    simpa [R] using e
