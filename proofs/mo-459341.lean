import OMAStatements.S_mo_459341
import Mathlib

-- Problem: mo-459341
-- Upstream: https://mathoverflow.net/questions/459341
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_459341
open OMA.S_mo_459341
variable (K : FieldData)

instance ringK : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

lemma ka (a b : K.Carrier) : K.add a b = a + b := rfl
lemma km (a b : K.Carrier) : K.mul a b = a * b := rfl
lemma kn (a : K.Carrier) : K.neg a = -a := rfl
lemma kz : K.zero = 0 := rfl
lemma ko : K.one = 1 := rfl
lemma ks (a b : K.Carrier) : K.sub a b = a - b := rfl

instance nd : NoZeroDivisors K.Carrier where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hi : a * K.inv a = 1 := K.mul_inv_cancel a ha
    calc
      b = a * K.inv a * b := by rw [hi, one_mul]
      _ = a * b * K.inv a := by ring
      _ = 0 := by rw [h, zero_mul]

lemma assocM (A B C : Mat2 K) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [Mat2.mul, ka, km, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma ident (A : Mat2 K) : (Mat2.id K).mul A = A ∧ A.mul (Mat2.id K) = A := by
  simp [Mat2.id, Mat2.mul, ka, km, kz, ko]

lemma irr (l : K.Carrier) (hl : l ≠ K.zero) :
    IsIrreduciblePair K (hypergeomLS K l).M0.mat (hypergeomLS K l).M1.mat := by
  rintro ⟨x,y,a,b,h,hx,hy,_,hb⟩
  simp [hypergeomLS, ka, km, ko, kz] at hx hy hb h
  have yy : y * y = 0 := by linear_combination y * hx - x * hy
  have hy0 := mul_self_eq_zero.mp yy
  have hx0 := h.resolve_right (not_not.mpr hy0)
  rw [hy0, add_zero, mul_zero] at hb
  exact mul_ne_zero hl hx0 hb

lemma cyclic (A B : Mat2 K) : (A.mul B).tr = (B.mul A).tr := by
  simp only [Mat2.tr, Mat2.mul, ka, km]
  ring

lemma glob (l m : K.Carrier) :
    GlobalIso (hypergeomLS K l) (hypergeomLS K m) ↔ l = m := by
  constructor
  · rintro ⟨P,h,g⟩
    have e : ∀ A B : Mat2 K,
        (((P.mat.mul A).mul P.inv).mul ((P.mat.mul B).mul P.inv)).tr =
          (A.mul B).tr := by
      intro A B
      rw [assocM, ← assocM K P.inv, ← assocM K P.inv, P.inv_mul,
        (ident K B).1, cyclic, assocM, ← assocM K P.inv, P.inv_mul,
        (ident K A).1, cyclic]
    have t := e (hypergeomLS K l).M0.mat (hypergeomLS K l).M1.mat
    rw [h,g] at t
    simpa [hypergeomLS, Mat2.mul, Mat2.tr, ka, km, ko, kz] using t.symm
  · rintro rfl
    have i := (ident K (Mat2.id K)).1
    refine ⟨⟨Mat2.id K, Mat2.id K, i, i⟩, ?_, ?_⟩ <;>
      simp only [(ident K _).1, (ident K _).2]

lemma loc (l m : K.Carrier) (hl : l ≠ K.zero) (hm : m ≠ K.zero) :
    SameLocalMonodromyAt01 (hypergeomLS K l) (hypergeomLS K m) := by
  have i := (ident K (Mat2.id K)).1
  have a : l * K.inv l = 1 := K.mul_inv_cancel l hl
  have b : m * K.inv m = 1 := K.mul_inv_cancel m hm
  let D (x y : K.Carrier) : Mat2 K := ⟨x, 0, 0, y⟩
  have u : (D l m).mul (D (K.inv l) (K.inv m)) = Mat2.id K := by
    simp [D, Mat2.mul, Mat2.id, ka, km, ko, kz, a, b]
  have v : (D (K.inv l) (K.inv m)).mul (D l m) = Mat2.id K := by
    simp [D, Mat2.mul, Mat2.id, ka, km, ko, kz, mul_comm (K.inv l) l,
      mul_comm (K.inv m) m, a, b]
  refine ⟨⟨⟨Mat2.id K, Mat2.id K, i, i⟩, ?_⟩, ⟨⟨_, _, u, v⟩, ?_⟩⟩
  · rw [show (GL2.mat (K := K) ⟨_, _, i, i⟩) = Mat2.id K from rfl]
    exact ((congrArg (fun M : Mat2 K => M.mul (Mat2.id K))
      (ident K (hypergeomLS K l).M0.mat).1).trans (ident K _).2)
  · simp [D, hypergeomLS, Mat2.mul, ka, km, ko, kz, mul_assoc, a, b]

lemma poly (x t : K.Carrier) (hx : x ≠ K.zero) :
    CharPolyEval K (hypergeomLS K (katzParam K x)).Minf.mat t =
      K.mul (K.sub t x) (K.sub t (K.inv x)) := by
  have a : x * K.inv x = 1 := K.mul_inv_cancel x hx
  simp only [CharPolyEval, hypergeomLS, Mat2.tr, Mat2.det, katzParam, ka, km, kn, ks, ko]
  linear_combination -a

lemma params (x y : K.Carrier) (hx : x ≠ K.zero) (hy : y ≠ K.zero) :
    GlobalIso (hypergeomLS K (katzParam K x)) (hypergeomLS K (katzParam K y)) ↔
      x = y ∨ x = K.inv y := by
  rw [glob]
  constructor
  · intro h
    have e := poly K x x hx
    rw [h, poly K y x hy] at e
    simpa [ks, km, mul_eq_zero, sub_eq_zero] using e
  · rintro (rfl | h)
    · rfl
    have a : x * K.inv x = 1 := K.mul_inv_cancel x hx
    have b : y * K.inv y = 1 := K.mul_inv_cancel y hy
    have c : K.inv x = y := by
      calc
        K.inv x = (y * K.inv y) * K.inv x := by rw [b, one_mul]
        _ = y := by rw [← h, mul_assoc, a, mul_one]
    unfold katzParam
    rw [c, h, K.add_comm (K.inv y) y]

lemma props (l : K.Carrier) (hl : l ≠ K.zero) :
    IsSL2 (hypergeomLS K l).M0.mat ∧
    IsSL2 (hypergeomLS K l).M1.mat ∧
    IsSL2 (hypergeomLS K l).Minf.mat ∧
    IsUnipotent2 K (hypergeomLS K l).M0.mat ∧
    IsUnipotent2 K (hypergeomLS K l).M1.mat ∧
    IsIrreduciblePair K (hypergeomLS K l).M0.mat (hypergeomLS K l).M1.mat := by
  have hn : (1 : K.Carrier) ≠ 0 := Ne.symm K.zero_ne_one
  have h : l ≠ 0 := hl
  refine ⟨?_, ?_, ?_, ?_, ?_, irr K l hl⟩ <;>
    simp [IsSL2, IsUnipotent2, hypergeomLS, Mat2.det, Mat2.sub, Mat2.add,
      Mat2.neg, Mat2.id, Mat2.mul, Mat2.zero, ks, km, ka, kn, kz, ko, hn, h]

lemma dual (X Y : Mat2 K) :
    DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) ∧
    DualMat2.mul (congK1Embed K X) (congK1Embed K (Mat2.neg X)) = DualMat2.id K := by
  simp [DualMat2.mul, congK1Embed, DualMat2.id, (ident K _).1, (ident K _).2,
    Mat2.add, Mat2.neg, Mat2.zero, ka, kn, kz, add_comm]

end OMA.Aux_mo_459341

open OMA.S_mo_459341 OMA.Aux_mo_459341 in
theorem OMA.solution : type_of% @OMA.S_mo_459341.main := by
  refine ⟨props, loc, glob, poly, params, dual, ?_, ?_⟩
  · rintro K ⟨l,m,hl,hm,ne⟩ G D f r hf hr
    exact ⟨f (hypergeomLS K l), f (hypergeomLS K m),
      fun e => ne ((glob K l m).mp (hf _ _ e)), hr _ _ (loc K l m hl hm)⟩
  · let l := katzParam F7 ⟨2, by decide⟩
    let m := katzParam F7 ⟨3, by decide⟩
    have hl : l ≠ F7.zero := by change (4 : Fin 7) ≠ 0; decide
    have hm : m ≠ F7.zero := by change (6 : Fin 7) ≠ 0; decide
    refine ⟨irr F7 l hl, irr F7 m hm, loc F7 l m hl hm, fun e => ?_⟩
    have ne : l ≠ m := by change (4 : Fin 7) ≠ 6; decide
    exact ne ((glob F7 l m).mp e)
