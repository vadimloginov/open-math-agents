import OMAStatements.S_mo_431160
import Mathlib

-- Problem: mo-431160
-- Upstream: https://mathoverflow.net/questions/431160
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_431160
open OMA.S_mo_431160

variable (C : CommRingData)

abbrev ringData : CommRing C.R :=
  letI : Add C.R := ⟨C.add⟩
  letI : Mul C.R := ⟨C.mul⟩
  letI : Neg C.R := ⟨C.neg⟩
  letI : Zero C.R := ⟨C.zero⟩
  letI : One C.R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add C.add_left_neg C.mul_assoc
    C.mul_comm C.one_mul C.left_distrib

section
local instance cr : CommRing C.R := ringData C

lemma addE : C.add = (· + ·) := rfl
lemma mulE : C.mul = (· * ·) := rfl
lemma negE : C.neg = Neg.neg := rfl
lemma zeroE : C.zero = 0 := rfl
lemma oneE : C.one = 1 := rfl

lemma sumE (n : ℕ) (g : Fin n → C.R) : sumFin C n g = ∑ i, g i := by
  induction n with
  | zero => simp [sumFin, zeroE]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

variable {C} {m : ℕ} (f : MonicPoly C m)

lemma shift (j : Fin (m+1)) (k : ℕ) (h : j.val + k ≤ m) :
    mulXPow f k (basisVec C m j) = basisVec C m ⟨j.val + k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mulXPow, ih (by omega)]
    funext i
    have hn : m ≠ j.val + k := by omega
    simp only [mulX, basisVec, hn, if_false, mulE, zeroE, zero_mul, negE, neg_zero,
      addE, add_zero]
    split_ifs <;> first | rfl | omega

lemma dual : IsBijectiveIso (dualMap f) := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) C.R :=
    Matrix.of fun i j => mulXPow f j.val (basisVec C m i.rev) (Fin.last m)
  have entry (i j : Fin (m+1)) (h : j ≤ i) :
      M i j = if j = i then 1 else 0 := by
    change mulXPow f j.val (basisVec C m i.rev) (Fin.last m) = _
    rw [shift f _ _ (by simp only [Fin.val_rev]; omega)]
    simp only [basisVec, Fin.val_last, Fin.val_rev, oneE, zeroE]
    split_ifs <;> first | rfl | omega
  have ht : M.IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [entry i j h.le, if_neg h.ne]
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular ht]
    simp [fun i => entry i i le_rfl]
  have eq (a : QuotRingVec C m) (i : Fin (m+1)) :
      dualMap f a i = M.mulVec a i.rev := by
    simp only [dualMap, resPairing, resInf, mulB, sumE, mulE, Matrix.mulVec,
      dotProduct, M, Matrix.of_apply, Fin.rev_rev]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  obtain ⟨u, rfl'⟩ := hu
  refine ⟨fun b => (↑(u⁻¹) : Matrix (Fin (m+1)) (Fin (m+1)) C.R).mulVec (fun i => b i.rev), ?_, ?_⟩
  · intro a
    simp only [eq, Fin.rev_rev, ← rfl', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro b
    funext i
    simp only [eq, ← rfl', Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Fin.rev_rev]

lemma quad (f : MonicPoly C 1) (a : QuotRingVec C 1) :
    traceB f a = resPairing f a (derivQuad f) := by
  simp [traceB, resPairing, resInf, mulB, sumFin, mulXPow, mulX, basisVec,
    derivQuad, addE, mulE, negE, zeroE, oneE]
  ring

lemma cubic (f : MonicPoly C 2) (a : QuotRingVec C 2) :
    traceB f a = resPairing f a (derivCubic f) := by
  simp [traceB, resPairing, resInf, mulB, sumFin, mulXPow, mulX, basisVec,
    derivCubic, addE, mulE, negE, zeroE, oneE]
  ring
end

abbrev V := Fin 2 → ℤ

abbrev P (a b : V) : V := mulB polySqrtNeg5 a b

def N (a : V) : ℤ := (a 0 : ℤ)^2 + 5 * (a 1 : ℤ)^2

lemma prod0 (a b : V) : P a b 0 =
    (a 0 : ℤ) * b 0 - 5 * a 1 * b 1 := by
  change (0 : ℤ) + a 0 * b 0 + a 1 * (-(b 1 * (5 : ℤ))) = _
  ring

lemma prod1 (a b : V) : P a b 1 =
    (a 0 : ℤ) * b 1 + a 1 * b 0 := by
  change (0 : ℤ) + a 0 * b 1 + a 1 * (b 0 + -(b 1 * (0 : ℤ))) = _
  ring

lemma divides (a b : V) : N a ∣ N (P a b) := by
  use N b
  unfold N
  rw [prod0, prod1]
  ring

lemma ideal : ¬ ∃ g : V, ∀ w : V,
    InIdeal2OnePlusX w ↔ ∃ q : V, P g q = w := by
  rintro ⟨g, hg⟩
  let e : V := fun i => if i.val = 0 then (1 : ℤ) else 0
  let z : V := fun _ => (0 : ℤ)
  let t : V := fun i => if i.val = 0 then (2 : ℤ) else 0
  let s : V := fun _ => (1 : ℤ)
  have gen (r u : V) : N g ∣ N (fun i =>
      (P t r i : ℤ) + P s u i) := by
    obtain ⟨q, hq⟩ := (hg _).mp (show InIdeal2OnePlusX
      (fun i => (P t r i : ℤ) + P s u i) from
        ⟨r, u, fun _ => rfl⟩)
    rw [← hq]
    exact divides g q
  have h4 : N g ∣ 4 := gen e z
  have h6 : N g ∣ 6 := gen z e
  have h2 : N g ∣ 2 := by simpa using dvd_sub h6 h4
  have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h2
  unfold N at bound
  obtain ⟨r, u, hu⟩ := (hg (P g e)).mpr ⟨e, rfl⟩
  change V at r u
  have h (i : Fin 2) : (P t r i : ℤ) + P s u i =
      P g e i := hu i
  have h0 := h 0
  have h1 := h 1
  rw [prod0, prod0, prod0] at h0
  rw [prod1, prod1, prod1] at h1
  change (2 : ℤ) * r 0 - 5 * 0 * r 1 + (1 * u 0 - 5 * 1 * u 1) =
    (g 0 : ℤ) * 1 - 5 * g 1 * 0 at h0
  change (2 : ℤ) * r 1 + 0 * r 0 + (1 * u 1 + 1 * u 0) =
    (g 0 : ℤ) * 0 + g 1 * 1 at h1
  have b1 : (g 1 : ℤ) = 0 := by
    by_contra hn
    have hd : g 1 ≤ -1 ∨ 1 ≤ g 1 := by omega
    rcases hd with hd | hd <;> nlinarith [sq_nonneg (g 0 : ℤ)]
  have b0 : -1 ≤ (g 0 : ℤ) ∧ (g 0 : ℤ) ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (g 1 : ℤ)]
  have bg : (g 0 : ℤ) = 0 := by omega
  unfold N at h2
  simp [bg, b1] at h2

end OMA.Aux_mo_431160

open OMA.S_mo_431160 OMA.Aux_mo_431160

theorem OMA.solution : type_of% @OMA.S_mo_431160.main := by
  refine ⟨?_, fun _ _ f => dual f, fun _ => quad, fun _ => cubic, dual _, ideal⟩
  intro C m
  refine ⟨?_, fun r => ⟨fun _ => r, rfl⟩, ?_⟩
  · intro a b h
    funext i
    simpa [inclReg, i.isLt] using congrFun h i.castSucc
  · intro v
    constructor
    · intro h
      refine ⟨fun i => v i.castSucc, ?_⟩
      funext i
      unfold inclReg
      split
      · rfl
      · have hi : i = Fin.last m := Fin.ext (by simp; omega)
        subst i
        exact h.symm
    · rintro ⟨g, rfl⟩
      simp [resInf, inclReg]
