import OMAStatements.S_mo_262955
import Mathlib

-- Problem: mo-262955
-- Upstream: https://mathoverflow.net/questions/262955
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_262955
namespace OMA.Aux_mo_262955

instance (M : IntMod) : Zero M.carrier := ⟨M.zero⟩
instance (M : IntMod) : Add M.carrier := ⟨M.add⟩
instance (M : IntMod) : Neg M.carrier := ⟨M.neg⟩
instance ag (M : IntMod) : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm _ _).trans (M.zero_add x)
  neg_add_cancel x := (M.add_comm _ _).trans (M.add_neg_cancel x)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma ad (M : IntMod) (x y : M.carrier) : M.add x y = x + y := rfl
lemma ze (M : IntMod) : M.zero = (0 : M.carrier) := rfl
lemma ne (M : IntMod) (x : M.carrier) : M.neg x = -x := rfl

variable (L : HTypeLieAlg)

lemma alt (x y : L.V.carrier) : L.bracket y x = -L.bracket x y := by
  have h := L.bracket_self (L.V.add x y)
  rw [L.bracket_add_left, L.bracket_add_right, L.bracket_add_right] at h
  simp only [L.bracket_self, ad, ze,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

lemma bz (x : L.V.carrier) : L.bracket 0 x = 0 := by
  have h := L.bracket_add_left L.V.zero L.V.zero x
  rw [L.V.zero_add, ad] at h
  exact add_left_cancel ((add_zero _).trans h) |>.symm

lemma bn (x y : L.V.carrier) : L.bracket x (-y) = -L.bracket x y := by
  have h := L.bracket_add_right x y (L.V.neg y)
  rw [L.V.add_neg_cancel, alt L L.V.zero x, ze, bz, neg_zero, ad, ne] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)

lemma bs (a : ℤ) (x y : L.V.carrier) :
    L.bracket x (L.V.smul a y) = L.Z.smul a (L.bracket x y) := by
  have h := L.bracket_smul_left a y x
  rw [alt L x _, alt L x y] at h
  have k := L.Z.smul_add a (L.bracket x y) (-L.bracket x y)
  have s := L.Z.smul_add a 0 0
  simp only [ad, add_zero] at s
  have u : L.Z.smul a 0 = 0 := (add_left_cancel ((add_zero _).trans s)).symm
  rw [ad, add_neg_cancel, u, ad, ← h, ← sub_eq_add_neg] at k
  exact (sub_eq_zero.mp k.symm).symm

lemma skew (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) y = -L.ipV x (L.J z y) := by
  have k := L.J_adj z (L.V.add x y) (L.V.add x y)
  rw [L.bracket_self, ← L.bracket_self x, ← L.J_adj, L.J_add_right,
    L.ipV_add_left, L.ipV_symm _ (L.V.add x y), L.ipV_add_left,
    L.ipV_symm (L.J z y) _, L.ipV_add_left, L.ipV_symm x (L.J z x),
    L.ipV_symm y (L.J z x), L.ipV_symm y (L.J z y), L.J_adj z y y,
    L.bracket_self, ← L.bracket_self x, ← L.J_adj] at k
  have d := L.J_adj z x x
  rw [L.bracket_self, L.ipZ_symm] at d
  have e := L.ipZ_add_left L.Z.zero L.Z.zero z
  rw [L.Z.zero_add] at e
  omega

lemma comp (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y := by
  rw [skew, L.J_sq, L.ipV_symm, L.ipV_smul_left, L.ipV_symm y x]
  ring

lemma polar (z w : L.Z.carrier) (x : L.V.carrier) :
    L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) =
      L.V.smul (-(2 * L.ipZ z w)) x := by
  have h := L.J_sq (L.Z.add z w) x
  simp only [L.J_add_left, L.J_add_right, L.J_sq, L.ipZ_add_left] at h
  rw [L.ipZ_symm z (L.Z.add z w), L.ipZ_symm w (L.Z.add z w),
    L.ipZ_add_left, L.ipZ_add_left, L.ipZ_symm w z,
    show -(L.ipZ z z + L.ipZ z w + (L.ipZ z w + L.ipZ w w)) =
      -L.ipZ z z + (-(2 * L.ipZ z w) + -L.ipZ w w) by ring,
    L.V.add_smul, L.V.add_smul] at h
  simp only [ad, add_assoc, add_right_inj] at h
  rw [ad]
  exact add_right_cancel ((add_assoc _ _ _).trans h)

lemma brzero (x : L.V.carrier) : L.bracket x 0 = 0 := by
  rw [alt, bz, neg_zero]

lemma commut (p q : HTypeElem L) :
    hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1)) := by
  have two (x : L.Z.carrier) : L.Z.smul 2 x = x + x := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, L.Z.add_smul, L.Z.one_smul, ad]
  simp only [hComm, hMul, hInv, L.bracket_add_left]
  have bl (x y : L.V.carrier) : L.bracket (-x) y = -L.bracket x y := by
    rw [alt, bn, alt L x y, neg_neg]
  simp only [ad, ne, ze, bn, bl, L.bracket_self, alt L p.1 q.1, two, Prod.mk.injEq]
  constructor <;> abel

def imod (A : Type) [AddCommGroup A] : IntMod where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· • ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ

def model (A : Type) [AddCommGroup A] (f : A → A → ℤ)
    (s : ∀ x y, f x y = f y x) (a : ∀ x y z, f (x+y) z = f x z + f y z)
    (m : ∀ (c : ℤ) x y, f (c • x) y = c * f x y) : HTypeLieAlg where
  V := imod (Fin 0 → ℤ)
  Z := imod A
  ipV := fun _ _ => 0
  ipZ := f
  ipV_symm := by intros; rfl
  ipV_add_left := by intros; rfl
  ipV_smul_left := by intros; rw [mul_zero]
  ipZ_symm := s
  ipZ_add_left := a
  ipZ_smul_left := m
  bracket := fun _ _ => (0 : A)
  bracket_self := by intros; rfl
  bracket_add_left := by intros; exact (zero_add (0 : A)).symm
  bracket_add_right := by intros; exact (zero_add (0 : A)).symm
  bracket_smul_left := by intro c _ _; exact (smul_zero c : c • (0 : A) = 0).symm
  J := fun _ _ => fun _ => 0
  J_add_left := by intros; funext i; exact Fin.elim0 i
  J_add_right := by intros; funext i; exact Fin.elim0 i
  J_smul_right := by intros; funext i; exact Fin.elim0 i
  J_adj := by
    intro z _ _
    change A at z
    rw [s]
    have h := a 0 0 z
    rw [zero_add] at h
    omega
  J_sq := by intros; funext i; exact Fin.elim0 i

def H := model ℤ (· * ·) mul_comm add_mul (by intros; simp [mul_assoc])

def dot (x y : ℤ × ℤ × ℤ) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def Q := model (ℤ × ℤ × ℤ) dot (by intros; unfold dot; ring)
  (by intros; simp [dot]; ring) (by intros; simp [dot]; ring)

lemma posH : IsPosDef H := by
  constructor
  · intro x _; funext i; exact Fin.elim0 i
  · intro x h
    change ℤ at x
    change (x : ℤ) * x = 0 at h
    exact mul_self_eq_zero.mp h

lemma posQ : IsPosDef Q := by
  constructor
  · intro x _; funext i; exact Fin.elim0 i
  · rintro ⟨x,y,z⟩ h
    change x*x + y*y + z*z = 0 at h
    change (x,y,z) = ((0,0,0) : ℤ × ℤ × ℤ)
    simp only [Prod.mk.injEq]
    have a := mul_self_nonneg x
    have b := mul_self_nonneg y
    have c := mul_self_nonneg z
    exact ⟨mul_self_eq_zero.mp (by omega), mul_self_eq_zero.mp (by omega),
      mul_self_eq_zero.mp (by omega)⟩

end OMA.Aux_mo_262955
open OMA.Aux_mo_262955

theorem OMA.solution : type_of% @OMA.S_mo_262955.main := by
  refine ⟨?_, ?_, ?_, H, Q, posH, ?_, posQ, ?_⟩
  · intro L
    refine ⟨skew L, polar L, comp L, ?_⟩
    intro z x
    rw [L.ipZ_symm, ← L.J_adj, comp]
  · intro L
    refine ⟨?_, ?_, commut L, ?_, ?_⟩
    · intro p q r
      simp only [hMul, L.bracket_add_left, L.bracket_add_right]
      simp only [ad, Prod.mk.injEq]
      constructor <;> abel
    · rintro ⟨x,z⟩
      have b : L.bracket (-x) x = 0 := by simp only [alt L x (-x), bn, L.bracket_self, ze, neg_zero]
      simp [hMul, hOne, hInv, ad, ne, ze, bz, brzero, b, bn, L.bracket_self]
    · intro p q r
      rw [commut, commut]
      change (L.V.zero, L.Z.smul 2 (L.bracket 0 r.1)) = (L.V.zero, L.Z.zero)
      rw [bz, show (2 : ℤ) = 1 + 1 by rfl, L.Z.add_smul, L.Z.one_smul, ad, zero_add]
      rfl
    · rintro hp ⟨z,hz⟩ p
      constructor
      · intro h
        have k := congrArg Prod.snd (h (L.J z p.1, L.Z.zero))
        simp only [hMul, ad, ze, zero_add, add_zero, add_right_inj] at k
        have e := congrArg (fun u => L.ipZ z u) k
        change L.ipZ z (L.bracket p.1 (L.J z p.1)) = L.ipZ z (L.bracket (L.J z p.1) p.1) at e
        rw [← L.J_adj, ← L.J_adj, comp, skew, comp] at e
        have d : L.ipZ z z * L.ipV p.1 p.1 = 0 := by omega
        exact hp.1 _ ((mul_eq_zero.mp d).resolve_left (fun f => hz (hp.2 z f)))
      · intro h q
        simp [hMul, h, ad, ze, bz, brzero, add_comm]
  · intro L t p q
    have vr (a : ℤ) (x y : L.V.carrier) :
        L.ipV x (L.V.smul a y) = a * L.ipV x y := by
      rw [L.ipV_symm, L.ipV_smul_left, L.ipV_symm y x]
    have zr (a : ℤ) (x y : L.Z.carrier) :
        L.ipZ x (L.Z.smul a y) = a * L.ipZ x y := by
      rw [L.ipZ_symm, L.ipZ_smul_left, L.ipZ_symm y x]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hDilate, hMul, L.V.smul_add, L.Z.smul_add, L.bracket_smul_left,
        bs, L.Z.mul_smul]
    · simp only [koranyi4, hDilate, L.ipV_smul_left, L.ipZ_smul_left, vr, zr]
      ring
    · have va (x y z : L.V.carrier) :
          L.ipV x (L.V.add y z) = L.ipV x y + L.ipV x z := by
        rw [L.ipV_symm, L.ipV_add_left, L.ipV_symm y x, L.ipV_symm z x]
      simp only [kaplanGrad, koranyi4, L.ipV_add_left, va, L.ipV_smul_left, vr, comp]
      rw [skew L p.2 p.1 p.1]
      ring
  · refine ⟨(1 : ℤ), ?_, ?_⟩
    · exact one_ne_zero (α := ℤ)
    · intro z
      change ℤ at z
      refine ⟨z, ?_⟩
      change z = z • (1 : ℤ)
      simp
  · refine ⟨((1,0,0) : ℤ × ℤ × ℤ), ((0,1,0) : ℤ × ℤ × ℤ),
      ((0,0,1) : ℤ × ℤ × ℤ), rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro a b c
    change a • ((1,0,0) : ℤ × ℤ × ℤ) + b • ((0,1,0) : ℤ × ℤ × ℤ) +
      c • ((0,0,1) : ℤ × ℤ × ℤ) = (0,0,0) → _
    simp [Prod.ext_iff]
