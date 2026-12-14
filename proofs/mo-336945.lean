import OMAStatements.S_mo_336945
import Mathlib

-- Problem: mo-336945
-- Upstream: https://mathoverflow.net/questions/336945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_336945
open OMA.S_mo_336945
noncomputable section
open Classical
variable (K : DiffField)

local instance fld : Field K.F :=
  letI : Add K.F := ⟨K.add⟩
  letI : Mul K.F := ⟨K.mul⟩
  letI : Neg K.F := ⟨K.neg⟩
  letI : Zero K.F := ⟨K.zero⟩
  letI : One K.F := ⟨K.one⟩
  letI : Inv K.F := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  Field.ofMinimalAxioms K.F K.add_assoc K.zero_add
    (fun x => (K.add_comm _ _).trans (K.add_neg x))
    K.mul_assoc K.mul_comm K.one_mul
    (fun x hx => by
      change K.mul x (if x = K.zero then K.zero else K.inv x) = K.one
      change x ≠ K.zero at hx
      rw [if_neg hx]
      exact K.mul_inv x hx)
    (if_pos rfl) K.mul_add ⟨_, _, K.one_ne_zero⟩

lemma az : K.zero = 0 := rfl
lemma ao : K.one = 1 := rfl
lemma aa (a b : K.F) : K.add a b = a + b := rfl
lemma am (a b : K.F) : K.mul a b = a * b := rfl
lemma an (a : K.F) : K.neg a = -a := rfl
lemma ai {a : K.F} (h : a ≠ 0) : K.inv a = a⁻¹ := (if_neg h).symm
lemma atwo : twoF K = 2 := (one_add_one_eq_two : (1 : K.F) + 1 = 2)
lemma afour : fourF K = 4 := by rw [fourF, am, atwo]; norm_num
local instance twoNZ : NeZero (2 : K.F) := ⟨(atwo K) ▸ K.two_ne_zero⟩
lemma da (x y : K.F) : K.D (x + y) = K.D x + K.D y := K.D_add x y
lemma dm (x y : K.F) : K.D (x * y) = K.D x * y + x * K.D y := K.D_mul x y
lemma dz : K.D 0 = 0 := by simpa using (da K 0 0)
lemma do1 : K.D 1 = 0 := by simpa using (dm K 1 1)
lemma dt : K.D 2 = 0 := by rw [← one_add_one_eq_two, da, do1, add_zero]
lemma df : K.D 4 = 0 := by
  rw [show (4 : K.F) = 2 * 2 by norm_num, dm, dt, zero_mul, mul_zero, add_zero]
lemma dn (x : K.F) : K.D (-x) = -K.D x := by
  symm
  apply neg_eq_of_add_eq_zero_right
  rw [← da, add_neg_cancel, dz]
lemma di (x : K.F) : K.D x⁻¹ = -(K.D x) / x ^ 2 := by
  by_cases h : x = 0
  · simp [h, dz]
  have e := dm K x x⁻¹
  rw [mul_inv_cancel₀ h, do1] at e
  field_simp at e ⊢
  linear_combination -e

lemma normal (a b r : K.F) (h : r ≠ K.zero) :
    IsODE2Sol K a b r ↔ IsRiccatiSol K (normalFormR K a b)
      (K.add (divF K (K.D r) r) (divF K a (twoF K))) := by
  change r ≠ 0 at h
  have ht : (2 : K.F) ≠ 0 := NeZero.ne _
  have hf : (4 : K.F) ≠ 0 := by rw [show (4 : K.F) = 2 * 2 by norm_num]; exact mul_ne_zero ht ht
  simp only [IsODE2Sol, IsRiccatiSol, normalFormR, subF, divF, aa, am, an, az,
    atwo, afour, ai K h, ai K ht, ai K hf, da, dm, di, dt]
  rw [show (4 : K.F) = 2 * 2 by norm_num]
  field_simp
  constructor <;> intro e
  · linear_combination 4 * r * e
  · apply mul_left_cancel₀ (mul_ne_zero hf h)
    linear_combination e

lemma prodSol (R u v : K.F) (hu : IsODE2Sol K K.zero (K.neg R) u)
    (hv : IsODE2Sol K K.zero (K.neg R) v) : IsSym2Sol K R (K.mul u v) := by
  simp only [IsODE2Sol, az, aa, am, an, zero_mul, add_zero, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero] at hu hv
  simp only [IsSym2Sol, subF, aa, am, an, az, afour, atwo, dm, da, hu, hv]
  ring

lemma invariant (R P : K.F) (h : IsSym2Sol K R P) :
    K.D (wronskianSq K R P) = K.zero := by
  simp only [IsSym2Sol, wronskianSq, subF, aa, am, an, az, afour, atwo, da, dm,
    dn, dt, df] at h ⊢
  linear_combination -2 * P * h

lemma root (R P W : K.F) (hp : P ≠ K.zero) (hw : K.mul W W = wronskianSq K R P)
    (hd : K.D W = K.zero) :
    IsRiccatiSol K R (divF K (K.add (K.D P) W) (K.mul (twoF K) P)) := by
  change P ≠ 0 at hp
  have ht : (2 : K.F) ≠ 0 := NeZero.ne _
  simp only [wronskianSq, subF, aa, am, an, afour, atwo] at hw
  change K.D W = 0 at hd
  simp only [IsRiccatiSol, divF, aa, am, atwo, ai K (mul_ne_zero ht hp), dm, da, di, dt,
    hd, zero_mul, zero_add, add_zero]
  field_simp
  linear_combination hw

variable (g : K.F) (hg : g ≠ K.zero) (ns : ∀ s, K.mul s s ≠ g)
include ns in
lemma normNZ (a b : K.F) (h : (a,b) ≠ (K.zero,K.zero)) : a*a - g*(b*b) ≠ 0 := by
  intro e
  by_cases hb : b = 0
  · simp [hb] at e
    exact h (Prod.ext e hb)
  apply ns (a/b)
  rw [am]
  field_simp
  linear_combination e

include hg in
lemma qLeib (u v : K.F × K.F) : qDeriv K g (qMul K g u v) =
    qAdd K (qMul K g (qDeriv K g u) v) (qMul K g u (qDeriv K g v)) := by
  change g ≠ 0 at hg
  have ht : (2 : K.F) ≠ 0 := NeZero.ne _
  ext <;> simp only [qDeriv, qMul, qAdd, divF, aa, am, atwo, da, dm,
    ai K (mul_ne_zero ht hg)]
  · field_simp
    ring
  · ring

def quad (h : g ≠ K.zero) (n : ∀ s, K.mul s s ≠ g) : DiffField where
  F := K.F × K.F
  zero := (K.zero,K.zero)
  one := (K.one,K.zero)
  add := qAdd K
  neg := qNeg K
  mul := qMul K g
  inv := fun u => let d := u.1*u.1 - g*(u.2*u.2); (u.1/d, -u.2/d)
  D := qDeriv K g
  add_assoc := by intros; ext <;> simp [qAdd, aa, add_assoc]
  add_comm := by intros; ext <;> simp [qAdd, aa, add_comm]
  zero_add := by intros; ext <;> simp [qAdd, aa, az]
  add_neg := by intros; ext <;> simp [qAdd, qNeg, aa, an, az]
  mul_assoc := by intros; ext <;> simp only [qMul, aa, am] <;> ring
  mul_comm := by intros; ext <;> simp only [qMul, aa, am] <;> ring
  one_mul := by intros; ext <;> simp [qMul, aa, am, az, ao]
  mul_add := by intros; ext <;> simp only [qMul, qAdd, aa, am] <;> ring
  mul_inv := by
    rintro ⟨a,b⟩ hab
    have hn := normNZ K g n a b hab
    simp only [← sq] at hn
    ext <;> simp only [qMul, aa, am, az, ao] <;> field_simp <;> ring
  one_ne_zero := fun e => K.one_ne_zero (congrArg Prod.fst e)
  two_ne_zero := fun e => K.two_ne_zero (congrArg Prod.fst e)
  D_add := by intros; ext <;> simp only [qDeriv, qAdd, aa, am, da]; ring
  D_mul := qLeib K g h

include hg in
lemma uniqueD (d : K.F × K.F → K.F × K.F)
    (ha : ∀ u v, d (qAdd K u v) = qAdd K (d u) (d v))
    (hm : ∀ u v, d (qMul K g u v) = qAdd K (qMul K g (d u) v) (qMul K g u (d v)))
    (hc : ∀ c, d (c,K.zero) = (K.D c,K.zero)) (u : K.F × K.F) :
    d u = qDeriv K g u := by
  change g ≠ 0 at hg
  have ht : (2 : K.F) ≠ 0 := NeZero.ne _
  let y := (K.zero,K.one)
  have e := hm y y
  rw [show qMul K g y y = (g,K.zero) by simp [y, qMul, aa, am, az, ao], hc] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp [qAdd, qMul, y, aa, am, ao, az] at e1 e2
  have f : (d y).1 = 0 := by
    apply mul_left_cancel₀ ht
    simp [two_mul, y, az, ao, ← e2]
  have s : (d y).2 = K.D g * (2*g)⁻¹ := by
    field_simp
    unfold y
    rw [az, ao, e1]
    ring
  obtain ⟨a,b⟩ := u
  have p : qAdd K (a,K.zero) (qMul K g (b,K.zero) y) = (a,b) := by
    simp [qAdd, qMul, y, aa, am, ao, az]
  conv => lhs; rw [← p, ha, hm, hc, hc, show d y = (_,_) from Prod.ext f s]
  ext <;> simp [qAdd, qMul, y, qDeriv, divF, aa, am, ao, az, atwo,
    ai K (mul_ne_zero ht hg)]; ring

open scoped nonZeroDivisors
open TrivSqZeroExt
abbrev A := Polynomial ℚ
abbrev B := RatFunc ℚ

def jet : A →+* TrivSqZeroExt B B where
  toFun p := (algebraMap A B p, algebraMap A B (Polynomial.derivative p))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_mul' := by
    intro p q
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap A B) p q
    · let f := algebraMap A B
      change f (Polynomial.derivative (p*q)) =
        f p * f (Polynomial.derivative q) + f (Polynomial.derivative p) * f q
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, add_comm]

lemma unitJet (p : A⁰) : IsUnit (jet p) := by
  rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  change algebraMap A B p.val ≠ 0
  exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap A B) (IsFractionRing.injective A B) p.prop

def liftJet : B →+* TrivSqZeroExt B B := IsLocalization.lift unitJet

lemma firstJet (x : B) : (liftJet x).fst = x := by
  have E : (fstHom ℚ B B).toRingHom.comp liftJet = RingHom.id B := by
    apply IsLocalization.ringHom_ext A⁰
    apply RingHom.ext
    intro p
    change (liftJet (algebraMap A B p)).fst = _
    rw [liftJet, IsLocalization.lift_eq]
    rfl
  exact DFunLike.congr_fun E x

def base : DiffField where
  F := B
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := Inv.inv
  D x := (liftJet x).snd
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_add := mul_add
  mul_inv _ := mul_inv_cancel₀
  one_ne_zero := one_ne_zero
  two_ne_zero := by norm_num
  D_add := by intros; rw [map_add, snd_add]
  D_mul := by intros; simp [firstJet, add_comm, mul_comm]

lemma baseExists : ∃ (k : DiffField) (x : k.F), x ≠ k.zero ∧ k.D x = k.one ∧
    ∀ s, k.mul s s ≠ x := by
  refine ⟨base, (RatFunc.X : B), RatFunc.X_ne_zero, ?_, ?_⟩
  · change (liftJet (RatFunc.X : B)).snd = 1
    rw [← RatFunc.algebraMap_X, liftJet, IsLocalization.lift_eq]
    change algebraMap A B (Polynomial.derivative Polynomial.X) = 1
    rw [Polynomial.derivative_X, map_one]
  · change ∀ s : B, s*s ≠ RatFunc.X
    intro s e
    have h : s ≠ 0 := by
      intro he
      simp [he, RatFunc.X_ne_zero.symm] at e
    have t := congrArg RatFunc.intDegree e
    rw [RatFunc.intDegree_mul h h, RatFunc.intDegree_X] at t
    omega

lemma di2 (x : K.F) : K.D x⁻¹ = -(K.D x) * (x*x)⁻¹ := by
  rw [di, sq, div_eq_mul_inv]

lemma exampleCurve (x : K.F) (hx : x ≠ K.zero) (dx : K.D x = K.one)
    (n : ∀ s, K.mul s s ≠ x) :
      ∃ (L : DiffField) (hF : L.F = (K.F × K.F)),
        let cast := fun u : K.F × K.F => hF ▸ u
        (∀ u v, cast (qMul K x u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K x u) = L.D (cast u)) ∧
        let invX := K.inv x
        let x2 := K.mul x x
        let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul (twoF K) x2)))
        let w1 : K.F × K.F := (K.zero, invX)
        let sixteen := K.mul (fourF K) (fourF K)
        let three := K.add (twoF K) K.one
        let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
        let P2 : K.F × K.F := (K.zero, K.one)
        let wp : K.F × K.F := (divF K K.one (K.mul (fourF K) x), invX)
        let wm : K.F × K.F := (divF K K.one (K.mul (fourF K) x), K.neg invX)
        R1.2 ≠ K.zero ∧
        w1.2 ≠ K.zero ∧
        IsRiccatiSol L (cast R1) (cast w1) ∧
        P2.2 ≠ K.zero ∧
        IsSym2Sol L (cast R2) (cast P2) ∧
        wronskianSq L (cast R2) (cast P2) = cast (fourF K, K.zero) ∧
        cast (fourF K, K.zero) ≠ L.zero ∧
        wp ≠ wm ∧
        IsRiccatiSol L (cast R2) (cast wp) ∧
        IsRiccatiSol L (cast R2) (cast wm) := by
  refine ⟨quad K x hx n, rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  change x ≠ 0 at hx
  change K.D x = 1 at dx
  have ht : (2 : K.F) ≠ 0 := NeZero.ne _
  have hf : (4 : K.F) ≠ 0 := by rw [show (4 : K.F) = 2 * 2 by norm_num]; exact mul_ne_zero ht ht
  have hxx := mul_ne_zero hx hx
  have t2 : twoF (quad K x hx n) = ((2 : K.F), (0 : K.F)) := by
    change qAdd K (K.one,K.zero) (K.one,K.zero) = _
    simp [qAdd, aa, ao, az, one_add_one_eq_two]
  have t4 : fourF (quad K x hx n) = ((4 : K.F), (0 : K.F)) := by
    rw [fourF, t2]
    change qMul K x (2,0) (2,0) = _
    norm_num [qMul, aa, am]
  dsimp only
  refine ⟨?_, ?_, ?_, K.one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp only [IsSym2Sol, wronskianSq, t2, t4]
    simp only [IsRiccatiSol, subF, quad, qAdd, qNeg, qMul,
      qDeriv, divF, aa K, am K, an K, az K, ao K, afour K, atwo K, ai K hx, ai K (mul_ne_zero ht hx),
      ai K (mul_ne_zero ht hxx), ai K (mul_ne_zero hf hx),
      ai K (mul_ne_zero (mul_ne_zero hf hf) hxx), da, dm, dn, di2, dz, do1, dt, df, dx,
      zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, neg_zero, Prod.mk.injEq]
  all_goals try simp only [ne_eq, not_false_eq_true,
    neg_eq_zero, inv_eq_zero, hx, ht, mul_eq_zero, or_self]
  case refine_6 => exact fun e => hf (congrArg Prod.fst e)
  case refine_7 =>
    intro e
    have hh : x⁻¹ = -x⁻¹ := congrArg Prod.snd e
    apply mul_ne_zero ht (inv_ne_zero hx)
    rw [two_mul, ← sub_neg_eq_add, ← hh, sub_self]
  all_goals try constructor
  all_goals try field_simp
  all_goals first | trivial | ring1

lemma negRoot (R P W : K.F) (hp : P ≠ K.zero) (hw : K.mul W W = wronskianSq K R P)
    (hd : K.D W = K.zero) :
    IsRiccatiSol K R (divF K (subF K (K.D P) W) (K.mul (twoF K) P)) := by
  apply root K R P (K.neg W) hp
  · rw [am, an, neg_mul_neg, ← am, hw]
  · rw [an, dn, hd, az, neg_zero]

end
end OMA.Aux_mo_336945

open OMA.Aux_mo_336945 in
theorem OMA.solution : type_of% @OMA.S_mo_336945.main := by
  refine ⟨normal, ?_, ?_, ?_⟩
  · intro K R
    refine ⟨prodSol K R, ?_⟩
    intro P h
    refine ⟨invariant K R P h, ?_⟩
    intro W hp hw hd
    exact ⟨root K R P W hp hw hd, negRoot K R P W hp hw hd⟩
  · intro K g h n
    refine ⟨quad K g h n, rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ => rfl, ?_⟩, uniqueD K g h⟩
    intro a b r
    exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩
  · obtain ⟨K,x,h,d,n⟩ := baseExists
    exact ⟨K,x,h,d,n,exampleCurve K x h d n⟩
