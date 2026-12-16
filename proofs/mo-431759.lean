import OMAStatements.S_mo_431759
import Mathlib

-- Problem: mo-431759
-- Upstream: https://mathoverflow.net/questions/431759
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_431759
open OMA.S_mo_431759
local instance : DecidableEq F4Ring.Carrier := inferInstanceAs (DecidableEq (Fin 4))
local instance : DecidableEq F2Ring.Carrier := inferInstanceAs (DecidableEq (Fin 2))
local instance : DecidableEq (selfAlg F4Ring).ring.Carrier := inferInstanceAs (DecidableEq (Fin 4))
lemma four : IsCommHopf F4Ring funF4Hopf := by
  constructor <;> decide +kernel
lemma trunc : IsCommHopf F4Ring f4TruncPolyHopf := by
  constructor <;> decide +kernel
lemma two : IsCommHopf F2Ring funF2Hopf := by
  constructor <;> decide +kernel
lemma twoT : IsCommHopf F2Ring f2TruncPolyHopf := by
  constructor <;> decide +kernel
def mat (i j : Fin 2) := if j ≤ i then F2Ring.one else F2Ring.zero
lemma iso : Nonempty (HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf) := by
  refine ⟨⟨mat, mat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel
local instance cr (k : CommRingK) : CommRing k.Carrier :=
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  CommRing.ofMinimalAxioms k.add_assoc k.zero_add k.add_left_neg k.mul_assoc
    k.mul_comm k.one_mul k.mul_add

lemma sm (k : CommRingK) {n : ℕ} (f : Fin n → k.Carrier) :
    ringSum k f = ∑ i, f i := by
  induction n with
  | zero => simp [ringSum]; rfl
  | succ n ih => rw [ringSum, ih, Fin.sum_univ_castSucc]; rfl

lemma mm (k : CommRingK) (a b : k.Carrier) : k.mul a b = a * b := rfl
lemma aa (k : CommRingK) (a b : k.Carrier) : k.add a b = a + b := rfl
lemma oo (k : CommRingK) : k.one = 1 := rfl
lemma zz (k : CommRingK) : k.zero = 0 := rfl

lemma dual (k : CommRingK) (n : ℕ) (H : FinHopfData k n) (h : IsCommHopf k H) :
    IsCommHopf k (dualHopf H) := by
  constructor <;> simp only [dualHopf]
  · intro a b c r
    rw [← h.comul_coassoc]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · exact fun a b r => h.comul_cocomm r a b
  · intro a r
    simp only [eq_comm (a := a)]
    rw [← h.counit_left]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · intro r a b c
    rw [← h.mul_assoc]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · exact fun r a b => h.mul_comm a b r
  · intro r a
    simp only [eq_comm (a := r)]
    rw [← h.unit_left]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · intro a b p q
    have e := h.bialg_mul p q a b
    simp only [sm, mm] at e ⊢
    rw [← Finset.sum_congr rfl (fun r _ => mul_comm (H.mul p q r) (H.comul r a b)), e]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    exact mul_comm _ _
  · intro p q
    rw [← h.bialg_counit_mul]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · intro a b
    rw [← h.bialg_unit]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · rw [← h.bialg_counit_unit]
    exact congrArg _ (funext fun s => k.mul_comm _ _)
  · intro r t
    rw [k.mul_comm (H.unit r), ← h.antipode_left]
    simp only [sm, mm]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro s _
    ac_rfl

lemma mapped {k : CommRingK} {n : ℕ} (B : CommAlg k) (f g : Fin n → k.Carrier) :
    (∑ i, B.structMap (f i) * B.structMap (g i)) =
      B.structMap (ringSum k fun i => k.mul (g i) (f i)) := by
  induction n with
  | zero => simp [ringSum, B.map_zero]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ringSum, B.map_add, B.map_mul, aa, mm, mul_comm (B.structMap (g _))]
    exact congrArg (· + _) (ih _ _)

lemma shift {k : CommRingK} {n : ℕ} (H : FinHopfData k n) (B : CommAlg k)
    (h : IsCommHopf k H) (x : Fin n → B.ring.Carrier) :
    IsMultFormalPoint H B x ↔
    IsGroupLike H B (fun r => B.ring.add (hopfAlgUnit H B r) (x r)) := by
  simp only [IsMultFormalPoint, IsGroupLike, hopfAlgUnit, sm, mm, aa, mul_add,
    Finset.sum_add_distrib]
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [mapped B (fun r => H.comul r i j) H.unit, h.bialg_unit, B.map_mul, mm]
    rw [← add_right_inj (B.structMap (H.unit i) * B.structMap (H.unit j))]
    ring_nf
  · rw [mapped B H.counit H.unit, h.bialg_counit_unit, B.map_one, zz, oo]
    simp
abbrev D := dualHopf funF4Hopf
abbrev P : (Fin 4 → F4Ring.Carrier) → ℕ → Fin 4 → F4Ring.Carrier := hopfAlgPow D (selfAlg F4Ring)
lemma allVec (Q : (Fin 4 → F4Ring.Carrier) → Prop)
    (h : ∀ a b c d : Fin 4, Q ![a,b,c,d]) : ∀ z, Q z := by
  intro z
  have e : ![z 0, z 1, z 2, z 3] = z := by funext i; fin_cases i <;> rfl
  rw [← e]
  exact h _ _ _ _

def scalar (z : Fin 4 → F4Ring.Carrier) :=
  ringSum F4Ring (fun r => F4Ring.mul (D.counit r) (z r))

def coords (a b c d : Fin 4) : Fin 4 → F4Ring.Carrier := ![a,b,c,d]
def value (x : F4Ring.Carrier) : Fin 4 := x

lemma square : ∀ z, P z 2 = fun i => F4Ring.mul (F4Ring.mul (scalar z) (scalar z)) (D.unit i) := by
  apply allVec
  simp only [funext_iff]
  change ∀ a b c d i : Fin 4, value (P (coords a b c d) 2 i) =
    value (F4Ring.mul (F4Ring.mul (scalar (coords a b c d)) (scalar (coords a b c d))) (D.unit i))
  decide +kernel

lemma again (z : Fin 4 → F4Ring.Carrier) (n : ℕ) :
    P z (n+2) = fun i => (scalar z * scalar z) * P z n i := by
  induction n with
  | zero => exact square z
  | succ n ih =>
    change hopfAlgMul D (selfAlg F4Ring) (P z (n+2)) z = _
    rw [ih]
    funext r
    change hopfAlgMul D (selfAlg F4Ring) _ z r =
      F4Ring.mul (scalar z * scalar z) (hopfAlgMul D (selfAlg F4Ring) (P z n) z r)
    simp only [hopfAlgMul, selfAlg, sm, mm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl

lemma eighth : ∀ z, P z 8 = P z 2 := by
  intro z
  rw [again z 6, again z 4, again z 2, again z 0]
  have e : ∀ a b : Fin 4, f4Mul (f4Mul a a) (f4Mul (f4Mul a a)
      (f4Mul (f4Mul a a) (f4Mul (f4Mul a a) b))) = f4Mul (f4Mul a a) b := by decide
  have u (a b : F4Ring.Carrier) :
      a*a*(a*a*(a*a*(a*a*b))) = a*a*b := e a b
  funext i
  exact u (scalar z) (P z 0 i)

lemma aug : ∀ z : Fin 4 → F4Ring.Carrier,
    ringSum F4Ring (fun r => F4Ring.mul (D.counit r) (z r)) = F4Ring.zero →
    P z 2 = (fun _ => F4Ring.zero) := by
  intro z h
  change scalar z = 0 at h
  rw [again z 0, h]
  funext i
  exact (by rw [zero_mul, zero_mul]; rfl)
section
variable (B : CommAlg F4Ring)

lemma coeff (p : Prop) [Decidable p] (x : B.ring.Carrier) :
    B.structMap (if p then F4Ring.one else F4Ring.zero) * x = if p then x else 0 := by
  split
  · rw [B.map_one, oo, one_mul]
  · rw [B.map_zero, zz, zero_mul]

lemma pointMul (x y : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgMul funF4Hopf B x y r = x r * y r := by
  simp only [hopfAlgMul, funF4Hopf, sm, mm, coeff]
  simp [ite_and]

lemma pointPow (x : Fin 4 → B.ring.Carrier) (n : ℕ) (r : Fin 4) :
    hopfAlgPow funF4Hopf B x n r = x r ^ n := by
  induction n with
  | zero => simp [hopfAlgPow, hopfAlgUnit, funF4Hopf, B.map_one, oo B.ring]
  | succ n ih => rw [hopfAlgPow, pointMul, ih, pow_succ]

lemma point (x : Fin 4 → B.ring.Carrier) :
    IsFaltingsF4DualPoint B x ↔
      (∀ a, x a = B.structMap a * x 1) ∧ x 1 ^ 4 = 0 := by
  constructor
  · rintro ⟨_, _, h, e⟩
    refine ⟨fun a => ?_, ?_⟩
    · have u : f4Mul a 1 = a := F4Ring.mul_one a
      rw [← mm, ← h, u]
    · rw [← pointPow, e]; rfl
  · rintro ⟨h, e⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [funF4Hopf, sm, mm, coeff, Fin.sum_univ_four]
      simp
      rw [h, show B.structMap (0 : Fin 4) = B.ring.zero from B.map_zero, zz, zero_mul]
    · intro i j
      simp only [funF4Hopf, sm, mm, coeff, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, B.map_one, oo B.ring, mul_one, one_mul, aa]
      rw [h (f4Add i j), h i, h j, show B.structMap (f4Add i j) = _ from B.map_add i j, aa, add_mul]
    · intro c a
      rw [h (f4Mul c a), h a, show B.structMap (f4Mul c a) = _ from B.map_mul c a, mm, mm, mul_assoc]
    · funext i
      rw [pointPow, h i, mul_pow, e, mul_zero]; rfl
end
section
variable (B : CommAlg F4Ring)
lemma alg (x : Fin 4 → B.ring.Carrier) :
    IsHopfAlgHom f4TruncPolyHopf B x ↔
      (∀ a, x a = x 1 ^ a.val) ∧ x 1 ^ 4 = 0 := by
  simp only [IsHopfAlgHom, f4TruncPolyHopf, sm, mm, coeff, Fin.sum_univ_four, oo B.ring]
  constructor
  · rintro ⟨h,u⟩
    have a := h 1 1
    have b := h 2 1
    have c := h 3 1
    norm_num at a b c u
    rw [← a] at b
    rw [← b] at c
    constructor
    · intro i
      fin_cases i
      · exact u.trans (pow_zero _).symm
      · exact (pow_one _).symm
      · exact a.symm.trans (pow_two _).symm
      · exact b.symm.trans (by change _ = _ ^ 3; ring)
    · rw [← c]
      ring
  · rintro ⟨h,e⟩
    constructor
    · intro i j
      simp only [h i, h j, ← pow_add]
      by_cases l : i.val + j.val < 4
      · fin_cases i <;> fin_cases j <;> norm_num at l <;> norm_num [h 0, h 2, h 3]
      · rw [pow_eq_zero_of_le (le_of_not_gt l) e]
        split_ifs <;> first | omega | simp
    · simp [h 0]
end
def X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
abbrev T : (Fin 4 → F4Ring.Carrier) → ℕ → Fin 4 → F4Ring.Carrier := hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring)
lemma x2 : T X 2 ≠ (fun _ => F4Ring.zero) := by
  intro h
  exact (by decide +kernel : value (T X 2 2) ≠ 0) (congrFun h 2)
lemma x8 : T X 8 = (fun _ => F4Ring.zero) := by
  have t : T X 4 = (fun _ => F4Ring.zero) := by
    apply funext
    change ∀ i, value (T X 4 i) = 0
    decide +kernel
  have next (n : ℕ) (h : T X n = (fun _ => F4Ring.zero)) : T X (n+1) = (fun _ => F4Ring.zero) := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (T X n) X = _
    rw [h]
    funext i
    simp [hopfAlgMul, selfAlg, sm, mm, zz]
  exact next 7 (next 6 (next 5 (next 4 t)))

lemma noinj (f : HopfRingHom F4Ring f4TruncPolyHopf D)
    (inj : ∀ x y, f.toFun x = f.toFun y → x = y) : False := by
  have e (n : ℕ) : f.toFun (T X n) = P (f.toFun X) n := by
    induction n with
    | zero => exact f.map_one
    | succ n ih =>
      change f.toFun (hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (T X n) X) =
        hopfAlgMul D (selfAlg F4Ring) (P (f.toFun X) n) (f.toFun X)
      rw [← ih]
      exact f.map_mul _ _
  apply x2
  rw [← x8]
  apply inj
  rw [e, e, eighth]

end OMA.Aux_mo_431759

open OMA.S_mo_431759 OMA.Aux_mo_431759

theorem OMA.solution : type_of% @OMA.S_mo_431759.main := by
  refine ⟨?_, ?_, ⟨two, twoT, iso⟩, four, trunc, ?_, eighth, aug, ⟨x2,x8⟩, noinj⟩
  · intro k n H h
    refine ⟨dual k n H h, rfl, fun B φ ψ => ⟨?_, rfl⟩⟩
    exact and_congr (forall_congr' fun i => forall_congr' fun j => eq_comm) Iff.rfl
  · intro k n H B h
    refine ⟨fun x => (shift H B h x).mp, ?_⟩
    intro g hg
    apply (shift H B h _).mpr
    have e (a b : B.ring.Carrier) : B.ring.add a (B.ring.add b (B.ring.neg a)) = b := by
      rw [B.ring.add_comm, B.ring.add_assoc, B.ring.add_left_neg, B.ring.add_zero]
    simpa only [e] using hg
  · intro B
    let : CommRing B.ring.Carrier := cr B.ring
    refine ⟨fun x => ⟨fun i => x.val 1 ^ i.val, (alg B _).mpr ?_⟩,
      fun y => ⟨fun i => B.structMap i * y.val 1, (point B _).mpr ?_⟩, ?_, ?_⟩
    · simp only [Fin.val_one, pow_one]
      exact ⟨fun _ => True.intro, ((point B _).mp x.property).2⟩
    · have u : B.structMap (1 : Fin 4) = 1 := B.map_one
      simp only [u, one_mul]
      exact ⟨fun _ => True.intro, ((alg B _).mp y.property).2⟩
    · intro x
      apply Subtype.ext
      funext i
      change B.structMap i * (x.val 1 ^ (1 : Fin 4).val) = x.val i
      rw [Fin.val_one, pow_one]
      exact (((point B _).mp x.property).1 i).symm
    · intro y
      apply Subtype.ext
      funext i
      change (B.structMap (1 : Fin 4) * y.val 1) ^ i.val = y.val i
      rw [show B.structMap (1 : Fin 4) = 1 from B.map_one, one_mul]
      exact (((alg B _).mp y.property).1 i).symm
