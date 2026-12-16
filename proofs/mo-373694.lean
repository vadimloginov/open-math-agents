import OMAStatements.S_mo_373694
import Mathlib

-- Problem: mo-373694
-- Upstream: https://mathoverflow.net/questions/373694
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux373694
open OMA.S_mo_373694

section grp
variable {A : AssocRing} (M : LeftMod A)

theorem add_zero (x : M.M) : M.add x M.zero = x := by rw [M.add_comm, M.zero_add]
theorem add_neg (x : M.M) : M.add x (M.neg x) = M.zero := by rw [M.add_comm, M.add_left_neg]
theorem neg_uniq {x y : M.M} (h : M.add x y = M.zero) : y = M.neg x := by
  have h2 := congrArg (M.add (M.neg x)) h
  rwa [← M.add_assoc, M.add_left_neg, M.zero_add, add_zero] at h2
theorem sub_eq {x y : M.M} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h2 : M.add (M.add x (M.neg y)) y = M.add M.zero y := by rw [h]
  rwa [M.add_assoc, M.add_left_neg, M.zero_add, add_zero] at h2
theorem self_add {x : M.M} (h : M.add x x = x) : x = M.zero := by
  have h2 := congrArg (M.add (M.neg x)) h
  rwa [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
theorem neg_zero : M.neg M.zero = M.zero := (neg_uniq M (M.zero_add _)).symm
theorem neg_neg (x : M.M) : M.neg (M.neg x) = x := (neg_uniq M (M.add_left_neg x)).symm
theorem add4 (a b c d : M.M) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc c, ← M.add_assoc a]
theorem neg_add (x y : M.M) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) :=
  (neg_uniq M (by rw [add4, add_neg, add_neg, M.zero_add])).symm
theorem smul_zero (r : A.R) : M.smul r M.zero = M.zero :=
  self_add M (by rw [← M.smul_add, M.zero_add])
theorem zero_smul (x : M.M) : M.smul A.zero x = M.zero :=
  self_add M (by rw [← M.add_smul, A.zero_add])
theorem smul_neg (r : A.R) (x : M.M) : M.smul r (M.neg x) = M.neg (M.smul r x) :=
  neg_uniq M (by rw [← M.smul_add, add_neg, smul_zero])
theorem neg_smul (r : A.R) (x : M.M) : M.smul (A.neg r) x = M.neg (M.smul r x) :=
  neg_uniq M (by rw [← M.add_smul, A.add_comm, A.add_left_neg, zero_smul])

theorem hom_ext {M N : LeftMod A} {f g : LeftModHom A M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; congr 1; funext x; exact h x
theorem hom_zero {M N : LeftMod A} (f : LeftModHom A M N) : f.toFun M.zero = N.zero :=
  self_add N (by rw [← f.map_add, M.zero_add])
theorem hom_neg {M N : LeftMod A} (f : LeftModHom A M N) (x : M.M) :
    f.toFun (M.neg x) = N.neg (f.toFun x) :=
  neg_uniq N (by rw [← f.map_add, add_neg, hom_zero])

variable {d : Nat}
theorem sum_succ (f : Fin d → M.M) {n : Nat} (h : n < d) :
    sumMod M f (n+1) = M.add (sumMod M f n) (f ⟨n, h⟩) := by
  simp only [sumMod, h, dite_true]
theorem sum_succ' (f : Fin d → M.M) {n : Nat} (h : ¬ n < d) :
    sumMod M f (n+1) = sumMod M f n := by
  simp only [sumMod, h, dite_false]

theorem sum_zero (f : Fin d → M.M) (hf : ∀ i, f i = M.zero) (n : Nat) :
    sumMod M f n = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < d
    · rw [sum_succ M f h, ih, hf, M.zero_add]
    · rw [sum_succ' M f h, ih]

theorem sum_add (f g : Fin d → M.M) (n : Nat) :
    sumMod M (fun i => M.add (f i) (g i)) n = M.add (sumMod M f n) (sumMod M g n) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih =>
    by_cases h : n < d
    · rw [sum_succ M _ h, sum_succ M _ h, sum_succ M _ h, ih, add4]
    · rw [sum_succ' M _ h, sum_succ' M _ h, sum_succ' M _ h, ih]

theorem sum_hom (φ : M.M → M.M) (h0 : φ M.zero = M.zero)
    (ha : ∀ x y, φ (M.add x y) = M.add (φ x) (φ y)) (f : Fin d → M.M) (n : Nat) :
    φ (sumMod M f n) = sumMod M (fun i => φ (f i)) n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_cases h : n < d
    · rw [sum_succ M _ h, sum_succ M _ h, ha, ih]
    · rw [sum_succ' M _ h, sum_succ' M _ h, ih]

theorem sum_smul (r : A.R) (f : Fin d → M.M) (n : Nat) :
    M.smul r (sumMod M f n) = sumMod M (fun i => M.smul r (f i)) n :=
  sum_hom M (M.smul r) (smul_zero M r) (M.smul_add r) f n
theorem sum_neg (f : Fin d → M.M) (n : Nat) :
    M.neg (sumMod M f n) = sumMod M (fun i => M.neg (f i)) n :=
  sum_hom M M.neg (neg_zero M) (neg_add M) f n

theorem sum_single (f : Fin d → M.M) (i : Fin d) (hf : ∀ j, j ≠ i → f j = M.zero) (n : Nat) :
    sumMod M f n = if i.val < n then f i else M.zero := by
  induction n with
  | zero => simp [sumMod]
  | succ n ih =>
    by_cases h : n < d
    · rw [sum_succ M _ h, ih]
      by_cases hi : i.val = n
      · have e : (⟨n, h⟩ : Fin d) = i := Fin.ext hi.symm
        rw [e, if_neg (by omega), if_pos (by omega), M.zero_add]
      · rw [hf ⟨n, h⟩ (fun e => hi (congrArg Fin.val e).symm), add_zero]
        by_cases h2 : i.val < n
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
    · have := i.isLt
      rw [sum_succ' M _ h, ih, if_pos (by omega), if_pos (by omega)]

theorem sum_single' (f : Fin d → M.M) (i : Fin d) (hf : ∀ j, j ≠ i → f j = M.zero) :
    sumMod M f d = f i := by rw [sum_single M f i hf, if_pos i.isLt]

theorem sum_anti (F : Fin d → Fin d → M.M) (h0 : ∀ i, F i i = M.zero)
    (hF : ∀ i j, M.add (F i j) (F j i) = M.zero) (n : Nat) :
    sumMod M (fun i => sumMod M (F i) n) n = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < d
    · have e : (fun i => sumMod M (F i) (n+1)) =
          fun i => M.add (sumMod M (F i) n) (F i ⟨n, h⟩) := funext fun i => sum_succ M _ h
      rw [e, sum_succ M _ h, sum_add, ih, M.zero_add, h0, add_zero]
      have e2 := sum_add M (fun i => F i ⟨n, h⟩) (F ⟨n, h⟩) n
      rw [← e2]
      exact sum_zero M _ (fun i => hF _ _) n
    · have e : (fun i => sumMod M (F i) (n+1)) = fun i => sumMod M (F i) n :=
        funext fun i => sum_succ' M _ h
      rw [e, sum_succ' M _ h, ih]

theorem sign_sign (a b : Nat) (x : M.M) :
    applySign M a (applySign M b x) = applySign M (a+b) x := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [applySign, Nat.add_mod, ha, hb, neg_neg]
theorem sign_zero (a : Nat) : applySign M a M.zero = M.zero := by
  unfold applySign; split
  · rfl
  · exact neg_zero M
theorem sign_add (a : Nat) (x y : M.M) :
    applySign M a (M.add x y) = M.add (applySign M a x) (applySign M a y) := by
  unfold applySign; split
  · rfl
  · exact neg_add M _ _
theorem sign_smul (a : Nat) (r : A.R) (x : M.M) :
    applySign M a (M.smul r x) = M.smul r (applySign M a x) := by
  unfold applySign; split
  · rfl
  · exact (smul_neg M _ _).symm
theorem sign_self (a : Nat) (x : M.M) : applySign M a (applySign M a x) = x := by
  rw [sign_sign]; unfold applySign; rw [if_pos (by omega)]
theorem sign_cancel (a b : Nat) (h : (a + b) % 2 = 1) (x : M.M) :
    M.add (applySign M a x) (applySign M b x) = M.zero := by
  unfold applySign
  by_cases ha : a % 2 = 0
  · rw [if_pos ha, if_neg (by omega), add_neg]
  · rw [if_neg ha, if_pos (by omega), M.add_left_neg]
theorem sign_sum (a : Nat) (f : Fin d → M.M) (n : Nat) :
    applySign M a (sumMod M f n) = sumMod M (fun i => applySign M a (f i)) n :=
  sum_hom M (applySign M a) (sign_zero M a) (sign_add M a) f n
end grp

structure Sub {A : AssocRing} (V : LeftMod A) where
  P : V.M → Prop
  zero : P V.zero
  add : ∀ x y, P x → P y → P (V.add x y)
  neg : ∀ x, P x → P (V.neg x)
  smul : ∀ r x, P x → P (V.smul r x)

def subMod {A : AssocRing} (V : LeftMod A) (Z : Sub V) : LeftMod A where
  M := { x : V.M // Z.P x }
  zero := ⟨V.zero, Z.zero⟩
  add a b := ⟨V.add a.1 b.1, Z.add _ _ a.2 b.2⟩
  neg a := ⟨V.neg a.1, Z.neg _ a.2⟩
  smul r a := ⟨V.smul r a.1, Z.smul _ _ a.2⟩
  add_assoc _ _ _ := Subtype.ext (V.add_assoc _ _ _)
  zero_add _ := Subtype.ext (V.zero_add _)
  add_comm _ _ := Subtype.ext (V.add_comm _ _)
  add_left_neg _ := Subtype.ext (V.add_left_neg _)
  smul_add _ _ _ := Subtype.ext (V.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (V.add_smul _ _ _)
  mul_smul _ _ _ := Subtype.ext (V.mul_smul _ _ _)
  one_smul _ := Subtype.ext (V.one_smul _)

def qSet {A : AssocRing} (V : LeftMod A) (P : Sub V) : Setoid V.M where
  r a b := P.P (V.add a (V.neg b))
  iseqv :=
    { refl := fun a => by rw [add_neg]; exact P.zero
      symm := fun {a b} h => by
        have := P.neg _ h
        rwa [neg_add, neg_neg, V.add_comm] at this
      trans := fun {a b c} h1 h2 => by
        have := P.add _ _ h1 h2
        rwa [V.add_assoc, ← V.add_assoc (V.neg b), V.add_left_neg, V.zero_add] at this }

def quo {A : AssocRing} (V : LeftMod A) (P : Sub V) : LeftMod A where
  M := Quotient (qSet V P)
  zero := Quotient.mk _ V.zero
  add := Quotient.lift₂ (fun x y => Quotient.mk (qSet V P) (V.add x y))
    (fun a b a' b' h1 h2 => Quotient.sound (by
      have := P.add _ _ h1 h2
      rw [add4, ← neg_add] at this
      exact this))
  neg := Quotient.lift (fun x => Quotient.mk (qSet V P) (V.neg x))
    (fun a b h => Quotient.sound (by
      have := P.neg _ h
      rw [neg_add] at this
      exact this))
  smul r := Quotient.lift (fun x => Quotient.mk (qSet V P) (V.smul r x))
    (fun a b h => Quotient.sound (by
      have := P.smul r _ h
      rw [V.smul_add, smul_neg] at this
      exact this))
  add_assoc x y z := Quotient.inductionOn₃ x y z
    (fun _ _ _ => congrArg (Quotient.mk _) (V.add_assoc _ _ _))
  zero_add x := Quotient.inductionOn x (fun _ => congrArg (Quotient.mk _) (V.zero_add _))
  add_comm x y := Quotient.inductionOn₂ x y
    (fun _ _ => congrArg (Quotient.mk _) (V.add_comm _ _))
  add_left_neg x := Quotient.inductionOn x
    (fun _ => congrArg (Quotient.mk _) (V.add_left_neg _))
  smul_add _ x y := Quotient.inductionOn₂ x y
    (fun _ _ => congrArg (Quotient.mk _) (V.smul_add _ _ _))
  add_smul _ _ x := Quotient.inductionOn x
    (fun _ => congrArg (Quotient.mk _) (V.add_smul _ _ _))
  mul_smul _ _ x := Quotient.inductionOn x
    (fun _ => congrArg (Quotient.mk _) (V.mul_smul _ _ _))
  one_smul x := Quotient.inductionOn x
    (fun _ => congrArg (Quotient.mk _) (V.one_smul _))

abbrev reg (A : AssocRing) : LeftMod A where
  M := A.R
  zero := A.zero
  add := A.add
  neg := A.neg
  smul := A.mul
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  add_left_neg := A.add_left_neg
  smul_add := A.left_distrib
  add_smul := A.right_distrib
  mul_smul := A.mul_assoc
  one_smul := A.one_mul

abbrev res {A B : AssocRing} (f : RingHom A B) (M : LeftMod B) : LeftMod A where
  M := M.M
  zero := M.zero
  add := M.add
  neg := M.neg
  smul r := M.smul (f.toFun r)
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_comm := M.add_comm
  add_left_neg := M.add_left_neg
  smul_add _ := M.smul_add _
  add_smul r s x := by rw [f.map_add, M.add_smul]
  mul_smul r s x := by rw [f.map_mul, M.mul_smul]
  one_smul x := by rw [f.map_one, M.one_smul]

theorem sumRing_eq (A : AssocRing) {d : Nat} (f : Fin d → A.R) (n : Nat) :
    sumRing A f n = sumMod (reg A) f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < d
    · rw [sum_succ (reg A) f h, ← ih]; simp only [sumRing, h, dite_true]
    · rw [sum_succ' (reg A) f h, ← ih]; simp only [sumRing, h, dite_false]

section count
variable {d : Nat}
theorem count_succ (v : Fin d → Bool) {k : Nat} (h : k < d) :
    countTrueBelow v (k+1) = (if v ⟨k, h⟩ then 1 else 0) + countTrueBelow v k := by
  simp only [countTrueBelow, h, dite_true]
theorem count_succ' (v : Fin d → Bool) {k : Nat} (h : ¬ k < d) :
    countTrueBelow v (k+1) = countTrueBelow v k := by
  simp only [countTrueBelow, h, dite_false, Nat.zero_add]

theorem setFalse_self (v : Fin d → Bool) (i : Fin d) : setFalse v i i = false := by
  simp [setFalse]
theorem setFalse_ne (v : Fin d → Bool) {i j : Fin d} (h : j ≠ i) : setFalse v i j = v j := by
  simp [setFalse, h]
theorem setFalse_comm (v : Fin d → Bool) (i j : Fin d) :
    setFalse (setFalse v i) j = setFalse (setFalse v j) i := by
  funext k; unfold setFalse; split <;> split <;> rfl

theorem count_setFalse (v : Fin d → Bool) (i : Fin d) (hi : v i = true) (k : Nat) :
    countTrueBelow (setFalse v i) k + (if i.val < k then 1 else 0) = countTrueBelow v k := by
  induction k with
  | zero => simp [countTrueBelow]
  | succ k ih =>
    by_cases h : k < d
    · rw [count_succ _ h, count_succ _ h, ← ih]
      by_cases e : i.val = k
      · have e' : (⟨k, h⟩ : Fin d) = i := Fin.ext e.symm
        rw [e', setFalse_self, hi, if_pos (by omega : i.val < k+1), if_neg (by omega : ¬ i.val < k)]
        simp; omega
      · rw [setFalse_ne v (fun e2 => e (congrArg Fin.val e2).symm)]
        by_cases h2 : i.val < k
        · rw [if_pos h2, if_pos (by omega : i.val < k+1)]; omega
        · rw [if_neg h2, if_neg (by omega : ¬ i.val < k+1)]; omega
    · have := i.isLt
      rw [count_succ' _ h, count_succ' _ h, ← ih, if_pos (by omega : i.val < k+1),
        if_pos (by omega : i.val < k)]

theorem weight_setFalse (v : Fin d → Bool) (i : Fin d) (hi : v i = true) :
    bitWeight (setFalse v i) + 1 = bitWeight v := by
  have := count_setFalse v i hi d
  rwa [if_pos i.isLt] at this

theorem count_le (v : Fin d → Bool) (k : Nat) : countTrueBelow v k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    by_cases h : k < d
    · rw [count_succ _ h]; split <;> omega
    · rw [count_succ' _ h]; omega

theorem count_full (v : Fin d → Bool) (k : Nat) (h : countTrueBelow v k = k) (i : Fin d)
    (hi : i.val < k) : v i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hl := count_le v k
    by_cases hk : k < d
    · rw [count_succ _ hk] at h
      by_cases h1 : v ⟨k, hk⟩ = true
      · rw [if_pos h1] at h
        by_cases e : i.val = k
        · have e' : (⟨k, hk⟩ : Fin d) = i := Fin.ext e.symm
          rwa [e'] at h1
        · exact ih (by omega) (by omega)
      · rw [if_neg h1] at h; omega
    · rw [count_succ' _ hk] at h; omega

theorem count_none (v : Fin d → Bool) (k : Nat) (h : countTrueBelow v k = 0) (i : Fin d)
    (hi : i.val < k) : v i = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < d
    · rw [count_succ _ hk] at h
      by_cases h1 : v ⟨k, hk⟩ = true
      · rw [if_pos h1] at h; omega
      · rw [if_neg h1] at h
        by_cases e : i.val = k
        · have e' : (⟨k, hk⟩ : Fin d) = i := Fin.ext e.symm
          rw [e'] at h1; simpa using h1
        · exact ih (by omega) (by omega)
    · rw [count_succ' _ hk] at h
      have := i.isLt
      exact ih h (by omega)

def emp (d : Nat) : Fin d → Bool := fun _ => false
def ful (d : Nat) : Fin d → Bool := fun _ => true

theorem count_emp (k : Nat) : countTrueBelow (emp d) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [count_succ _ hk, ih]; rfl
    · rw [count_succ' _ hk, ih]
theorem count_ful (k : Nat) (h : k ≤ d) : countTrueBelow (ful d) k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count_succ _ (by omega : k < d), ih (by omega),
      if_pos (show ful d ⟨k, by omega⟩ = true from rfl)]; omega
theorem w_emp : bitWeight (emp d) = 0 := count_emp d
theorem w_ful : bitWeight (ful d) = d := count_ful d (Nat.le_refl d)
theorem eq_emp (v : Fin d → Bool) (h : bitWeight v = 0) : v = emp d :=
  funext fun i => count_none v d h i i.isLt
theorem eq_ful (v : Fin d → Bool) (h : bitWeight v = d) : v = ful d :=
  funext fun i => count_full v d h i i.isLt
end count

section dr
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

theorem form_ext {p : Nat} {a b : DRForm S M p} (h : ∀ v, a.coeff v = b.coeff v) : a = b := by
  cases a; cases b; congr 1; funext v; exact h v

theorem d_pos {p : Nat} (ω : DRForm S M p) (v : Fin d → Bool) (h : bitWeight v = p+1) :
    (dDRFun S M p ω).coeff v = sumMod M (fun i =>
        if v i then
          applySign M (countTrueBelow v i.val) (M.smul (S.deriv i) (ω.coeff (setFalse v i)))
        else M.zero) d := if_pos h

theorem d_add (k : Nat) (a b : DRForm S M k) :
    dDRFun S M k ((drMod S M k).add a b) =
      (drMod S M (k + 1)).add (dDRFun S M k a) (dDRFun S M k b) := by
  apply form_ext; intro v
  by_cases h : bitWeight v = k+1
  · show _ = M.add ((dDRFun S M k a).coeff v) ((dDRFun S M k b).coeff v)
    refine (d_pos S M _ v h).trans ?_
    rw [d_pos S M a v h, d_pos S M b v h, ← sum_add]
    congr 1; funext i
    split
    · show applySign M _ (M.smul _ (M.add _ _)) = _
      rw [M.smul_add, sign_add]
    · exact (M.zero_add _).symm
  · exact ((dDRFun S M k _).support v h).trans
      (((drMod S M (k+1)).add (dDRFun S M k a) (dDRFun S M k b)).support v h).symm

theorem d_smul (k : Nat) (r : S.DY.R) (a : DRForm S M k) :
    dDRFun S M k ((drMod S M k).smul r a) =
      (drMod S M (k + 1)).smul r (dDRFun S M k a) := by
  apply form_ext; intro v
  by_cases h : bitWeight v = k+1
  · show _ = M.smul (S.incl.toFun r) ((dDRFun S M k a).coeff v)
    refine (d_pos S M _ v h).trans ?_
    rw [d_pos S M a v h, sum_smul]
    congr 1; funext i
    split
    · show applySign M _ (M.smul _ (M.smul _ _)) = _
      rw [← M.mul_smul, S.deriv_incl_comm, M.mul_smul, sign_smul]
    · exact (smul_zero M _).symm
  · exact ((dDRFun S M k _).support v h).trans
      (((drMod S M (k+1)).smul r (dDRFun S M k a)).support v h).symm

theorem d_zero (k : Nat) : dDRFun S M k (drZero S M k) = drZero S M (k+1) := by
  apply self_add (drMod S M (k+1))
  rw [← d_add]
  exact congrArg (dDRFun S M k) ((drMod S M k).zero_add (drZero S M k))

theorem d_neg (k : Nat) (a : DRForm S M k) :
    dDRFun S M k ((drMod S M k).neg a) = (drMod S M (k + 1)).neg (dDRFun S M k a) := by
  apply neg_uniq (drMod S M (k+1))
  exact (d_add S M k a _).symm.trans
    ((congrArg (dDRFun S M k) (add_neg (drMod S M k) a)).trans (d_zero S M k))

theorem d_sq (k : Nat) (ω : DRForm S M k) :
    dDRFun S M (k + 1) (dDRFun S M k ω) = drZero S M (k + 2) := by
  apply form_ext; intro v
  show _ = M.zero
  by_cases h : bitWeight v = k+1+1
  · rw [d_pos S M _ v h]
    let F : Fin d → Fin d → M.M := fun i j =>
      if v i = true ∧ setFalse v i j = true then
        applySign M (countTrueBelow v i.val + countTrueBelow (setFalse v i) j.val)
          (M.smul (S.deriv i) (M.smul (S.deriv j) (ω.coeff (setFalse (setFalse v i) j))))
      else M.zero
    have e : (fun i => if v i = true then
          applySign M (countTrueBelow v i.val) (M.smul (S.deriv i)
            ((dDRFun S M k ω).coeff (setFalse v i)))
        else M.zero) = fun i => sumMod M (F i) d := by
      funext i
      by_cases hi : v i = true
      · have hw := weight_setFalse v i hi
        rw [if_pos hi, d_pos S M _ _ (by omega), sum_smul, sign_sum]
        congr 1; funext j
        show _ = (if _ then _ else _)
        by_cases hj : setFalse v i j = true
        · rw [if_pos hj, if_pos ⟨hi, hj⟩, ← sign_smul, sign_sign]
        · rw [if_neg hj, if_neg (fun e => hj e.2), smul_zero, sign_zero]
      · rw [if_neg hi, sum_zero]
        intro j; exact if_neg (fun e => hi e.1)
    rw [e]
    apply sum_anti
    · intro i; simp [F, setFalse_self]
    · have key : ∀ i j : Fin d, i.val < j.val → M.add (F i j) (F j i) = M.zero := by
        intro i j hij
        have n1 : j ≠ i := fun e => by rw [e] at hij; omega
        have n2 : i ≠ j := fun e => n1 e.symm
        simp only [F, setFalse_ne v n1, setFalse_ne v n2]
        by_cases hi : v i = true
        · by_cases hj : v j = true
          · rw [if_pos ⟨hi, hj⟩, if_pos ⟨hj, hi⟩, setFalse_comm v j i, ← M.mul_smul,
              ← M.mul_smul, S.deriv_comm j i]
            apply sign_cancel
            have c1 := count_setFalse v i hi j.val
            have c2 := count_setFalse v j hj i.val
            rw [if_pos hij] at c1
            rw [if_neg (by omega)] at c2
            omega
          · rw [if_neg (fun e => hj e.2), if_neg (fun e => hj e.1), M.zero_add]
        · rw [if_neg (fun e => hi e.1), if_neg (fun e => hi e.2), M.zero_add]
      intro i j
      rcases Nat.lt_trichotomy i.val j.val with h1 | h1 | h1
      · exact key i j h1
      · have : i = j := Fin.ext h1
        subst this
        simp [F, setFalse_self, M.zero_add]
      · rw [M.add_comm]; exact key j i h1
  · exact (dDRFun S M (k+1) _).support v h

def bP : (k : Nat) → DRForm S M k → Prop
  | 0, ω => ω = drZero S M 0
  | j+1, ω => ∃ η, ω = dDRFun S M j η

theorem rel_iff (k : Nat) (a b : DRCycle S M k) :
    DRBoundaryRel S M k a b ↔ bP S M k ((drMod S M k).add a.val ((drMod S M k).neg b.val)) := by
  cases k with
  | zero =>
    constructor
    · intro h
      have h : a.val = b.val := h
      show (drMod S M 0).add a.val ((drMod S M 0).neg b.val) = drZero S M 0
      exact (congrArg (fun z => (drMod S M 0).add z ((drMod S M 0).neg b.val)) h).trans
        (add_neg (drMod S M 0) _)
    · intro h; exact sub_eq (drMod S M 0) h
  | succ j => exact Iff.rfl

def zSub (k : Nat) : Sub (drMod S M k) where
  P ω := dDRFun S M k ω = drZero S M (k+1)
  zero := d_zero S M k
  add x y hx hy := (d_add S M k x y).trans
    ((congr (congrArg (drMod S M (k+1)).add hx) hy).trans ((drMod S M (k+1)).zero_add _))
  neg x hx := (d_neg S M k x).trans
    ((congrArg (drMod S M (k+1)).neg hx).trans (neg_zero (drMod S M (k+1))))
  smul r x hx := (d_smul S M k r x).trans
    ((congrArg ((drMod S M (k+1)).smul r) hx).trans (smul_zero (drMod S M (k+1)) r))

def bSub (k : Nat) : Sub (subMod (drMod S M k) (zSub S M k)) where
  P ω := bP S M k ω.val
  zero := by
    cases k with
    | zero => exact rfl
    | succ j => exact ⟨drZero S M j, (d_zero S M j).symm⟩
  add x y hx hy := by
    cases k with
    | zero =>
      have hx : x.val = drZero S M 0 := hx
      have hy : y.val = drZero S M 0 := hy
      exact (congr (congrArg (drMod S M 0).add hx) hy).trans ((drMod S M 0).zero_add _)
    | succ j =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨(drMod S M j).add a b,
        (congr (congrArg (drMod S M (j+1)).add ha) hb).trans (d_add S M j a b).symm⟩
  neg x hx := by
    cases k with
    | zero =>
      have hx : x.val = drZero S M 0 := hx
      exact (congrArg (drMod S M 0).neg hx).trans (neg_zero (drMod S M 0))
    | succ j =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨(drMod S M j).neg a,
        (congrArg (drMod S M (j+1)).neg ha).trans (d_neg S M j a).symm⟩
  smul r x hx := by
    cases k with
    | zero =>
      have hx : x.val = drZero S M 0 := hx
      exact (congrArg ((drMod S M 0).smul r) hx).trans (smul_zero (drMod S M 0) r)
    | succ j =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨(drMod S M j).smul r a,
        (congrArg ((drMod S M (j+1)).smul r) ha).trans (d_smul S M j r a).symm⟩

theorem gm_exists (k : Nat) : ∃ H : LeftMod S.DY, IsGaussManinCohom S M k H := by
  refine ⟨quo (subMod (drMod S M k) (zSub S M k)) (bSub S M k),
    Quotient.lift (fun z => Quot.mk _ z) (fun a b h => Quot.sound ((rel_iff S M k a b).mpr h)),
    Quot.lift (fun z => Quotient.mk _ z) (fun a b h => Quotient.sound ((rel_iff S M k a b).mp h)),
    ?_, ?_, ?_, ?_⟩
  · intro x; exact Quotient.inductionOn x (fun _ => rfl)
  · intro y; exact Quot.inductionOn y (fun _ => rfl)
  · intro _; rfl
  · intro r z1 z2 hz hsz; exact ⟨rfl, rfl⟩

def iSub : Sub (reg S.DX) where
  P x := InRelLeftIdeal S x
  zero := ⟨fun _ => S.DX.zero, by
    rw [sumRing_eq]
    exact (sum_zero (reg S.DX) _ (fun i => zero_smul (reg S.DX) _) d).symm⟩
  add x y := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i => S.DX.add (a i) (b i), ?_⟩
    rw [sumRing_eq, sumRing_eq, sumRing_eq]
    refine (sum_add (reg S.DX) _ _ d).symm.trans ?_
    congr 1; funext i; exact (S.DX.right_distrib _ _ _).symm
  neg x := by
    rintro ⟨a, rfl⟩
    refine ⟨fun i => S.DX.neg (a i), ?_⟩
    rw [sumRing_eq, sumRing_eq]
    refine (sum_neg (reg S.DX) _ d).trans ?_
    congr 1; funext i; exact (neg_smul (reg S.DX) _ _).symm
  smul r x := by
    rintro ⟨a, rfl⟩
    refine ⟨fun i => S.DX.mul r (a i), ?_⟩
    rw [sumRing_eq, sumRing_eq]
    refine (sum_smul (reg S.DX) r _ d).trans ?_
    congr 1; funext i; exact (S.DX.mul_assoc _ _ _).symm

theorem sum_rmul (A : AssocRing) (f : Fin d → A.R) (p : A.R) (n : Nat) :
    A.mul (sumMod (reg A) f n) p = sumMod (reg A) (fun i => A.mul (f i) p) n :=
  sum_hom (reg A) (fun x => A.mul x p) (zero_smul (reg A) p)
    (fun x y => A.right_distrib x y p) f n

theorem ideal_rmul (x : S.DX.R) (p : S.DY.R) (h : InRelLeftIdeal S x) :
    InRelLeftIdeal S (S.DX.mul x (S.incl.toFun p)) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨fun i => S.DX.mul (a i) (S.incl.toFun p), ?_⟩
  rw [sumRing_eq, sumRing_eq, sum_rmul]
  congr 1; funext i
  rw [S.DX.mul_assoc, S.deriv_incl_comm, S.DX.mul_assoc]

def BQ : LeftMod S.DX := quo (reg S.DX) (iSub S)

def tB : Bimod S.DX S.DY where
  B := (BQ S).M
  zero := (BQ S).zero
  add := (BQ S).add
  neg := (BQ S).neg
  lsmul := (BQ S).smul
  rsmul x p := Quotient.lift
    (fun x => Quotient.mk (qSet (reg S.DX) (iSub S)) (S.DX.mul x (S.incl.toFun p)))
    (fun a b h => Quotient.sound (by
      have h2 := ideal_rmul S _ p h
      have e : S.DX.mul ((reg S.DX).add a ((reg S.DX).neg b)) (S.incl.toFun p) =
        (reg S.DX).add (S.DX.mul a (S.incl.toFun p))
          ((reg S.DX).neg (S.DX.mul b (S.incl.toFun p))) :=
        (S.DX.right_distrib _ _ _).trans
          (congrArg (S.DX.add _) (neg_smul (reg S.DX) _ _))
      rw [e] at h2
      exact h2)) x
  add_assoc := (BQ S).add_assoc
  zero_add := (BQ S).zero_add
  add_comm := (BQ S).add_comm
  add_left_neg := (BQ S).add_left_neg
  lsmul_add := (BQ S).smul_add
  add_lsmul := (BQ S).add_smul
  mul_lsmul := (BQ S).mul_smul
  one_lsmul := (BQ S).one_smul
  rsmul_add x y s := Quotient.inductionOn₂ x y
    (fun _ _ => congrArg (Quotient.mk _) (S.DX.right_distrib _ _ _))
  add_rsmul x s t := Quotient.inductionOn x (fun _ => congrArg (Quotient.mk _) (by
    rw [S.incl.map_add, S.DX.left_distrib]))
  rsmul_mul x s t := Quotient.inductionOn x (fun _ => congrArg (Quotient.mk _) (by
    rw [S.incl.map_mul, S.DX.mul_assoc]))
  rsmul_one x := Quotient.inductionOn x (fun _ => congrArg (Quotient.mk _) (by
    rw [S.incl.map_one, S.DX.mul_one]))
  lr_comm r x s := Quotient.inductionOn x (fun _ => congrArg (Quotient.mk _)
    (S.DX.mul_assoc _ _ _).symm)

def qB (x : S.DX.R) : (tB S).B := Quotient.mk (qSet (reg S.DX) (iSub S)) x

theorem qB_iff (a b : S.DX.R) : qB S a = qB S b ↔ TransferRel S a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem sum_act (f : Fin d → S.DX.R) (m : M.M) (n : Nat) :
    M.smul (sumMod (reg S.DX) f n) m = sumMod M (fun i => M.smul (f i) m) n := by
  induction n with
  | zero => exact zero_smul M m
  | succ n ih =>
    by_cases h : n < d
    · rw [sum_succ _ _ h, sum_succ _ _ h, ← ih]; exact M.add_smul _ _ _
    · rw [sum_succ' _ _ h, sum_succ' _ _ h, ih]

theorem ideal_act (m : M.M) (hm : ∀ i, M.smul (S.deriv i) m = M.zero) (x : S.DX.R)
    (h : InRelLeftIdeal S x) : M.smul x m = M.zero := by
  obtain ⟨c, rfl⟩ := h
  rw [sumRing_eq, sum_act]
  apply sum_zero
  intro i; rw [M.mul_smul, hm, smul_zero]

def ofHor (m : M.M) (hm : ∀ i, M.smul (S.deriv i) m = M.zero) :
    LeftModHom S.DX (tB S).toLeftMod M where
  toFun := Quotient.lift (fun x : S.DX.R => M.smul x m) (fun a b h => by
    have := ideal_act S M m hm _ h
    apply sub_eq M
    show M.add (M.smul a m) (M.neg (M.smul b m)) = M.zero
    rw [← neg_smul, ← M.add_smul]; exact this)
  map_add x y := Quotient.inductionOn₂ x y (fun _ _ => M.add_smul _ _ _)
  map_smul r x := Quotient.inductionOn x (fun _ => M.mul_smul _ _ _)

theorem qB_deriv (i : Fin d) : qB S (S.deriv i) = (tB S).zero := by
  refine (qB_iff S _ S.DX.zero).mpr ⟨fun j => if j = i then S.DX.one else S.DX.zero, ?_⟩
  rw [sumRing_eq]
  refine Eq.trans ?_ (sum_single' (reg S.DX) _ i ?_).symm
  · show _ = S.DX.mul (if i = i then S.DX.one else S.DX.zero) (S.deriv i)
    rw [if_pos rfl, S.DX.one_mul]
    exact (congrArg (S.DX.add _) (neg_zero (reg S.DX))).trans (add_zero (reg S.DX) _)
  · intro j hj
    show S.DX.mul (if j = i then S.DX.one else S.DX.zero) (S.deriv j) = S.DX.zero
    rw [if_neg hj]; exact zero_smul (reg S.DX) _

theorem hom_hor (φ : LeftModHom S.DX (tB S).toLeftMod M) (i : Fin d) :
    M.smul (S.deriv i) (φ.toFun (qB S S.DX.one)) = M.zero := by
  have e : (tB S).toLeftMod.smul (S.deriv i) (qB S S.DX.one) = (tB S).toLeftMod.zero :=
    (congrArg (qB S) (S.DX.mul_one _)).trans (qB_deriv S i)
  exact (φ.map_smul (S.deriv i) (qB S S.DX.one)).symm.trans
    ((congrArg φ.toFun e).trans (hom_zero φ))

def form0 (m : M.M) : DRForm S M 0 where
  coeff v := if bitWeight v = 0 then m else M.zero
  support _ hv := if_neg hv

theorem form0_closed (m : M.M) (hm : ∀ i, M.smul (S.deriv i) m = M.zero) :
    dDRFun S M 0 (form0 S M m) = drZero S M 1 := by
  apply form_ext; intro v
  show _ = M.zero
  by_cases h : bitWeight v = 0+1
  · rw [d_pos S M _ v h]
    apply sum_zero
    intro i
    have : M.smul (S.deriv i) ((form0 S M m).coeff (setFalse v i)) = M.zero := by
      show M.smul _ (if _ then _ else _) = _
      split
      · exact hm i
      · exact smul_zero M _
    rw [this, sign_zero]
    split <;> rfl
  · exact (dDRFun S M 0 _).support v h

theorem closed_hor (ω : DRForm S M 0) (h : dDRFun S M 0 ω = drZero S M 1) (i : Fin d) :
    M.smul (S.deriv i) (ω.coeff (emp d)) = M.zero := by
  let v : Fin d → Bool := fun j => decide (j = i)
  have hv : v i = true := by simp [v]
  have e : setFalse v i = emp d := by
    funext j; by_cases hj : j = i <;> simp [setFalse, emp, v, hj]
  have hw := weight_setFalse v i hv
  rw [e, w_emp] at hw
  have h1 : (dDRFun S M 0 ω).coeff v = M.zero := by rw [h]; rfl
  rw [d_pos S M _ v hw.symm, sum_single' M _ i, if_pos hv, e] at h1
  · have h2 := congrArg (applySign M (countTrueBelow v i.val)) h1
    rwa [sign_self, sign_zero] at h2
  · intro j hj; rw [if_neg]; simp [v, hj]

theorem gm0 : IsGaussManinCohom S M 0 (rightAdjoint S.DX S.DY (tB S) M) := by
  refine ⟨fun φ => Quot.mk _ ⟨form0 S M (φ.toFun (qB S S.DX.one)),
      form0_closed S M _ (hom_hor S M φ)⟩,
    Quot.lift (fun z => ofHor S M (z.val.coeff (emp d)) (closed_hor S M z.val z.property))
      (fun a b h => by
        have h : a.val = b.val := h
        have : a = b := Subtype.ext h
        rw [this]), ?_, ?_, ?_, ?_⟩
  · intro φ
    apply hom_ext
    intro x
    refine Quotient.inductionOn x (fun r => ?_)
    show M.smul r (if bitWeight (emp d) = 0 then φ.toFun (qB S S.DX.one) else M.zero) = _
    rw [if_pos w_emp]
    exact (φ.map_smul r (qB S S.DX.one)).symm.trans
      (congrArg φ.toFun (congrArg (qB S) (S.DX.mul_one r)))
  · intro y
    refine Quot.inductionOn y (fun z => ?_)
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    apply form_ext
    intro v
    show (if bitWeight v = 0 then M.smul S.DX.one (z.val.coeff (emp d)) else M.zero) = _
    split
    · next h => rw [M.one_smul, eq_emp v h]
    · next h => exact (z.val.support v h).symm
  · intro _
    apply hom_ext
    intro x
    refine Quotient.inductionOn x (fun r => ?_)
    exact smul_zero M r
  · intro r z1 z2 hz hsz
    constructor
    · apply hom_ext
      intro x
      refine Quotient.inductionOn x (fun a => ?_)
      exact (M.smul_add _ _ _).symm
    · apply hom_ext
      intro x
      refine Quotient.inductionOn x (fun a => ?_)
      exact M.mul_smul _ _ _

def cSub : Sub (res S.incl M) where
  P x := InDerivIm S M x
  zero := ⟨fun _ => M.zero, (sum_zero M _ (fun _ => smul_zero M _) d).symm⟩
  add x y := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i => M.add (a i) (b i), ?_⟩
    refine (sum_add M _ _ d).symm.trans ?_
    congr 1; funext i; exact (M.smul_add _ _ _).symm
  neg x := by
    rintro ⟨a, rfl⟩
    refine ⟨fun i => M.neg (a i), ?_⟩
    refine (sum_neg M _ d).trans ?_
    congr 1; funext i; exact (smul_neg M _ _).symm
  smul r x := by
    rintro ⟨a, rfl⟩
    refine ⟨fun i => M.smul (S.incl.toFun r) (a i), ?_⟩
    refine (sum_smul M _ _ d).trans ?_
    congr 1; funext i
    rw [← M.mul_smul, ← M.mul_smul, S.deriv_incl_comm]

def Fs : LeftMod S.DY := quo (res S.incl M) (cSub S M)

theorem top_closed (ω : DRForm S M d) : dDRFun S M d ω = drZero S M (d+1) := by
  apply form_ext; intro v
  have : bitWeight v ≤ d := count_le v d
  exact (dDRFun S M d ω).support v (by omega)

theorem top_ext {a b : DRForm S M d} (h : a.coeff (ful d) = b.coeff (ful d)) : a = b := by
  apply form_ext; intro v
  by_cases hv : bitWeight v = d
  · rw [eq_ful v hv, h]
  · rw [a.support v hv, b.support v hv]

def formd (m : M.M) : DRForm S M d where
  coeff v := if bitWeight v = d then m else M.zero
  support _ hv := if_neg hv
end dr

theorem bP_top {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (ω : DRForm S M d) :
    bP S M d ω ↔ InDerivIm S M (ω.coeff (ful d)) := by
  cases d with
  | zero =>
    constructor
    · intro h
      have h : ω = drZero S M 0 := h
      rw [h]; exact ⟨fun _ => M.zero, rfl⟩
    · rintro ⟨c, hc⟩
      exact top_ext S M hc
  | succ j =>
    constructor
    · rintro ⟨η, rfl⟩
      refine ⟨fun i => applySign M (countTrueBelow (ful (j+1)) i.val)
        (η.coeff (setFalse (ful (j+1)) i)), ?_⟩
      rw [d_pos S M _ _ w_ful]
      congr 1; funext i
      rw [if_pos (show ful (j+1) i = true from rfl), sign_smul]
    · rintro ⟨c, hc⟩
      let η : DRForm S M j :=
        { coeff := fun v => if bitWeight v = j then sumMod M (fun i => if v i = true then M.zero
            else applySign M (countTrueBelow (ful (j+1)) i.val) (c i)) (j+1) else M.zero
          support := fun v hv => if_neg hv }
      refine ⟨η, top_ext S M ?_⟩
      rw [hc, d_pos S M _ _ w_ful]
      congr 1; funext i
      have hw := weight_setFalse (ful (j+1)) i rfl
      rw [w_ful] at hw
      have e : η.coeff (setFalse (ful (j+1)) i) =
          applySign M (countTrueBelow (ful (j+1)) i.val) (c i) := by
        show (if _ then _ else _) = _
        rw [if_pos (by omega), sum_single' M _ i]
        · rw [setFalse_self]; rfl
        · intro k hk; rw [setFalse_ne _ hk]; rfl
      rw [if_pos (show ful (j+1) i = true from rfl), e, sign_smul, sign_self]

theorem gmd {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) :
    IsGaussManinCohom S M d (Fs S M) := by
  have hc : ∀ m, (formd S M m).coeff (ful d) = m := fun m => if_pos w_ful
  have hs : ∀ a b : M.M, CoinvarRel S M a b →
      DRBoundaryRel S M d ⟨formd S M a, top_closed S M _⟩ ⟨formd S M b, top_closed S M _⟩ := by
    intro a b h
    refine (rel_iff S M d _ _).mpr ((bP_top S M _).mpr ?_)
    show InDerivIm S M (M.add ((formd S M a).coeff (ful d)) (M.neg ((formd S M b).coeff (ful d))))
    rw [hc, hc]; exact h
  refine ⟨Quotient.lift (fun m : M.M => Quot.mk _ ⟨formd S M m, top_closed S M _⟩)
      (fun a b h => Quot.sound (hs a b h)),
    Quot.lift (fun z => Quotient.mk (qSet (res S.incl M) (cSub S M)) (z.val.coeff (ful d)))
      (fun a b h => Quotient.sound ((bP_top S M _).mp ((rel_iff S M d a b).mp h))),
    ?_, ?_, ?_, ?_⟩
  · intro x
    exact Quotient.inductionOn x (fun m => congrArg (Quotient.mk _) (hc m))
  · intro y
    refine Quot.inductionOn y (fun z => ?_)
    exact congrArg (Quot.mk _) (Subtype.ext (top_ext S M (hc _)))
  · intro _; rfl
  · intro r z1 z2 hz hsz; exact ⟨rfl, rfl⟩

def idIso {A : AssocRing} (M : LeftMod A) : LeftModIso A M M where
  toHom := ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩
  invHom := ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem shift {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat) :
    gmCohomCarrier S M ((k : Int) - (d : Int)) = drCohomCarrier S M k := by
  have h : gmDegree d ((k : Int) - (d : Int)) = some k := by
    unfold gmDegree
    rw [if_pos (by omega)]
    congr 1; omega
  unfold gmCohomCarrier
  rw [h]

section adj
variable {R S : AssocRing} {B : Bimod R S} {N : LeftMod S} {M : LeftMod R}

def toAdj (φ : LeftModHom R (naivePullback R S B N) M) :
    LeftModHom S N (rightAdjoint R S B M) where
  toFun n :=
    { toFun := fun b => φ.toFun (pureTensor b n)
      map_add := fun x y =>
        (congrArg φ.toFun (Quotient.sound (TensorRel.add_left x y n))).trans
          (φ.map_add (pureTensor x n) (pureTensor y n))
      map_smul := fun r x => φ.map_smul r (pureTensor x n) }
  map_add x y := hom_ext (fun b =>
    (congrArg φ.toFun (Quotient.sound (TensorRel.add_right b x y))).trans
      (φ.map_add (pureTensor b x) (pureTensor b y)))
  map_smul s x := hom_ext (fun b =>
    congrArg φ.toFun (Quotient.sound (TensorRel.symm (TensorRel.smul_mid b s x))))

def ev (ψ : LeftModHom S N (rightAdjoint R S B M)) : TensorExpr R S B N → M.M
  | .zero => M.zero
  | .pure b n => (ψ.toFun n).toFun b
  | .add x y => M.add (ev ψ x) (ev ψ y)
  | .neg x => M.neg (ev ψ x)

theorem ev_rel (ψ : LeftModHom S N (rightAdjoint R S B M)) {x y : TensorExpr R S B N}
    (h : TensorRel R S B N x y) : ev ψ x = ev ψ y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | add_congr _ _ h1 h2 => simp only [ev, h1, h2]
  | neg_congr _ h => simp only [ev, h]
  | add_assoc _ _ _ => exact M.add_assoc _ _ _
  | zero_add _ => exact M.zero_add _
  | add_comm _ _ => exact M.add_comm _ _
  | add_left_neg _ => exact M.add_left_neg _
  | add_left b1 b2 n => exact (ψ.toFun n).map_add b1 b2
  | add_right b n1 n2 =>
    show (ψ.toFun (N.add n1 n2)).toFun b = _
    rw [ψ.map_add]; rfl
  | smul_mid b s n =>
    show _ = (ψ.toFun (N.smul s n)).toFun b
    rw [ψ.map_smul]; rfl

theorem ev_smul (ψ : LeftModHom S N (rightAdjoint R S B M)) (r : R.R) (x : TensorExpr R S B N) :
    ev ψ (tensorExprSmul r x) = M.smul r (ev ψ x) := by
  induction x with
  | zero => exact (smul_zero M r).symm
  | pure b n => exact (ψ.toFun n).map_smul r b
  | add x y h1 h2 => simp only [ev, tensorExprSmul, h1, h2, M.smul_add]
  | neg x h => simp only [ev, tensorExprSmul, h, smul_neg]

def ofAdj (ψ : LeftModHom S N (rightAdjoint R S B M)) :
    LeftModHom R (naivePullback R S B N) M where
  toFun := Quotient.lift (ev ψ) (fun _ _ h => ev_rel ψ h)
  map_add x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)
  map_smul r x := Quotient.inductionOn x (fun e => ev_smul ψ r e)

theorem ev_to (φ : LeftModHom R (naivePullback R S B N) M) (e : TensorExpr R S B N) :
    ev (toAdj φ) e = φ.toFun (Quotient.mk (tensorSetoid R S B N) e) := by
  induction e with
  | zero => exact (hom_zero φ).symm
  | pure b n => rfl
  | add x y h1 h2 =>
    simp only [ev, h1, h2]; exact (φ.map_add _ _).symm
  | neg x h => simp only [ev, h]; exact (hom_neg φ _).symm
end adj

def S1 : RelDiffSys 1 where
  DY := intRing
  DX := intRing
  incl := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  deriv := fun _ => (2 : Int)
  deriv_comm _ _ := rfl
  deriv_incl_comm _ p := Int.mul_comm 2 p

theorem S1_rel (a b : Int) : CoinvarRel S1 (reg intRing) a b ↔ a % 2 = b % 2 := by
  constructor
  · rintro ⟨c, hc⟩
    have hc : a + -b = 0 + 2 * (show Int from c ⟨0, Nat.zero_lt_one⟩) := hc
    generalize (show Int from c ⟨0, Nat.zero_lt_one⟩) = t at hc
    omega
  · intro h
    refine ⟨fun _ => ((a - b) / 2 : Int), ?_⟩
    show a + -b = 0 + 2 * ((a - b) / 2)
    omega

def al : LeftModHom intRing (reg intRing) (reg intRing) where
  toFun x := Int.mul 2 x
  map_add x y := Int.mul_add 2 x y
  map_smul r x := Int.mul_left_comm 2 r x

theorem two_inj (x y : Int) (h : 2 * x = 2 * y) : x = y := by omega
theorem two_zero (x : Int) (h : 2 * x = 0) : x = 0 := by omega

end OMA.Aux373694

open OMA.S_mo_373694 OMA.Aux373694 in
theorem OMA.solution : type_of% @OMA.S_mo_373694.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S B N M
    refine ⟨toAdj, ofAdj, ?_, ?_, fun _ _ _ => rfl⟩
    · intro φ
      exact hom_ext (fun x => Quotient.inductionOn x (fun e => ev_to φ e))
    · intro ψ
      exact hom_ext (fun n => hom_ext (fun b => rfl))
  · intro R S B M1 M2 M3 u v hu hv
    refine ⟨?_, ?_, ?_⟩
    · intro ψ ψ' h
      exact hom_ext (fun b => hu _ _ (congrArg (fun f => LeftModHom.toFun f b) h))
    · intro ψ
      exact hom_ext (fun b => hv _)
    · intro sec φ h
      have hk : ∀ b, v.toFun (φ.toFun b) = M3.zero :=
        fun b => congrArg (fun f => LeftModHom.toFun f b) h
      refine ⟨⟨fun b => (sec _ (hk b)).1, ?_, ?_⟩, ?_⟩
      · intro x y; apply hu
        rw [u.map_add, (sec _ _).2, (sec _ _).2, (sec _ _).2, φ.map_add]
      · intro r x; apply hu
        rw [u.map_smul, (sec _ _).2, (sec _ _).2, φ.map_smul]
      · exact hom_ext (fun b => (sec _ (hk b)).2)
  · intro d S M k
    exact ⟨d_sq S M k, d_add S M k, d_smul S M k, gm_exists S M k⟩
  · intro d S M
    refine ⟨tB S, qB S, rightAdjoint S.DX S.DY (tB S) M, Fs S M, Fs S M, qB_iff S,
      fun _ _ => rfl, fun _ _ => rfl, gm0 S M, gmd S M,
      ⟨fun m => Quotient.mk (qSet (res S.incl M) (cSub S M)) m,
        fun a b => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩, ⟨idIso _⟩, ⟨idIso _⟩, ?_⟩
    intro k _
    refine ⟨cast (shift S M k).symm, cast (shift S M k), ?_, ?_⟩
    · intro x; simp
    · intro x; simp
  · intro f n
    cases n with
    | zero => simp [zEndComp, weylD, weylT]
    | succ n =>
      show ((n + 1 + 1 : Nat) : Int) * f (n+1) - ((n + 1 : Nat) : Int) * f (n+1) = f (n+1)
      rw [← Int.sub_mul]
      have : ((n + 1 + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) = 1 := by omega
      rw [this, Int.one_mul]
  · intro f
    constructor
    · intro h n
      have h1 : ((n + 1 : Nat) : Int) * f (n+1) = 0 := h n
      rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · omega
      · exact h2
    · intro h n
      show ((n + 1 : Nat) : Int) * f (n+1) = 0
      rw [h n, Int.mul_zero]
  · refine ⟨S1, reg intRing, fun m => Int.emod m 2, rfl, fun m hm => two_zero m hm,
      fun a b => (S1_rel a b).symm, ⟨(0 : Int), (1 : Int), by decide⟩, al,
      fun x y h => two_inj x y h, (1 : Int), (0 : Int), ?_, ?_⟩
    · intro h; exact absurd ((S1_rel _ _).mp h) (by decide)
    · exact (S1_rel _ _).mpr (by decide)
