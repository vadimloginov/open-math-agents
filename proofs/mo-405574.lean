import OMAStatements.S_mo_405574
import Mathlib

-- Problem: mo-405574
-- Upstream: https://mathoverflow.net/questions/405574
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_405574
open OMA.S_mo_405574
variable (F : OMA.S_mo_405574.OrderedField)

section
local instance cr : CommRing F.Carrier :=
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.neg_add_cancel F.mul_assoc
    F.mul_comm F.one_mul F.left_distrib

lemma az (a b : F.Carrier) : F.add a b = a + b := rfl
lemma mz (a b : F.Carrier) : F.mul a b = a * b := rfl
lemma nz (a : F.Carrier) : F.neg a = -a := rfl
lemma zz : F.zero = 0 := rfl
lemma oz : F.one = 1 := rfl

lemma cancel (a : F.Carrier) (ha : a ≠ 0) {b : F.Carrier} (h : a * b = 0) : b = 0 := by
  have e : F.inv a * a = 1 := F.inv_mul_cancel ha
  rw [← one_mul b, ← e, mul_assoc, h, mul_zero]

lemma nePos {a : F.Carrier} (h : F.lt F.zero a) : a ≠ 0 := by
  intro e
  change a = F.zero at e
  rw [e] at h
  exact F.lt_asymm h h

lemma posN (n : ℕ) : F.lt F.zero (F.ofNat (n+1)) := by
  induction n with
  | zero => simpa only [OrderedField.ofNat, F.zero_add] using F.zero_lt_one
  | succ n ih =>
    apply F.lt_trans ih
    change F.lt _ (F.add (F.ofNat (n+1)) F.one)
    simpa only [F.add_comm (F.ofNat (n+1)) F.zero, F.zero_add] using
      F.add_lt_add_left F.zero_lt_one (F.ofNat (n+1))

lemma natEq (n : ℕ) : F.ofNat n = (n : F.Carrier) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OrderedField.ofNat, az, ih, oz, Nat.cast_succ]

lemma invN (n : ℕ) : F.inv (F.ofNat (n+1)) * F.ofNat (n+1) = 1 :=
  F.inv_mul_cancel (nePos F (posN F n))

variable {F} (H : EvenCohomology3 F)
lemma z22 (y : H.H2) : H.mul22 H.zero2 y = H.zero4 := by
  simpa only [H.smul2_zero_scalar, H.smul4_zero_scalar] using H.mul22_smul_left F.zero y y
lemma z24 (y : H.H4) : H.mul24 H.zero2 y = F.zero := by
  simpa only [H.smul2_zero_vec, mz, zz, zero_mul] using H.mul24_smul_left F.zero H.zero2 y
lemma z42 (y : H.H2) : H.mul24 y H.zero4 = F.zero := by
  simpa only [H.smul4_zero_vec, mz, zz, zero_mul] using H.mul24_smul_right F.zero y H.zero4

lemma groupEq {A : Type} (z : A) (a : A → A → A) (n : A → A)
    (c : ∀ x y, a x y = a y x) (s : ∀ x y w, a (a x y) w = a x (a y w))
    (l : ∀ x, a z x = x) (i : ∀ x, a (n x) x = z) (x y : A) :
    a x (n y) = z ↔ x = y := by
  constructor
  · intro h
    calc
      x = a x (a (n y) y) := by rw [i, c, l]
      _ = y := by rw [← s, h, l]
  · rintro rfl
    rw [c, i]

lemma negZero : H.neg2 H.zero2 = H.zero2 := by
  simpa only [H.add2_comm (H.neg2 H.zero2), H.zero2_add] using H.neg2_add H.zero2

variable (X : SmoothProjectiveThreefoldData F) (E : X.K)

lemma evalLine (h : X.inLeftRad E) (D : X.H.H2)
    (L : X.K) (hl : X.ch L = CohomClass.exp2 X.H D) :
    (X.ch E).c0 * X.td.c3 +
    ((X.ch E).c0 * X.H.mul24 D X.td.c2 + X.H.mul24 (X.H.neg2 (X.ch E).c1) X.td.c2) +
    ( ((X.ch E).c0 * (F.inv (F.ofNat 2) * X.H.mul24 X.td.c1 (X.H.mul22 D D)) +
      X.H.mul24 X.td.c1 (X.H.mul22 (X.H.neg2 (X.ch E).c1) D)) +
      X.H.mul24 X.td.c1 (X.ch E).c2 +
      (( (X.ch E).c0 * (F.inv (F.ofNat 6) * X.H.mul24 D (X.H.mul22 D D)) +
        F.inv (F.ofNat 2) * X.H.mul24 (X.H.neg2 (X.ch E).c1) (X.H.mul22 D D)) +
        (X.H.mul24 D (X.ch E).c2 + -(X.ch E).c3))) = 0 := by
  have e := h L
  rw [X.hrr, hl] at e
  simpa only [CohomClass.mul, CohomClass.dual, CohomClass.exp2, X.td_c0,
    X.H.smul2_one, X.H.smul4_one, X.H.mul24_add_left, X.H.mul24_add_right,
    X.H.mul24_smul_left, X.H.mul24_smul_right, az, mz, nz, oz, zz, one_mul, mul_one] using e

lemma cubic (a b c d : F.Carrier)
    (h : ∀ n : ℕ, a * (n : F.Carrier)^3 + b * (n : F.Carrier)^2 + c * n + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num at h0 h1 h2 h3
  have six : (6 : F.Carrier) ≠ 0 := by
    have e := nePos F (posN F 5)
    rw [natEq] at e
    norm_num at e
    exact e
  have ha : a = 0 := by
    apply cancel F 6 six
    linear_combination h3 - 3*h2 + 3*h1 - h0
  have hb : b = 0 := by
    apply cancel F 6 six
    linear_combination 3*h2 - 6*h1 + 3*h0 - 18*ha
  exact ⟨ha, hb, by linear_combination h1 - ha - hb - h0, h0⟩

lemma scale22 (x y : H.H2) (t : F.Carrier) :
    H.mul22 x (H.smul2 t y) = H.smul4 t (H.mul22 x y) := by
  rw [H.mul22_comm, H.mul22_smul_left, H.mul22_comm]

lemma coeff (h : X.inLeftRad E) (D : X.H.H2) (hd : X.NS D) :
    let u := X.H.neg2 (X.ch E).c1
    let a := (X.ch E).c0
    let v := (X.ch E).c2
    a * X.H.mul24 D (X.H.mul22 D D) = 0 ∧
    a * X.H.mul24 X.td.c1 (X.H.mul22 D D) + X.H.mul24 u (X.H.mul22 D D) = 0 ∧
    a * X.H.mul24 D X.td.c2 + X.H.mul24 X.td.c1 (X.H.mul22 u D) + X.H.mul24 D v = 0 ∧
    a * X.td.c3 + X.H.mul24 u X.td.c2 + X.H.mul24 X.td.c1 v + -(X.ch E).c3 = 0 := by
  obtain ⟨r, hr, line⟩ := X.lineBundle_ch D hd
  let u := X.H.neg2 (X.ch E).c1
  let a := (X.ch E).c0
  let v := (X.ch E).c2
  have hc := cubic (F := F)
    (r * (r * (r * (F.inv (F.ofNat 6) * (a * X.H.mul24 D (X.H.mul22 D D))))))
    (r * (r * (F.inv (F.ofNat 2) * (a * X.H.mul24 X.td.c1 (X.H.mul22 D D) +
      X.H.mul24 u (X.H.mul22 D D)))))
    (r * (a * X.H.mul24 D X.td.c2 + X.H.mul24 X.td.c1 (X.H.mul22 u D) + X.H.mul24 D v))
    (a * X.td.c3 + X.H.mul24 u X.td.c2 + X.H.mul24 X.td.c1 v + -(X.ch E).c3) (by
      intro n
      obtain ⟨L, hl⟩ := line (Int.ofNat 0) (Int.ofNat n)
      change X.ch L = CohomClass.exp2 X.H (X.H.add2 (X.H.smul2 F.zero X.ample)
        (X.H.smul2 (F.mul (F.ofNat n) r) D)) at hl
      rw [X.H.smul2_zero_scalar, X.H.zero2_add, mz, natEq] at hl
      have e := evalLine X E h _ L hl
      simp only [X.H.mul22_smul_left, scale22, X.H.mul24_smul_left,
        X.H.mul24_smul_right, mz] at e
      dsimp only [a, u, v]
      linear_combination e)
  have undo (n : ℕ) {b : F.Carrier} (he : F.inv (F.ofNat (n+1)) * b = 0) : b = 0 := by
    rw [← one_mul b, ← invN F n, mul_comm (F.inv _), mul_assoc, he, mul_zero]
  exact ⟨undo 5 (cancel F r hr (cancel F r hr (cancel F r hr hc.1))),
    undo 1 (cancel F r hr (cancel F r hr hc.2.1)), cancel F r hr hc.2.2.1, hc.2.2.2⟩

lemma hodge (x : X.H.H2) (hx : X.NS x)
    (h : ∀ D, X.NS D → X.H.mul24 D (X.H.mul22 X.ample x) = F.zero) :
    x = X.H.zero2 := by
  refine (X.hodge_index_neg_def x hx (h _ X.ample_mem)).resolve_left ?_
  rw [X.H.mul24_mul22_comm, h _ hx]
  exact fun e => F.lt_asymm e e

lemma add22 (x y z : H.H2) :
    H.mul22 x (H.add2 y z) = H.add4 (H.mul22 x y) (H.mul22 x z) := by
  rw [H.mul22_comm, H.mul22_add_left, H.mul22_comm y, H.mul22_comm z]

lemma vanish (h : X.inLeftRad E) : X.ch E = CohomClass.zero X.H := by
  have ha := coeff X E h _ X.ample_mem
  have rank := cancel F _ (nePos F X.ample_cube_pos) ((mul_comm _ _).trans ha.1)
  let u := X.H.neg2 (X.ch E).c1
  have sq (D) (hd : X.NS D) : X.H.mul24 u (X.H.mul22 D D) = 0 := by
    simpa only [rank, zero_mul, zero_add] using (coeff X E h D hd).2.1
  have hu : u = X.H.zero2 := by
    apply hodge X u (X.NS_neg (X.ch1_mem_NS E))
    intro D hd
    have e := sq _ (X.NS_add X.ample_mem hd)
    simp only [X.H.mul22_add_left, add22, X.H.mul24_add_right, az,
      sq _ hd, sq _ X.ample_mem, X.H.mul22_comm D X.ample] at e
    rw [X.H.mul22_comm, X.H.mul24_mul22_comm, X.H.mul22_comm D X.ample, zz]
    apply cancel F 2
    · have ne := nePos F (posN F 1)
      rw [natEq] at ne
      norm_num at ne
      exact ne
    linear_combination e
  have h1 : (X.ch E).c1 = X.H.zero2 := by
    have e := X.H.neg2_add (X.ch E).c1
    change X.H.add2 u _ = _ at e
    rwa [hu, X.H.zero2_add] at e
  obtain ⟨w, hw, ew⟩ := X.ch2_in_lefschetz_NS E
  have hv : w = X.H.zero2 := by
    apply hodge X w hw
    intro D hd
    rw [← ew]
    have e := (coeff X E h D hd).2.2.1
    simp only [rank, h1, negZero, z22, z42, zz, zero_mul, zero_add] at e
    exact e
  rw [hv, X.H.mul22_comm, z22] at ew
  have e := ha.2.2.2
  simp only [rank, h1, negZero, ew, z24, z42, zz, zero_mul, zero_add, neg_eq_zero] at e
  change CohomClass.mk (X.ch E).c0 (X.ch E).c1 (X.ch E).c2 (X.ch E).c3 = _
  rw [rank, h1, ew, e]
  rfl

lemma radical : X.inLeftRad E ↔ X.ch E = CohomClass.zero X.H := by
  refine ⟨vanish X E, ?_⟩
  intro he G
  rw [X.hrr, he]
  simp only [CohomClass.mul, CohomClass.zero, CohomClass.dual, negZero,
    X.H.smul2_zero_scalar, X.H.smul2_zero_vec, X.H.smul4_zero_scalar,
    X.H.smul4_zero_vec, X.H.zero2_add, X.H.zero4_add, z22, z24, z42]
  simp only [az, mz, nz, zz, neg_zero, zero_mul, mul_zero, zero_add]

lemma equivCh (G : X.K) : X.numEquiv E G ↔ X.ch E = X.ch G := by
  unfold SmoothProjectiveThreefoldData.numEquiv
  rw [radical, X.ch_add, X.ch_neg]
  generalize X.ch E = a
  generalize X.ch G = b
  cases a
  cases b
  simp only [CohomClass.add, CohomClass.neg, CohomClass.zero, CohomClass.mk.injEq,
    groupEq F.zero F.add F.neg F.add_comm F.add_assoc F.zero_add F.neg_add_cancel,
    groupEq X.H.zero2 X.H.add2 X.H.neg2 X.H.add2_comm X.H.add2_assoc X.H.zero2_add X.H.neg2_add,
    groupEq X.H.zero4 X.H.add4 X.H.neg4 X.H.add4_comm X.H.add4_assoc X.H.zero4_add X.H.neg4_add]

end
abbrev Q : OMA.S_mo_405574.OrderedField where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := Inv.inv
  lt := (· < ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := mul_add
  inv_mul_cancel := inv_mul_cancel₀
  zero_lt_one := zero_lt_one
  lt_asymm := lt_asymm
  lt_trans := lt_trans
  lt_trichotomy := lt_trichotomy
  add_lt_add_left := fun h c => add_lt_add_right h c
  mul_pos := mul_pos

abbrev R : EvenCohomology3 Q where
  H2 := ℚ × ℚ
  H4 := ℚ × ℚ
  zero2 := 0
  zero4 := 0
  add2 := (· + ·)
  add4 := (· + ·)
  neg2 := (-·)
  neg4 := (-·)
  smul2 := fun (c : ℚ) x => (c*x.1,c*x.2)
  smul4 := fun (c : ℚ) x => (c*x.1,c*x.2)
  mul22 := fun x y => (x.1*y.1-x.2*y.2,-(x.1*y.2+x.2*y.1))
  mul24 := fun x y => x.1*y.1+x.2*y.2
  add2_comm := add_comm
  add2_assoc := add_assoc
  zero2_add := zero_add
  neg2_add := neg_add_cancel
  smul2_one := by intros; ext <;> simp
  smul2_zero_scalar := by intros; ext <;> simp
  smul2_zero_vec := by intros; ext <;> simp
  smul2_add := by intros; ext <;> simp <;> ring!
  add_smul2 := by intros; ext <;> simp <;> ring!
  smul2_mul := by intros; ext <;> simp <;> ring!
  add4_comm := add_comm
  add4_assoc := add_assoc
  zero4_add := zero_add
  neg4_add := neg_add_cancel
  smul4_one := by intros; ext <;> simp
  smul4_zero_scalar := by intros; ext <;> simp
  smul4_zero_vec := by intros; ext <;> simp
  smul4_add := by intros; ext <;> simp <;> ring!
  add_smul4 := by intros; ext <;> simp <;> ring!
  smul4_mul := by intros; ext <;> simp <;> ring!
  mul22_comm := by intros; ext <;> simp <;> ring
  mul22_add_left := by intros; ext <;> simp <;> ring
  mul22_smul_left := by intros; ext <;> simp <;> ring!
  mul24_add_left := by intros; simp [Q]; ring!
  mul24_add_right := by intros; simp [Q]; ring!
  mul24_smul_left := by intros; simp [Q]; ring!
  mul24_smul_right := by intros; simp [Q]; ring!
  mul24_mul22_comm := by intros; simp [Q]; ring!

def model : SmoothProjectiveThreefoldData Q where
  H := R
  K := CohomClass R
  kZero := CohomClass.zero R
  kAdd := CohomClass.add
  kNeg := CohomClass.neg
  kAdd_comm := by
    intro x y
    simp [CohomClass.add, R, Q, add_comm]
  kAdd_assoc := by
    intro x y z
    simp [CohomClass.add, R, Q, add_assoc]
  kZero_add := by
    intro x
    cases x
    simp [CohomClass.add, CohomClass.zero, R, Q]
  kNeg_add := by
    intro x
    simp [CohomClass.add, CohomClass.neg, CohomClass.zero, R, Q]
  ch := id
  ch_zero := rfl
  ch_add := fun _ _ => rfl
  ch_neg := fun _ => rfl
  td := ⟨Q.one,R.zero2,R.zero4,Q.zero⟩
  td_c0 := rfl
  chi := fun x y => ((x.dual.mul y).mul ⟨Q.one,R.zero2,R.zero4,Q.zero⟩).c3
  hrr := fun _ _ => rfl
  NS := fun _ => True
  NS_zero := trivial
  NS_add := fun _ _ => trivial
  NS_neg := fun _ => trivial
  NS_smul := by intros; trivial
  ample := ((1,0) : ℚ × ℚ)
  ample_mem := trivial
  lineBundle_ch := fun _ _ => ⟨Q.one, by change (1 : ℚ) ≠ 0; exact one_ne_zero,
    fun _ _ => ⟨_,rfl⟩⟩
  ch1_mem_NS := fun _ => trivial
  ch2_in_lefschetz_NS := by
    intro x
    let y : ℚ × ℚ := x.c2
    refine ⟨((y.1,-y.2) : ℚ × ℚ), trivial, ?_⟩
    change y = ((1*y.1-0*(-y.2), -(1*(-y.2)+0*y.1)) : ℚ × ℚ)
    simp
  ample_cube_pos := by norm_num [R,Q]
  hodge_index_neg_def := by
    rintro ⟨a,b⟩ _ h
    simp [R,Q] at h ⊢
    subst a
    by_cases hb : b = 0
    · simp [hb]
    · left
      nlinarith [sq_pos_of_ne_zero hb]

end OMA.Aux_mo_405574

open OMA.Aux_mo_405574 OMA.S_mo_405574

theorem OMA.solution : type_of% @OMA.S_mo_405574.main := by
  constructor
  · intro F X
    refine ⟨radical X, ?_, ?_⟩
    · rintro ⟨E,h,hn⟩
      exact hn (vanish X E h)
    · refine ⟨Quot.lift X.ch (fun a b h => (equivCh X a b).mp h), fun _ => rfl, ?_⟩
      intro a b
      induction a using Quot.inductionOn with
      | h a =>
        induction b using Quot.inductionOn with
        | h b => exact fun e => Quot.sound ((equivCh X a b).mpr e)
  · let e : CohomClass R := ⟨Q.zero, ((0,1) : ℚ × ℚ), R.zero4, Q.zero⟩
    have ne : e.c1 ≠ R.zero2 := by
      intro eq
      exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.snd eq)
    refine ⟨Q,model,e,rfl,ne,?_,?_,?_⟩
    · change R.mul24 ((1,0) : ℚ × ℚ) (R.mul22 ((1,0) : ℚ × ℚ) ((0,1) : ℚ × ℚ)) = Q.zero
      norm_num [R,Q]
    · change Q.lt (R.mul24 ((1,0) : ℚ × ℚ) (R.mul22 ((0,1) : ℚ × ℚ) ((0,1) : ℚ × ℚ))) Q.zero
      norm_num [R,Q]
    · intro h
      exact ne (congrArg CohomClass.c1 (vanish model e h))
