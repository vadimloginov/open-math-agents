import OMAStatements.S_mo_196720
import Mathlib

-- Problem: mo-196720
-- Upstream: https://mathoverflow.net/questions/196720
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_196720
open OMA.S_mo_196720
noncomputable section
variable {C : CutPasteCategory}

def mk (l : List (Int × C.Obj)) : K0 C := Quot.mk _ l

local instance : Zero (K0 C) := ⟨mk []⟩
local instance : Add (K0 C) := ⟨fun x y =>
  Quot.lift (fun l => Quot.lift (fun r => mk (C := C) (l ++ r))
    (fun _ _ h => Quot.sound (.append_cong (.refl l) h)) y)
    (fun _ _ h => Quot.inductionOn y fun r => Quot.sound (.append_cong h (.refl r))) x⟩

lemma assoc (a b c : K0 C) : a + b + c = a + (b + c) := by
  refine Quot.inductionOn a fun l => Quot.inductionOn b fun m => Quot.inductionOn c fun n => ?_
  exact congrArg (mk (C := C)) (List.append_assoc l m n)

lemma commute (a b : K0 C) : a + b = b + a := by
  have move (x : Int × C.Obj) (m : List (Int × C.Obj)) :
      mk (C := C) [x] + mk m = mk m + mk [x] := by
    induction m with
    | nil => rfl
    | cons y ys ih =>
      change mk [x] + (mk [y] + mk ys) = mk [y] + (mk ys + mk [x])
      rw [← ih, ← assoc, ← assoc]
      exact congrArg (· + mk ys) (show mk (C := C) [x] + mk [y] = mk [y] + mk [x] from
        Quot.sound (.swap x y []))
  refine Quot.inductionOn a fun l => Quot.inductionOn b fun m => ?_
  induction l with
  | nil => exact congrArg (mk (C := C)) (List.append_nil m).symm
  | cons x xs ih =>
    change mk (C := C) [x] + mk xs + mk m = mk m + (mk [x] + mk xs)
    rw [assoc, show mk (C := C) xs + mk m = mk m + mk xs from ih, ← assoc, move, assoc]

lemma inverse (a : K0 C) : ∃ b, b + a = 0 := by
  refine Quot.inductionOn a fun l => ?_
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨b,h⟩ := ih
    change b + mk xs = 0 at h
    refine ⟨mk [(-x.1,x.2)] + b, ?_⟩
    change _ + (mk (C := C) [x] + mk xs) = _
    rw [assoc, ← assoc b, commute b, assoc _ b, h]
    have hz : ∀ a : K0 C, a + 0 = a := fun a => by rw [commute]; exact Quot.inductionOn a fun _ => rfl
    rw [hz]
    exact Quot.sound ((K0Rel.coeff_add (-x.1) x.1 x.2 []).trans (by
      rw [neg_add_cancel]; exact .coeff_zero _ _))

local instance : Neg (K0 C) := ⟨fun a => (inverse a).choose⟩
local instance kg : AddCommGroup (K0 C) where
  add_assoc := assoc
  add_comm := commute
  zero_add a := Quot.inductionOn a fun _ => rfl
  add_zero a := by rw [commute]; exact Quot.inductionOn a fun _ => rfl
  neg_add_cancel a := (inverse a).choose_spec
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A : Type} [AddCommGroup A]
def total (f : C.Obj → A) (l : List (Int × C.Obj)) := (l.map fun x => x.1 • f x.2).sum

def lift (f : C.Obj → A) (e : f C.empty = 0)
    (s : ∀ x z u, C.CutRel x z u → f x = f z + f u) : K0 C →+ A where
  toFun := Quot.lift (total (C := C) f) (by
    intro l m h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | append_cong _ _ i j => simp only [total,List.map_append,List.sum_append] at *; rw [i,j]
    | swap => simp [total, add_left_comm]
    | coeff_add => simp [total, add_smul, add_assoc]
    | coeff_zero => simp [total]
    | empty_zero => simp [total,e]
    | scissor c h l => simp [total,s _ _ _ h, smul_add,add_assoc])
  map_zero' := rfl
  map_add' a b := by
    refine Quot.inductionOn a fun l => Quot.inductionOn b fun m => ?_
    change total (C := C) f (l ++ m) = total (C := C) f l + total (C := C) f m
    simp [total]

lemma gen (f : C.Obj → A) (e s) (x : C.Obj) :
    lift (C := C) f e s (k0Class x) = f x := by
  change total (C := C) f [(1,x)] = _
  simp [total]

lemma extend (f g : K0 C → A)
    (hf : ∀ a b, f (a+b) = f a + f b) (hg : ∀ a b, g (a+b) = g a + g b)
    (h : ∀ x : C.Obj, f (k0Class x) = g (k0Class x)) (a : K0 C) : f a = g a := by
  have z : f 0 = g 0 := by
    have i := hf 0 0
    have j := hg 0 0
    rw [add_zero] at i j
    exact (add_left_cancel ((add_zero _).trans i)).symm.trans (add_left_cancel ((add_zero _).trans j))
  have single (x : C.Obj) (n : ℤ) : f (mk [(n,x)]) = g (mk [(n,x)]) := by
    have step (i j : ℤ) : mk (C := C) [(i+j,x)] = mk [(i,x)] + mk [(j,x)] :=
      Quot.sound (.symm (.coeff_add i j x []))
    induction n using Int.induction_on with
    | zero =>
      rw [show mk (C := C) [(0,x)] = 0 from Quot.sound (.coeff_zero x [])]
      exact z
    | succ i ih => rw [step, hf,hg,ih]; exact congrArg (_ + ·) (h x)
    | pred i ih =>
      apply add_right_cancel (b := f (k0Class x))
      conv_rhs => rhs; rw [h]
      rw [← hf, ← hg]
      change f (mk [(_,x)] + mk [(1,x)]) = g (mk [(_,x)] + mk [(1,x)])
      rw [← step, sub_add_cancel]
      exact ih
  refine Quot.inductionOn a fun l => ?_
  induction l with
  | nil => exact z
  | cons x xs ih =>
    change f (mk [(x.1,x.2)] + mk xs) = g (mk [(x.1,x.2)] + mk xs)
    rw [hf,hg,single]; exact congrArg (_ + ·) ih

lemma emp : k0Class (C := C) C.empty = 0 := Quot.sound (.empty_zero 1 [])
lemma cut (x z u : C.Obj) (h : C.CutRel x z u) :
    k0Class x = k0Class z + k0Class u := Quot.sound (.scissor 1 h [])

def row (x : C.Obj) : K0 C →+ K0 C :=
  lift (C := C) (fun y => k0Class (C.prod x y))
    (by rw [C.prod_comm,C.empty_prod,emp])
    (by intro a b c h; simp only [C.prod_comm x]; exact cut _ _ _ (C.cut_prod_left _ _ _ x h))

lemma rowgen (x y : C.Obj) : row x (k0Class y) = k0Class (C.prod x y) :=
  gen (C := C) (fun y => k0Class (C.prod x y)) _ _ y

def prod : K0 C →+ K0 C →+ K0 C :=
  lift (C := C) row (by
    ext a
    apply extend _ _ (map_add _) (map_add _)
    intro x
    rw [rowgen,C.empty_prod,emp]; rfl) (by
    intro x z u h
    ext a
    apply extend _ _ (map_add _) (map_add _)
    intro y
    simp only [AddMonoidHom.add_apply,rowgen]
    exact cut _ _ _ (C.cut_prod_left _ _ _ y h))

lemma pg (x y : C.Obj) : prod (k0Class x) (k0Class y) = k0Class (C.prod x y) := by
  unfold prod
  rw [gen,rowgen]

def kd (C : CutPasteCategory) : CommRingData (K0 C) where
  zero := 0
  one := k0Class C.pt
  add := (· + ·)
  neg := Neg.neg
  mul a b := prod a b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  left_distrib a := map_add (prod a)
  one_mul := by
    refine extend (fun a => prod (k0Class C.pt) a) id (map_add _) (by intros; rfl) ?_
    intro x
    rw [pg,C.pt_prod]; rfl
  mul_comm a b := by
    refine extend (fun t => prod t b) (fun t => prod b t)
      (by intros; simp) (map_add _) ?_ a
    intro x
    refine extend (fun t => prod (k0Class x) t) (fun t => prod t (k0Class x))
      (map_add _) (by intros; simp) ?_ b
    intro y
    rw [pg,pg,C.prod_comm]
  mul_assoc a b c := by
    refine extend (fun t => prod (prod t b) c) (fun t => prod t (prod b c))
      (by intros; simp) (by intros; simp) ?_ a
    intro x
    refine extend (fun t => prod (prod (k0Class x) t) c) (fun t => prod (k0Class x) (prod t c))
      (by intros; simp) (by intros; simp) ?_ b
    intro y
    refine extend (fun t => prod (prod (k0Class x) (k0Class y)) t)
      (fun t => prod (k0Class x) (prod (k0Class y) t)) (map_add _) (by intros; simp) ?_ c
    intro z
    rw [pg,pg,pg,pg,C.prod_assoc]

abbrev standard {R : Type} (D : CommRingData R) : CommRing R :=
  letI : Add R := ⟨D.add⟩
  letI : Mul R := ⟨D.mul⟩
  letI : Neg R := ⟨D.neg⟩
  letI : Zero R := ⟨D.zero⟩
  letI : One R := ⟨D.one⟩
  CommRing.ofMinimalAxioms D.add_assoc D.zero_add D.add_left_neg D.mul_assoc D.mul_comm
    D.one_mul D.left_distrib

lemma universal {R : Type} (D : CommRingData R) (f : C.Obj → R)
    (e : f C.empty = D.zero) (o : f C.pt = D.one)
    (m : ∀ x y, f (C.prod x y) = D.mul (f x) (f y))
    (s : ∀ x z u, C.CutRel x z u → f x = D.add (f z) (f u)) :
    ∃ φ : OMA.S_mo_196720.RingHom (kd C) D, ∀ x : C.Obj, φ.toFun (k0Class x) = f x := by
  let _ := standard D
  let F := lift (C := C) f e s
  have g : ∀ x : C.Obj, F (k0Class x) = f x := gen f e s
  refine ⟨⟨F, map_zero F, (g C.pt).trans o, map_add F, ?_⟩, g⟩
  intro a b
  refine extend (fun t => F (prod t b)) (fun t => F t * F b)
    (by intros; simp) (by intros; simp [add_mul]) ?_ a
  intro x
  refine extend (fun t => F (prod (k0Class x) t)) (fun t => F (k0Class x) * F t)
    (by intros; simp) (by intros; simp [mul_add]) ?_ b
  intro y
  rw [pg,g,g,g]
  exact m x y

lemma first : Pillar1GrothendieckRingAndPointCounting := by
  intro B
  refine ⟨kd B, emp.symm, rfl, pg, cut, ?_, universal pcfRing B.ptCount B.ptCount_empty
    B.ptCount_pt B.ptCount_prod B.ptCount_cut⟩
  intro R D f e o m s
  refine ⟨universal D f e o m s, ?_⟩
  let _ := standard D
  intro a b ha hb
  exact extend a.toFun b.toFun a.map_add b.map_add fun x => (ha x).trans (hb x).symm

def two (n : ℕ) : PrimePower := ⟨2,n+1,⟨by decide,by intros; omega⟩,by omega⟩

lemma splitEval (P : IntPoly) (x : ℤ) :
    polyEval P x = polyCoeff P 0 + x * polyEval P.tail x := by
  cases P <;> simp [polyEval,polyCoeff]

lemma tailCoeff (P : IntPoly) (i : ℕ) : polyCoeff P.tail i = polyCoeff P (i+1) := by
  cases P <;> rfl

lemma detect (P Q : IntPoly)
    (h : ∀ n : ℕ, polyEval P (2^(n+1)) = polyEval Q (2^(n+1))) : PolyEq P Q := by
  have headEq (U V : IntPoly)
      (k : ∀ n : ℕ, polyEval U (2^(n+1)) = polyEval V (2^(n+1))) :
      polyCoeff U 0 = polyCoeff V 0 := by
    let d := polyCoeff U 0 - polyCoeff V 0
    let n := d.natAbs
    have t := k n
    rw [splitEval U,splitEval V] at t
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (2:ℤ)^(n+1))
    · exact ⟨polyEval V.tail (2^(n+1)) - polyEval U.tail (2^(n+1)), by
        rw [mul_sub]; linarith⟩
    · rw [Int.natAbs_pow]
      exact lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self (n := n+1))
  intro i
  induction i generalizing P Q with
  | zero => exact headEq P Q h
  | succ i ih =>
    rw [← tailCoeff, ← tailCoeff]
    apply ih
    intro n
    have t := h n
    rw [splitEval P,splitEval Q,headEq P Q h] at t
    exact mul_left_cancel₀ (by norm_num : (2:ℤ)^(n+1) ≠ 0) (add_left_cancel t)

variable {R : Type} (D : CommRingData R) (χ : OMA.S_mo_196720.RingHom D pcfRing)
  (L : R) (hL : ∀ q : PrimePower, χ.toFun L q = Int.ofNat q.val)
include hL in
lemma count (P : IntPoly) (q : PrimePower) :
    χ.toFun (polyEvalRing D P L) q = polyEval P q.val := by
  have nat (n : ℕ) : χ.toFun (ringNMul D n D.one) q = (n : ℤ) := by
    induction n with
    | zero => rw [ringNMul,χ.map_zero]; rfl
    | succ n ih =>
      rw [ringNMul,χ.map_add,χ.map_one]
      change χ.toFun _ q + 1 = _
      rw [ih,Nat.cast_succ]
  have int (z : ℤ) : χ.toFun (ringZMul D z D.one) q = z := by
    cases z with
    | ofNat n => exact nat n
    | negSucc n =>
      have t := congrFun ((χ.map_add _ _).symm.trans
        ((congrArg χ.toFun (D.add_left_neg (ringNMul D (n+1) D.one))).trans χ.map_zero)) q
      change χ.toFun (D.neg _) q + χ.toFun _ q = (0:ℤ) at t
      rw [nat] at t
      rw [ringZMul]
      omega
  induction P with
  | nil => rw [polyEvalRing,χ.map_zero]; rfl
  | cons c cs ih =>
    rw [polyEvalRing,χ.map_add,χ.map_mul,polyEval]
    change χ.toFun _ q + χ.toFun L q * χ.toFun _ q = _
    rw [int,hL,ih]
    rfl

lemma equalRing (P Q : IntPoly) (h : PolyEq P Q) :
    polyEvalRing D P L = polyEvalRing D Q L := by
  let _ := standard D
  have split (U : IntPoly) : polyEvalRing D U L =
      ringZMul D (polyCoeff U 0) D.one + L * polyEvalRing D U.tail L := by
    cases U with
    | cons => rfl
    | nil =>
      change (0:R) = 0 + L * 0
      simp
  suffices ∀ n : ℕ, ∀ U V : IntPoly, U.length + V.length ≤ n → PolyEq U V →
      polyEvalRing D U L = polyEvalRing D V L from this _ P Q le_rfl h
  intro n
  induction n with
  | zero =>
    intro U V b _
    simp at b
    rw [b.1,b.2]
  | succ n ih =>
    intro U V b k
    rw [split U,split V,k 0,ih U.tail V.tail (by simp only [List.length_tail]; omega)
      (fun i => by rw [tailCoeff,tailCoeff,k (i+1)])]

lemma second : Pillar2TatePolynomialInjectivityAndArtinBoundary := by
  refine ⟨?_,?_,?_⟩
  · intro P h
    apply detect
    intro n
    simpa [two,PrimePower.val,polyEval] using h (two n)
  · intro S E f x hx P Q
    have imp : f.toFun (polyEvalRing E P x) = f.toFun (polyEvalRing E Q x) → PolyEq P Q := by
      intro h
      apply detect
      intro n
      have t := congrFun h (two n)
      rw [count E f x hx,count E f x hx] at t
      simpa [two,PrimePower.val] using t
    exact ⟨⟨imp, fun h => congrArg f.toFun (equalRing E x P Q h)⟩,
      ⟨fun h => imp (congrArg f.toFun h), equalRing E x P Q⟩⟩
  · rintro ⟨P,h⟩
    have mod3 : ∀ U : IntPoly, 3 ∣ polyEval U 7 - polyEval U 4 := by
      intro U
      induction U with
      | nil => simp [polyEval]
      | cons c cs ih =>
        obtain ⟨k,hk⟩ := ih
        exact ⟨polyEval cs 7 + 4*k, by simp only [polyEval]; linarith⟩
    have a : polyEval P 4 = 1 := h (two 1)
    have b : polyEval P 7 = 0 := by
      have t := h ⟨7,1,⟨by decide,by
        intro d hd he; interval_cases d <;> decide⟩,le_rfl⟩
      norm_num [gaussPtCount,PrimePower.val] at t
      exact t
    have t := mod3 P
    rw [a,b] at t
    norm_num at t

lemma positive (P : IntPoly) (x : ℤ) (hx : 0 < x)
    (h : ∀ i, 0 ≤ polyCoeff P i) :
    0 ≤ polyEval P x ∧ (∀ i, 0 < polyCoeff P i → 0 < polyEval P x) := by
  induction P with
  | nil => simp [polyEval,polyCoeff]
  | cons c cs ih =>
    have hc : 0 ≤ c := h 0
    obtain ⟨a,b⟩ := ih (fun i => h (i+1))
    rw [polyEval]
    refine ⟨by positivity, ?_⟩
    intro i hi
    cases i with
    | zero => exact add_pos_of_pos_of_nonneg hi (mul_nonneg hx.le a)
    | succ i => exact add_pos_of_nonneg_of_pos hc (mul_pos hx (b i hi))

lemma third : Pillar3KernelNilradicalAndLefschetzTorsion := by
  intro S E f x hx
  have pos (q : PrimePower) : (0:ℤ) < q.val := by
    have hp := q.p_prime.1
    unfold PrimePower.val
    positivity
  have px (q : PrimePower) : 0 < f.toFun x q := by rw [hx]; exact pos q
  have power (a : S) (n : ℕ) (q : PrimePower) :
      f.toFun (ringPow E a n) q = f.toFun a q ^ n := by
    induction n with
    | zero => rw [ringPow,f.map_one,pow_zero]; rfl
    | succ n ih =>
      rw [ringPow,f.map_mul,pow_succ']
      exact congrArg (f.toFun a q * ·) ih
  have kill (a b : S) (h : E.mul b a = E.zero) (p : ∀ q, 0 < f.toFun b q) :
      f.toFun a = pcfRing.zero := by
    funext q
    have t := congrArg f.toFun h
    rw [f.map_mul,f.map_zero] at t
    exact (mul_eq_zero.mp (show f.toFun b q * f.toFun a q = 0 from congrFun t q)).resolve_left
      (p q).ne'
  refine ⟨?_,?_,?_,?_⟩
  · intro a n h
    funext q
    have t := congrArg f.toFun h
    rw [f.map_zero] at t
    exact eq_zero_of_pow_eq_zero ((power a n q).symm.trans (congrFun t q))
  · intro a n h
    apply kill a _ h
    intro q
    rw [power]
    exact pow_pos (px q) _
  · intro a n h
    apply kill a _ h
    intro q
    clear h
    induction n with
    | zero => rw [projClass,f.map_one]; exact one_pos
    | succ n ih =>
      rw [projClass,f.map_add]
      exact add_pos ih (show 0 < f.toFun (ringPow E x (n+1)) q by
        rw [power]; exact pow_pos (px q) _)
  · rintro P a ⟨hn,i,hi⟩ h
    apply kill a _ h
    intro q
    rw [count E f x hx]
    exact (positive P _ (pos q) hn).2 i hi

end
end OMA.Aux_mo_196720

theorem OMA.solution : type_of% @OMA.S_mo_196720.main := by
  exact ⟨OMA.Aux_mo_196720.first, OMA.Aux_mo_196720.second, OMA.Aux_mo_196720.third⟩
