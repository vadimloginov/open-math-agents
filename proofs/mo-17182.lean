import OMAStatements.S_mo_17182
import Mathlib

-- Problem: mo-17182
-- Upstream: https://mathoverflow.net/questions/17182
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_17182
open OMA.S_mo_17182

theorem mz (K : FieldCharNe23) (c : K.carrier) : K.mul c K.zero = K.zero := by
  have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have e := congrArg (K.add (K.neg (K.mul c K.zero))) h
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at e
  exact e

instance fld (K : FieldCharNe23) : Field K.carrier where
  zero := K.zero
  one := K.one
  add := K.add
  mul := K.mul
  neg := K.neg
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_zero a := (K.add_comm _ _).trans (K.zero_add a)
  neg_add_cancel := K.add_left_neg
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  mul_one a := (K.mul_comm _ _).trans (K.one_mul a)
  left_distrib := K.left_distrib
  right_distrib a b c := by
    change K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  mul_zero := mz K
  zero_mul a := (K.mul_comm _ _).trans (mz K a)
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
  exists_pair_ne := ⟨_, _, K.zero_ne_one⟩
  inv := fun a => @ite _ (a = K.zero) (K.decEq _ _) K.zero (K.inv a)
  inv_zero := if_pos rfl
  mul_inv_cancel a h := by
    change K.mul a (@ite _ (a = K.zero) (K.decEq _ _) K.zero (K.inv a)) = K.one
    change a ≠ K.zero at h
    rw [if_neg h, K.mul_inv_cancel a h]
  nnqsmul := _
  qsmul := _

variable {K : FieldCharNe23} {n m : ℕ}
theorem ka : K.add = (· + ·) := rfl
theorem km : K.mul = (· * ·) := rfl
theorem kn : K.neg = (- ·) := rfl
theorem ko : K.one = 1 := rfl
theorem kz : K.zero = 0 := rfl
theorem two (K : FieldCharNe23) : (2 : K.carrier) ≠ 0 := by
  rw [← one_add_one_eq_two]
  exact K.two_ne_zero

theorem bound (s : LinSplitInj K m n) : m ≤ n := by
  let f : Vec K m →ₗ[K.carrier] Vec K n :=
    ⟨⟨s.incl.toFun, s.incl.map_add⟩, s.incl.map_smul⟩
  have h : Function.LeftInverse s.retr.toFun f := s.retr_incl
  simpa [Vec] using LinearMap.finrank_le_finrank_of_injective (f := f) h.injective

theorem revBound (s : LinEquiv K m n) : n ≤ m :=
  bound (K := K) (m := n) (n := m) ⟨s.invMap, s.toMap, s.right_inv⟩

variable (S : SymplecticSpace K n)
theorem skew (u v : Vec K n) : S.form.eval u v = -S.form.eval v u := by
  apply eq_neg_of_add_eq_zero_left
  have h := S.alt (vecAdd K u v)
  simpa only [S.form.add_left, S.form.add_right, S.alt, ka, kz, zero_add, add_zero] using h


def combine (f : LinMap K n n) (d : K.carrier) : BilinForm K n where
  eval u v := (S.form.eval u (f.toFun v) + d * S.form.eval v (f.toFun u)) / 2
  add_left := by
    intros
    simp only [f.map_add, S.form.add_left, S.form.add_right, ka]
    ring
  add_right := by
    intros
    simp only [f.map_add, S.form.add_left, S.form.add_right, ka]
    ring
  smul_left := by
    intros
    simp only [f.map_smul, S.form.smul_left, S.form.smul_right, km]
    ring
  smul_right := by
    intros
    simp only [f.map_smul, S.form.smul_left, S.form.smul_right, km]
    ring

def altPart (f : LinMap K n n) : Alt2Form K n :=
  ⟨combine S f (-1), by intros; simp only [combine, kn]; ring⟩
def symPart (f : LinMap K n n) : Sym2Form K n :=
  ⟨combine S f 1, by intros; simp only [combine]; ring⟩

def raisePair (A : Alt2Form K n) (B : Sym2Form K n) (v : Vec K n) :=
  S.sharp fun u => A.toBilin.eval u v + B.toBilin.eval u v

theorem pairEval (A : Alt2Form K n) (B : Sym2Form K n) (u v : Vec K n) :
    S.form.eval u (raisePair S A B v) = A.toBilin.eval u v + B.toBilin.eval u v := by
  apply S.form_sharp
  · intros
    simp only [BilinForm.add_left, ka]
    ring
  · intros
    simp only [BilinForm.smul_left, km]
    ring

def joinPair (A : Alt2Form K n) (B : Sym2Form K n) : LinMap K n n where
  toFun := raisePair S A B
  map_add := by
    intros
    apply S.sharp_unique
    intro
    simp only [S.form.add_right, pairEval, BilinForm.add_right, ka]
    ring
  map_smul := by
    intros
    apply S.sharp_unique
    intro
    simp only [S.form.smul_right, pairEval, BilinForm.smul_right, km]
    ring

theorem altExt {A B : Alt2Form K n}
    (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) : A = B := by
  obtain ⟨⟨_,_,_,_,_⟩,_⟩ := A
  obtain ⟨⟨_,_,_,_,_⟩,_⟩ := B
  cases funext (fun u => funext (h u))
  rfl

theorem symExt {A B : Sym2Form K n}
    (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) : A = B := by
  obtain ⟨⟨_,_,_,_,_⟩,_⟩ := A
  obtain ⟨⟨_,_,_,_,_⟩,_⟩ := B
  cases funext (fun u => funext (h u))
  rfl

theorem linExt {f g : LinMap K n n} (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

theorem splitting : HasSymplecticEndSplitting K n S := by
  have ht := two K
  refine ⟨altPart S, symPart S, joinPair S, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    apply linExt
    intro v
    apply S.sharp_unique
    intro u
    simp only [joinPair, pairEval, altPart, symPart, combine]
    field_simp
    ring
  · intro A B
    apply altExt
    intro u v
    simp only [altPart, combine, joinPair, pairEval]
    rw [A.isAlt v u, B.isSym v u, kn]
    field_simp
    ring
  · intro A B
    apply symExt
    intro u v
    simp only [symPart, combine, joinPair, pairEval]
    rw [A.isAlt v u, B.isSym v u, kn]
    field_simp
    ring
  · intro u v
    simp only [altPart, combine, linId]
    rw [skew S v u]
    field_simp
    ring
  · apply symExt
    intro u v
    simp only [symPart, combine, linId, zeroSym2Form, kz]
    rw [skew S v u]
    ring

def liftC (C : Sym3Form K n) (u v : Vec K n) :=
  S.sharp fun w => -C.eval w v u

theorem liftEval (C : Sym3Form K n) (u v w : Vec K n) :
    S.form.eval w (liftC S C u v) = -C.eval u v w := by
  unfold liftC
  rw [S.form_sharp]
  · rw [C.sym12 w v u, C.sym23 v w u, C.sym12 v u w]
  · intros
    simp only [C.add_first, ka]
    ring
  · intros
    simp only [C.smul_first, km]
    ring

def includeC (C : Sym3Form K n) : Sym2ToVec K n where
  eval := liftC S C
  add_left := by
    intros
    apply S.sharp_unique
    intro
    simp only [S.form.add_right, liftEval, C.add_first, ka]
    ring
  smul_left := by
    intros
    apply S.sharp_unique
    intro
    simp only [S.form.smul_right, liftEval, C.smul_first, km]
    ring
  sym := by
    intro u v
    apply S.sharp_unique
    intro w
    rw [liftEval, liftEval, C.sym12]

def projectC (a : Sym2ToVec K n) : Sym3Form K n where
  eval u v w := (S.form.eval (a.eval u v) w + S.form.eval (a.eval u w) v +
    S.form.eval (a.eval v w) u) / (1 + 1 + 1)
  add_first := by
    intros
    simp only [a.add_left, S.form.add_left, S.form.add_right, ka]
    ring
  smul_first := by
    intros
    simp only [a.smul_left, S.form.smul_left, S.form.smul_right, km]
    ring
  sym12 := by
    intro u v w
    rw [a.sym v u]
    ring
  sym23 := by
    intro u v w
    rw [a.sym w v]
    ring

theorem cubic : HasCubicSymmetrySplitting K n S := by
  have fixC (a : Sym2ToVec K n)
      (h : ∀ u v w, S.form.eval (a.eval u v) w = S.form.eval (a.eval u w) v)
      (u v w : Vec K n) : (projectC S a).eval u v w = S.form.eval (a.eval u v) w := by
    simp only [projectC]
    rw [h v w u, a.sym v u, h u w v]
    apply (div_eq_iff (show (1 + 1 + 1 : K.carrier) ≠ 0 from K.three_ne_zero)).2
    ring
  refine ⟨includeC S, projectC S, ?_, fun a => ⟨fixC a, ?_⟩⟩
  · intro C
    have e (u v w : Vec K n) : S.form.eval ((includeC S C).eval u v) w = C.eval u v w := by
      rw [skew]
      simp only [includeC, liftEval, neg_neg]
    have he := fixC (includeC S C) (by intros; rw [e, e, C.sym23])
    have heq : (projectC S (includeC S C)).eval = C.eval :=
      funext fun u => funext fun v => funext fun w => (he u v w).trans (e u v w)
    generalize projectC S (includeC S C) = D at heq ⊢
    cases C
    cases D
    cases heq
    rfl
  · intro h u v w
    rw [← h, ← h, Sym3Form.sym23]

def H (K : FieldCharNe23) : Vec K 3 := ![1, 0, 0]
def E (K : FieldCharNe23) : Vec K 3 := ![0, 1, 0]
def F (K : FieldCharNe23) : Vec K 3 := ![0, 0, 1]

theorem br (x y : Vec K 3) : sl2Bracket K x y =
    ![x 1 * y 2 - x 2 * y 1, 2 * (x 0 * y 1 - x 1 * y 0),
      2 * (x 2 * y 0 - x 0 * y 2)] := by
  rw [← (show (1 : K.carrier) + 1 = 2 from one_add_one_eq_two)]
  funext i
  fin_cases i <;> rfl

theorem tr (x y : Vec K 3) : sl2FormEval K x y =
    2 * (x 0 * y 0) + (x 1 * y 2 + x 2 * y 1) := by
  rw [← one_add_one_eq_two]
  rfl

def traceForm (K : FieldCharNe23) : BilinForm K 3 where
  eval := sl2FormEval K
  add_left := by intros; simp only [tr, vecAdd, ka]; ring
  add_right := by intros; simp only [tr, vecAdd, ka]; ring
  smul_left := by intros; simp only [tr, vecSmul, km]; ring
  smul_right := by intros; simp only [tr, vecSmul, km]; ring

theorem nondeg (x : Vec K 3) (h : ∀ y, sl2FormEval K x y = K.zero) :
    x = fun _ => K.zero := by
  have a := h (H K)
  have b := h (E K)
  have c := h (F K)
  simp [tr, H, E, F, kz, two K] at a b c
  funext i
  fin_cases i
  · exact a
  · exact c
  · exact b


def lie (K : FieldCharNe23) : QuadraticLieAlg K 3 where
  br := sl2Bracket K
  br_add_left := by
    intros
    funext i
    fin_cases i <;> simp [br, vecAdd, ka] <;> ring
  br_add_right := by
    intros
    funext i
    fin_cases i <;> simp [br, vecAdd, ka] <;> ring
  br_smul_left := by
    intros
    funext i
    fin_cases i <;> simp [br, vecSmul, km] <;> ring
  br_smul_right := by
    intros
    funext i
    fin_cases i <;> simp [br, vecSmul, km] <;> ring
  br_alt := by
    intros
    funext i
    fin_cases i <;> simp [br, kz, mul_comm]
  jacobi := by
    intros
    funext i
    fin_cases i <;> simp [br, vecAdd, ka, kz] <;> ring
  form := traceForm K
  form_sym := by intros; simp only [traceForm, tr]; ring
  form_nondeg := nondeg
  form_inv := by intros; simp [traceForm, tr, br]; ring

theorem expandVec (x : Vec K 3) :
    x = vecAdd K (vecAdd K (vecSmul K (x 0) (H K)) (vecSmul K (x 1) (E K)))
      (vecSmul K (x 2) (F K)) := by
  funext i
  fin_cases i <;> simp [vecAdd, vecSmul, ka, km, H, E, F]

theorem central (x : Vec K 3) (h : sl2Bracket K (H K) x = 0) :
    x = vecSmul K (x 0) (H K) := by
  have b := congrFun h 1
  have c := congrFun h 2
  simp [br, H, two K] at b c
  funext i
  fin_cases i <;> simp [vecSmul, km, H, b, c]

theorem lieBr : (lie K).br = sl2Bracket K := rfl
theorem ef : (lie K).br (E K) (F K) = H K := by
  simp [lieBr, br, E, F, H]
theorem fe : (lie K).br (F K) (E K) = vecSmul K (-1) (H K) := by
  funext i
  fin_cases i <;> simp [lieBr, br, E, F, H, vecSmul, km]
theorem he : (lie K).br (H K) (E K) = vecSmul K 2 (E K) := by
  funext i
  fin_cases i <;> simp [lieBr, br, E, H, vecSmul, km]
theorem hf : (lie K).br (H K) (F K) = vecSmul K (-2) (F K) := by
  funext i
  fin_cases i <;> simp [lieBr, br, F, H, vecSmul, km]
theorem anti (x y : Vec K 3) : (lie K).br x y = vecSmul K (-1) ((lie K).br y x) := by
  funext i
  fin_cases i <;> simp [lieBr, br, vecSmul, km] <;> ring

theorem simpleOne (K : FieldCharNe23) : VogelSimple1 (lie K) := by
  intro f h
  have hh : sl2Bracket K (H K) (f.toFun (H K)) = 0 := by
    rw [← lieBr, ← h, QuadraticLieAlg.br_alt]
    have z := f.map_smul 0 (H K)
    have zv (x : Vec K 3) : vecSmul K 0 x = 0 := by funext i; simp [vecSmul, km]
    rw [zv, zv] at z
    exact z
  let c := f.toFun (H K) 0
  have a : f.toFun (H K) = vecSmul K c (H K) := central _ hh
  have step (x : Vec K 3) (t : K.carrier) (ht : t ≠ 0)
      (hx : (lie K).br (H K) x = vecSmul K t x) :
      f.toFun x = vecSmul K c x := by
    have e := h x (H K)
    rw [anti x, hx, f.map_smul, f.map_smul, a, QuadraticLieAlg.br_smul_right,
      anti x, hx] at e
    funext i
    have ei := congrFun e i
    simp only [vecSmul, km, neg_one_mul, mul_neg, neg_inj] at ei
    apply mul_left_cancel₀ ht
    exact ei.trans (mul_left_comm _ _ _)
  have b := step (E K) 2 (two K) he
  have d := step (F K) (-2) (neg_ne_zero.mpr (two K)) hf
  refine ⟨c, fun x => ?_⟩
  rw [expandVec x]
  simp only [f.map_add, f.map_smul, a, b, d]
  funext i
  simp only [vecAdd, vecSmul, ka, km]
  ring

theorem va (x y : Vec K 3) : vecAdd K x y = x + y := rfl
theorem vs (c : K.carrier) (x : Vec K 3) : vecSmul K c x = c • x := rfl
theorem vz : (fun _ : Fin 3 => K.zero) = (0 : Vec K 3) := rfl

theorem flipAlt (p : LieAlt2Map (lie K)) (x y : Vec K 3) :
    p.eval x y = -p.eval y x := by
  apply eq_neg_of_add_eq_zero_left
  have t := p.alt (vecAdd K x y)
  rw [p.add_left, p.add_right, p.add_right] at t
  simpa only [p.alt, va, vz, zero_add, add_zero] using t

theorem basisArg (P : Vec K 3 → Prop)
    (a : ∀ x y, P x → P y → P (vecAdd K x y))
    (s : ∀ t x, P x → P (vecSmul K t x))
    (h : P (H K)) (e : P (E K)) (f : P (F K)) (x : Vec K 3) : P x := by
  rw [expandVec x]
  exact a _ _ (a _ _ (s _ _ h) (s _ _ e)) (s _ _ f)

theorem simpleTwo (K : FieldCharNe23) : VogelSimple2 (lie K) := by
  intro p
  have h := p.equivariant (H K) (E K) (F K)
  rw [he, hf, p.smul_left, p.smul_right, va, vs, vs, neg_smul, add_neg_cancel] at h
  let c := p.eval (E K) (F K) 0
  have a : p.eval (E K) (F K) = vecSmul K c (H K) := central _ h
  let P (x y : Vec K 3) := p.eval x y = vecSmul K c ((lie K).br x y)
  have diag (x) : P x x := by
    unfold P
    rw [p.alt, QuadraticLieAlg.br_alt, vz, vs, smul_zero]
  have flip (x y) (t : P x y) : P y x := by
    unfold P at *
    rw [flipAlt p y, t, anti y]
    simp only [vs, neg_smul, one_smul, smul_neg]
  have b : P (E K) (F K) := by unfold P; rw [ef, a]
  have d : P (E K) (H K) := by
    have q := p.equivariant (E K) (E K) (F K)
    have z := p.smul_left 0 (E K) (F K)
    simp only [vs, zero_smul] at z
    rw [a, QuadraticLieAlg.br_smul_right, QuadraticLieAlg.br_alt, ef, vz, z, va, zero_add] at q
    exact q.symm
  have g : P (H K) (F K) := by
    have q := p.equivariant (F K) (E K) (F K)
    have z := p.smul_right 0 (E K) (F K)
    simp only [vs, zero_smul] at z
    rw [a, QuadraticLieAlg.br_smul_right, anti (F K) (H K), fe, p.smul_left,
      QuadraticLieAlg.br_alt, vz, z, va, add_zero] at q
    simp only [vs, neg_smul, one_smul, smul_neg, neg_inj] at q
    exact q.symm
  have extend (x) : P x (H K) → P x (E K) → P x (F K) → ∀ y, P x y := by
    apply basisArg (P x)
    · intro u v hu hv
      unfold P at hu hv ⊢
      rw [p.add_right, QuadraticLieAlg.br_add_right, hu, hv]
      simp only [va, vs, smul_add]
    · intro t u hu
      unfold P at hu ⊢
      rw [p.smul_right, QuadraticLieAlg.br_smul_right, hu]
      simp only [vs, smul_comm t c]
  refine ⟨c, fun x y => extend x ?_ ?_ ?_ y⟩
  · exact flip _ _ (extend _ (diag _) (flip _ _ d) g x)
  · exact flip _ _ (extend _ d (diag _) b x)
  · exact flip _ _ (extend _ (flip _ _ g) (flip _ _ b) (diag _) x)

theorem failOne (D : DerivedSymplecticTangentData K)
    (lt : D.hodge.dim 0 2 < D.hodge.dim 2 2) : ¬ VogelDerivedSimple1 D := by
  intro h
  obtain ⟨s⟩ := h 2
  exact lt.not_ge ((bound (D.omega2Summand 2)).trans (revBound s))

theorem inhabitedField : Nonempty FieldCharNe23 := by
  exact ⟨{
    carrier := ℚ
    zero := 0
    one := 1
    add := (· + ·)
    neg := (- ·)
    mul := (· * ·)
    inv := (·⁻¹)
    decEq := inferInstance
    add_assoc := add_assoc
    zero_add := zero_add
    add_comm := add_comm
    add_left_neg := neg_add_cancel
    mul_assoc := mul_assoc
    one_mul := one_mul
    mul_comm := mul_comm
    left_distrib := mul_add
    zero_ne_one := zero_ne_one
    mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
    two_ne_zero := by norm_num
    three_ne_zero := by norm_num }⟩

end OMA.Aux_mo_17182

open OMA.S_mo_17182 OMA.Aux_mo_17182

theorem OMA.solution : type_of% @OMA.S_mo_17182.main := by
  refine ⟨inhabitedField, fun _ _ S => ⟨splitting S, cubic S⟩,
    fun K => ⟨lie K, rfl, rfl, simpleOne K, simpleTwo K⟩, ?_, fun _ => failOne, ?_, ?_⟩
  · decide
  · intro K D h
    constructor
    · have b := bound (D.omega2Summand 2)
      rw [h] at b
      exact b
    · apply failOne
      rw [h]
      decide
  · intro K D h v
    obtain ⟨s⟩ := v
    have e := h.trans ((bound D.sym3Summand).trans (revBound s))
    exact (by decide : ¬ 2 ≤ 1) e
