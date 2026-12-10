import OMAStatements.S_mo_176907
import Mathlib

-- Problem: mo-176907
-- Upstream: https://mathoverflow.net/questions/176907
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_176907
open OMA.S_mo_176907

instance assocAdd (G : AbGrp) : Std.Associative G.add := ⟨G.add_assoc⟩
instance commAdd (G : AbGrp) : Std.Commutative G.add := ⟨G.add_comm⟩

theorem neg_left (G : AbGrp) (x : G.car) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg_cancel]

theorem cancel_neg (G : AbGrp) {x y : G.car} (h : G.add x y = G.zero) : y = G.neg x := by
  calc
    y = G.add (G.add (G.neg x) x) y := by rw [neg_left, G.zero_add]
    _ = G.add (G.neg x) (G.add x y) := G.add_assoc .. 
    _ = G.neg x := by rw [h, G.add_zero]

theorem negZero (G : AbGrp) : G.neg G.zero = G.zero := by
  exact (cancel_neg G (G.add_zero G.zero)).symm

theorem negNeg (G : AbGrp) (x : G.car) : G.neg (G.neg x) = x :=
  (cancel_neg G (neg_left G x)).symm

theorem negAdd (G : AbGrp) (x y : G.car) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply cancel_neg G
  calc
    G.add (G.add x y) (G.add (G.neg x) (G.neg y)) =
        G.add (G.add x (G.neg x)) (G.add y (G.neg y)) := by ac_rfl
    _ = G.zero := by rw [G.add_neg_cancel, G.add_neg_cancel, G.add_zero]

theorem nsmulAdd (G : AbGrp) (n : Nat) (x y : G.car) :
    G.nsmul n (G.add x y) = G.add (G.nsmul n x) (G.nsmul n y) := by
  induction n with
  | zero => exact (G.add_zero G.zero).symm
  | succ n ih =>
    simp only [AbGrp.nsmul, ih]
    ac_rfl

theorem zsmulAdd (G : AbGrp) (k : Int) (x y : G.car) :
    G.zsmul k (G.add x y) = G.add (G.zsmul k x) (G.zsmul k y) := by
  cases k <;> simp only [AbGrp.zsmul, nsmulAdd, negAdd]

theorem zsmulNeg (G : AbGrp) (k : Int) (x : G.car) :
    G.zsmul (-k) x = G.neg (G.zsmul k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (negZero G).symm
    | succ n => rfl
  | negSucc n => exact (negNeg G _).symm

theorem zsmulZero (G : AbGrp) (k : Int) : G.zsmul k G.zero = G.zero := by
  have hn (n : Nat) : G.nsmul n G.zero = G.zero := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [AbGrp.nsmul, ih, G.add_zero]
  cases k <;> simp only [AbGrp.zsmul, hn, negZero]

theorem smulOne (G : AbGrp) (x : G.car) : G.zsmul 1 x = x := G.zero_add x

theorem smulNegOne (G : AbGrp) (x : G.car) : G.zsmul (-1) x = G.neg x := by
  rw [zsmulNeg, smulOne]

theorem zsmulOfNeg (G : AbGrp) (k : Int) (x : G.car) :
    G.zsmul k (G.neg x) = G.neg (G.zsmul k x) := by
  apply cancel_neg G
  rw [← zsmulAdd, G.add_neg_cancel, zsmulZero]

theorem eq_of_sub_zero (G : AbGrp) {x y : G.car} (h : G.sub x y = G.zero) : x = y := by
  unfold AbGrp.sub at h
  have hh := cancel_neg G h
  rw [← negNeg G x, ← negNeg G y, hh]

theorem add_zero_of_neg (G : AbGrp) {x y : G.car} (h : x = y) :
    G.sub x y = G.zero := by
  rw [h, AbGrp.sub, G.add_neg_cancel]

theorem homZero {G H : AbGrp} {f : G.car → H.car} (hf : IsAddHom G H f) :
    f G.zero = H.zero := by
  have h := hf G.zero G.zero
  rw [G.add_zero] at h
  have hh : H.add (H.neg (f G.zero)) (f G.zero) =
      H.add (H.neg (f G.zero)) (H.add (f G.zero) (f G.zero)) := congrArg _ h
  rw [← H.add_assoc, neg_left, H.zero_add] at hh
  exact hh.symm

theorem homNeg {G H : AbGrp} {f : G.car → H.car} (hf : IsAddHom G H f) (x : G.car) :
    f (G.neg x) = H.neg (f x) := by
  apply cancel_neg H
  rw [← hf, G.add_neg_cancel, homZero hf]

theorem homZsmul {G H : AbGrp} {f : G.car → H.car} (hf : IsAddHom G H f) (k : Int) (x : G.car) :
    f (G.zsmul k x) = H.zsmul k (f x) := by
  have hn (n : Nat) : f (G.nsmul n x) = H.nsmul n (f x) := by
    induction n with
    | zero => exact homZero hf
    | succ n ih => rw [AbGrp.nsmul, AbGrp.nsmul, hf, ih]
  cases k <;> simp only [AbGrp.zsmul, homNeg hf, hn]


theorem complex12 (A : AssocAlg) (M : Bimodule A) (d : C2 A M) : b1 (b2 d) = M.ab.zero := by
  induction d with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨k, m, a, b⟩
    simp only [b2, b1, ih, M.rsmul_mul, M.bimod_assoc, M.lsmul_mul,
      AbGrp.sub, zsmulAdd, zsmulNeg, zsmulOfNeg, negNeg, M.ab.add_zero]
    let G := M.ab
    let x := G.zsmul k (M.rsmul (M.rsmul m a) b)
    let y := G.zsmul k (M.lsmul b (M.rsmul m a))
    let z := G.zsmul k (M.lsmul a (M.lsmul b m))
    change G.add (G.add x (G.neg y)) (G.add (G.add (G.neg x) z) (G.add y (G.neg z))) = G.zero
    calc
      _ = G.add (G.add x (G.neg x)) (G.add (G.add y (G.neg y)) (G.add z (G.neg z))) := by ac_rfl
      _ = _ := by simp only [G.add_neg_cancel, G.add_zero]

theorem complex23 (A : AssocAlg) (M : Bimodule A) (e : C3 A M) (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car) : eval1 N f (b2 (b3 e)) = N.zero := by
  induction e with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨k, m, a, b, c⟩
    simp only [b3, b2, eval1, ih, M.rsmul_mul, M.bimod_assoc, M.lsmul_mul, A.mul_assoc,
      zsmulNeg, negNeg, N.add_zero]
    let u := N.zsmul k (f (M.rsmul (M.rsmul m a) b) c)
    let v := N.zsmul k (f (M.rsmul m a) (A.mul b c))
    let w := N.zsmul k (f (M.lsmul c (M.rsmul m a)) b)
    let x := N.zsmul k (f m (A.mul a (A.mul b c)))
    let y := N.zsmul k (f (M.lsmul c m) (A.mul a b))
    let z := N.zsmul k (f (M.lsmul b (M.lsmul c m)) a)
    change N.add u (N.add (N.neg v) (N.add w (N.add (N.neg u)
      (N.add x (N.add (N.neg y) (N.add v (N.add (N.neg x)
      (N.add z (N.add (N.neg w) (N.add y (N.neg z))))))))))) = N.zero
    calc
      _ = N.add (N.add u (N.neg u)) (N.add (N.add v (N.neg v))
        (N.add (N.add w (N.neg w)) (N.add (N.add x (N.neg x))
        (N.add (N.add y (N.neg y)) (N.add z (N.neg z)))))) := by ac_rfl
      _ = _ := by simp only [N.add_neg_cancel, N.add_zero]

theorem trace_iff (A : AssocAlg) (M : Bimodule A) (N : AbGrp) (phi : M.ab.car → N.car)
    (hf : IsAddHom M.ab N phi) :
    (∀ c : C1 A M, phi (b1 c) = N.zero) ↔ IsTrace N phi := by
  constructor
  · intro h
    refine ⟨hf, ?_⟩
    intro m a
    have hh := h [(1, m, a)]
    simp only [b1, smulOne, M.ab.add_zero, AbGrp.sub] at hh
    change phi (M.ab.add (M.rsmul m a) (M.ab.neg (M.lsmul a m))) = N.zero at hh
    rw [hf, homNeg hf] at hh
    exact eq_of_sub_zero N hh
  · rintro ⟨_, ht⟩ c
    induction c with
    | nil => exact homZero hf
    | cons t ts ih =>
      rcases t with ⟨k, m, a⟩
      rw [b1, hf, homZsmul hf, AbGrp.sub, hf, homNeg hf, ht, N.add_neg_cancel,
        zsmulZero, ih, N.add_zero]

theorem partOne : part1_complex_and_hh0 := ⟨complex12, complex23, trace_iff⟩


theorem sym_b1 (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym) (c : C1 A M) : b1 c = M.ab.zero := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨k, m, a⟩
    rw [b1, hs a m, AbGrp.sub, M.ab.add_neg_cancel, zsmulZero, ih, M.ab.add_zero]

theorem kahler1_iff (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym)
    (N : AbGrp) (f : M.ab.car → A.ab.car → N.car) (hf : IsBiAdd N f) :
    (∀ d : C2 A M, eval1 N f (b2 d) = N.zero) ↔ IsKahler1Form N f := by
  constructor
  · intro h
    refine ⟨hf, ?_⟩
    intro m a b
    have hh := h [(1, m, a, b)]
    simp only [b2, eval1, smulOne, smulNegOne, hs b m, N.add_zero] at hh
    symm
    apply eq_of_sub_zero N
    unfold AbGrp.sub
    calc
      _ = N.add (f (M.rsmul m a) b) (N.add (N.neg (f m (A.mul a b))) (f (M.rsmul m b) a)) := by ac_rfl
      _ = _ := hh
  · rintro ⟨_, hl⟩ d
    induction d with
    | nil => rfl
    | cons t ts ih =>
      rcases t with ⟨k,m,a,b⟩
      simp only [b2, eval1, ih, hs b m, hl m a b, zsmulNeg, zsmulAdd, N.add_zero]
      let x := N.zsmul k (f (M.rsmul m a) b)
      let y := N.zsmul k (f (M.rsmul m b) a)
      change N.add x (N.add (N.add (N.neg x) (N.neg y)) y) = N.zero
      calc
        _ = N.add (N.add x (N.neg x)) (N.add y (N.neg y)) := by ac_rfl
        _ = _ := by simp only [N.add_neg_cancel, N.add_zero]

theorem kahler2_boundary (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym)
    (N : AbGrp) (f : M.ab.car → A.ab.car → A.ab.car → N.car) (hf : IsKahler2Form N f)
    (e : C3 A M) : eval2 N f (b3 e) = N.zero := by
  rcases hf with ⟨_, _, hl, hr⟩
  induction e with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨k,m,a,b,c⟩
    simp only [b3, eval2, ih, hs c m, hl m a b c, hr m a b c, zsmulNeg, zsmulAdd, N.add_zero]
    let x := N.zsmul k (f (M.rsmul m a) b c)
    let y := N.zsmul k (f (M.rsmul m b) a c)
    let z := N.zsmul k (f (M.rsmul m c) a b)
    change N.add x (N.add (N.add (N.neg x) (N.neg y)) (N.add (N.add y z) (N.neg z))) = N.zero
    calc
      _ = N.add (N.add x (N.neg x)) (N.add (N.add y (N.neg y)) (N.add z (N.neg z))) := by ac_rfl
      _ = _ := by simp only [N.add_neg_cancel, N.add_zero]

theorem shuffle_cycle (A : AssocAlg) (M : Bimodule A) (hc : A.IsComm) (hs : M.IsSym)
    (m : M.ab.car) (a b : A.ab.car) : InZ2 (sh2 (M := M) m a b) := by
  intro N f _
  simp only [sh2, b2, eval1, smulOne, smulNegOne, Int.neg_neg, hs a m, hs b m, hc b a, N.add_zero]
  let x := f (M.rsmul m a) b
  let y := f (M.rsmul m b) a
  let z := f m (A.mul a b)
  change N.add x (N.add (N.neg z) (N.add y (N.add (N.neg y) (N.add z (N.neg x))))) = N.zero
  calc
    _ = N.add (N.add x (N.neg x)) (N.add (N.add y (N.neg y)) (N.add z (N.neg z))) := by ac_rfl
    _ = _ := by simp only [N.add_neg_cancel, N.add_zero]

theorem shuffle_eval (A : AssocAlg) (M : Bimodule A)
    (m : M.ab.car) (a b : A.ab.car) (N : AbGrp)
    (f : M.ab.car → A.ab.car → A.ab.car → N.car) (hf : IsKahler2Form N f) :
    eval2 N f (sh2 (M := M) m a b) = N.add (f m a b) (f m a b) := by
  rcases hf with ⟨⟨_, ha, hb⟩, halt, _, _⟩
  have h := halt m (A.ab.add a b)
  rw [ha, hb, hb, halt, halt, N.zero_add, N.add_zero] at h
  have hh := cancel_neg N h
  simp only [sh2, eval2, smulOne, smulNegOne, N.add_zero, hh, negNeg]

theorem partTwo : part2_hh1_hh2_hkr := by
  intro A M hc hs
  exact ⟨sym_b1 A M hs, kahler1_iff A M hs, kahler2_boundary A M hs,
    fun m a b => ⟨shuffle_cycle A M hc hs m a b, shuffle_eval A M m a b⟩⟩


theorem polyComm : poly2Alg.IsComm := by
  intro a b
  cases a; cases b
  simp only [poly2Alg, Poly2.mk.injEq]
  grind

theorem polySym : (regularBimod poly2Alg).IsSym := by
  intro a m
  exact polyComm a m

theorem omegaK : IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals
    intros
    simp only [regularBimod, poly2Alg, intAbGrp, omegaX]
    grind

theorem etaK : IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    intros
    simp only [regularBimod, poly2Alg, intAbGrp, etaXY]
    grind

theorem omegaNotB : ¬ InB1 (A := poly2Alg) (M := regularBimod poly2Alg) [(1, poly2Alg.one, polyX)] := by
  rintro ⟨d, hd⟩
  have h := hd intAbGrp omegaX omegaK.1
  rw [(kahler1_iff poly2Alg (regularBimod poly2Alg) polySym intAbGrp omegaX omegaK.1).2 omegaK d] at h
  change (1 : Int) = 0 at h
  contradiction

theorem etaNotB : ¬ InB2 (A := poly2Alg) (M := regularBimod poly2Alg)
    (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) := by
  rintro ⟨e, he⟩
  have h := he intAbGrp etaXY etaK.1
  rw [kahler2_boundary poly2Alg (regularBimod poly2Alg) polySym intAbGrp etaXY etaK e] at h
  change (2 : Int) = 0 at h
  contradiction

theorem matNotComm : ¬ mat2Alg.IsComm := by
  intro h
  have hh : mat2Alg.mul matE12 matE21 = mat2Alg.mul matE21 matE12 := h matE12 matE21
  have hh' := congrArg Mat2.m11 hh
  change (1 : Int) = 0 at hh'
  contradiction

theorem matTraceK : IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace := by
  constructor
  · intro x y
    simp only [regularBimod, mat2Alg, intAbGrp, matTrace]
    grind
  · intro m a
    simp only [regularBimod, mat2Alg, matTrace]
    grind

theorem matOneNotB (c : C1 mat2Alg (regularBimod mat2Alg)) : b1 c ≠ mat2Alg.one := by
  intro h
  have hh := (trace_iff mat2Alg (regularBimod mat2Alg) intAbGrp matTrace matTraceK.1).2 matTraceK c
  rw [h] at hh
  change (2 : Int) = 0 at hh
  contradiction

theorem partThree : part3_witnesses := by
  refine ⟨polyComm, polySym, omegaK, rfl, omegaNotB, etaK,
    shuffle_cycle poly2Alg (regularBimod poly2Alg) polyComm polySym poly2Alg.one polyX polyY,
    rfl, etaNotB, matNotComm, ?_, matTraceK, matOneNotB⟩
  intro h
  have hh := congrArg Mat2.m11 h
  change (1 : Int) = 0 at hh
  contradiction

end OMA.Aux_mo_176907

theorem OMA.solution : type_of% @OMA.S_mo_176907.main := by
  exact ⟨OMA.Aux_mo_176907.partOne, OMA.Aux_mo_176907.partTwo, OMA.Aux_mo_176907.partThree⟩
