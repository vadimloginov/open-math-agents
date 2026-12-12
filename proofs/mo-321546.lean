import OMAStatements.S_mo_321546
import Mathlib

-- Problem: mo-321546
-- Upstream: https://mathoverflow.net/questions/321546
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_321546
namespace OMA.Aux_mo_321546

variable (D : SeqDirSys) {i j k : ℕ}

lemma addT (d : ℕ) (x : D.obj i) :
    trans D i (i+d) (Nat.le_add_right i d) x = iterStep D i d x := by
  have aux (n : ℕ) (e : i+n = i+d) :
      e ▸ iterStep D i n x = iterStep D i d x := by
    obtain rfl := Nat.add_left_cancel e
    rfl
  exact aux _ (Nat.add_sub_of_le (Nat.le_add_right i d))

lemma reflT (x : D.obj i) : trans D i i le_rfl x = x := addT D 0 x

lemma succT (h : i ≤ j) (x : D.obj i) :
    trans D i (j+1) (by omega) x = D.step j (trans D i j h x) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (addT D (d+1) x).trans (congrArg (D.step (i+d)) (addT D d x).symm)

lemma compT (h : i ≤ j) (l : j ≤ k) (x : D.obj i) :
    trans D j k l (trans D i j h x) = trans D i k (h.trans l) x := by
  induction l with
  | refl => exact reflT D _
  | @step k l ih => rw [succT D l, succT D (h.trans l), ih]

lemma move (h : i ≤ j) (x : D.obj i) :
    colimIn D j (trans D i j h x) = colimIn D i x :=
  Quot.sound ⟨j, le_rfl, h, reflT D _⟩

lemma nextIn (i) (x : D.obj i) :
    colimIn D (i+1) (D.step i x) = colimIn D i x := by
  have e := move D (Nat.le_succ i) x
  rw [succT D le_rfl, reflT] at e
  exact e

def liftC {X : Type} (f : ∀ i, D.obj i → X)
    (hf : ∀ i x, f (i+1) (D.step i x) = f i x) : Colim D → X :=
  Quot.lift (fun a : Sigma D.obj => f a.1 a.2) (by
    have e : ∀ {i j} (h : i ≤ j) (x : D.obj i), f j (trans D i j h x) = f i x := by
      intro i j h x
      induction h with
      | refl => rw [reflT]
      | step h ih => rw [succT D h, hf, ih]
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,h,l,t⟩
    exact (e h x).symm.trans ((congrArg (f k) t).trans (e l y)))

variable (φ : CofinalSeq)
lemma monoF (h : i ≤ j) : φ.fn i ≤ φ.fn j :=
  monotone_nat_of_le_succ φ.mono h

lemma subMove (h : i ≤ j) (x : D.obj (φ.fn i)) :
    colimIn (subDirSys D φ) j (trans D _ _ (monoF φ h) x) =
    colimIn (subDirSys D φ) i x := by
  induction h with
  | refl => rw [reflT]
  | @step j h ih =>
    rw [← compT D (monoF φ h) (φ.mono j)]
    exact (nextIn (subDirSys D φ) j _).trans ih

def back (i) (x : D.obj i) :=
  colimIn (subDirSys D φ) (φ.cofinalIdx i) (trans D _ _ (φ.cofinal_le i) x)

lemma backEq (h : i ≤ φ.fn j) (x : D.obj i) :
    back D φ i x = colimIn (subDirSys D φ) j (trans D _ _ h x) := by
  unfold back
  rw [← subMove D φ (le_max_left (φ.cofinalIdx i) j),
      ← subMove D φ (le_max_right (φ.cofinalIdx i) j), compT, compT]

lemma backStep (i) (x : D.obj i) : back D φ (i+1) (D.step i x) = back D φ i x := by
  have h := φ.cofinal_le (i+1)
  rw [backEq D φ h, backEq D φ ((Nat.le_succ i).trans h),
      ← compT D (Nat.le_succ i) h, succT D le_rfl, reflT]

variable {M : Type} (a : AbGrp M) (p : ℕ)

lemma collapse (h : ∀ x, nsmul a p x = a.zero) :
    ∀ x y : Colim (mulPDirSys a p), x = y := by
  let E := mulPDirSys a p
  have e : ∀ i (x : M), colimIn E i x = colimIn E 0 a.zero := by
    intro i x
    have t : colimIn E (i+1) (nsmul a p x) = colimIn E i x := nextIn E i x
    replace t := (congrArg (colimIn E (i+1)) (h x)).symm.trans t
    rw [← t]
    generalize i+1 = n
    induction n with
    | zero => rfl
    | succ n ih =>
      have u : colimIn E (n+1) (nsmul a p a.zero) = colimIn E n a.zero := nextIn E n _
      replace u := (congrArg (colimIn E (n+1)) (h a.zero)).symm.trans u
      exact u.trans ih
  rintro ⟨⟨i,x⟩⟩ ⟨⟨j,y⟩⟩
  exact (e i x).trans (e j y).symm

lemma injZero (h : Function.Injective (nsmul a p)) :
    ∀ x y : M, colimIn (mulPDirSys a p) 0 x = colimIn (mulPDirSys a p) 0 y → x = y := by
  let : Nonempty M := ⟨a.zero⟩
  let g := Function.invFun (nsmul a p)
  let r := liftC (mulPDirSys a p) (fun i x => g^[i] x) (by
    intro i x
    change g^[i+1] (nsmul a p x) = g^[i] x
    rw [Function.iterate_succ_apply, show g (nsmul a p x) = x from Function.leftInverse_invFun h x])
  intro x y e
  exact congrArg r e

lemma intMul (x : ℤ) : nsmul intAb p x = (p : ℤ) * x := by
  induction p with
  | zero => exact (zero_mul x).symm
  | succ p ih =>
    change nsmul intAb p x + x = _
    rw [ih, Nat.cast_succ, add_mul, one_mul]

lemma finMul (hp : 0 < p) (x : Fin p) : nsmul (finModAb p hp) p x = (finModAb p hp).zero := by
  have e (k : ℕ) : (nsmul (finModAb p hp) k x).val = (k*x.val)%p := by
    induction k with
    | zero => simp [nsmul, finModAb]
    | succ k ih =>
      change ((nsmul (finModAb p hp) k x).val + x.val)%p = _
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  apply Fin.ext
  rw [e, Nat.mul_mod_right]
  rfl

lemma evalOne (f : SubgroupZHom a) : (resZHom a p f).toFun 1 = nsmul a p (f.toFun 1) := by
  change f.toFun ((p : ℤ)*1) = _
  rw [mul_one]
  induction p with
  | zero =>
    have e := f.map_add 0 0
    rw [add_zero] at e
    have t := congrArg (fun z => a.add z (a.neg (f.toFun 0))) e
    rw [a.add_neg, a.add_assoc, a.add_neg, a.add_comm _ a.zero, a.zero_add] at t
    exact t.symm
  | succ p ih => rw [Nat.cast_succ, f.map_add, ih, nsmul]

variable {G N : Type} {g : Grp G} {A : GMod g M} {B : GMod g N} {S : NormalDescSystem g}

lemma mapped (f : GModHom A B) {x} (h : IsSmooth A S x) : IsSmooth B S (f.toFun x) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, fun u hu => (f.map_act u x).symm.trans (congrArg f.toFun (hi u hu))⟩

lemma downward (S : NormalDescSystem g) (h : i ≤ j) {u} (hu : S.mem j u) : S.mem i u := by
  induction h with
  | refl => exact hu
  | step h ih => exact ih (S.desc _ hu)

lemma stable (A : GMod g M) (S : NormalDescSystem g) : IsGSubmod A (IsSmooth A S) := by
  refine ⟨⟨0, fun u _ => A.act_zero u⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨max i j, fun u hu => ?_⟩
    rw [A.act_add, hi u (downward S (le_max_left i j) hu),
      hj u (downward S (le_max_right i j) hu)]
  · rintro x ⟨i,hi⟩
    exact ⟨i, fun u hu => (A.act_neg u x).trans (congrArg A.ab.neg (hi u hu))⟩
  · rintro v x ⟨i,hi⟩
    refine ⟨i, fun u hu => ?_⟩
    have e := S.normal i (g.inv v) hu
    have t : g.inv (g.inv v) = v := by
      calc
        _ = g.mul (g.inv (g.inv v)) (g.mul (g.inv v) v) := by rw [g.inv_mul, g.mul_one]
        _ = v := by rw [← g.mul_assoc, g.inv_mul, g.one_mul]
    rw [t] at e
    have q := congrArg (A.act v) (hi _ e)
    rw [← A.act_mul, ← g.mul_assoc, ← g.mul_assoc, g.mul_inv, g.one_mul, A.act_mul] at q
    exact q

end OMA.Aux_mo_321546

open OMA.Aux_mo_321546

theorem OMA.solution : type_of% @OMA.S_mo_321546.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨fun _ a p => evalOne a p, fun _ a p => collapse a p, ?_⟩, ?_⟩
  · intro G M g A S
    refine ⟨stable A S, fun _ _ f h x => mapped f (h x), ?_⟩
    intro X Y Z U V W f b inj ex
    have e (x) : IsSmooth U S x ↔ IsSmooth V S (f.toFun x) := by
      refine ⟨mapped f, ?_⟩
      rintro ⟨i,hi⟩
      exact ⟨i, fun u hu => inj _ _ ((f.map_act u x).trans (hi u hu))⟩
    refine ⟨e, fun y hy => ?_⟩
    rw [ex]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,(e x).mpr hy,rfl⟩
    · rintro ⟨x,_,hx⟩
      exact ⟨x,hx⟩
  · rintro G M g A S T ⟨s,t⟩ x
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := s i
      exact ⟨j, fun u hu => hi u (hj u hu)⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := t i
      exact ⟨j, fun u hu => hi u (hj u hu)⟩
  · intro D φ
    refine ⟨liftC (subDirSys D φ) (fun i x => colimIn D (φ.fn i) x)
      (fun i x => move D (φ.mono i) x), liftC D (back D φ) (backStep D φ),
      fun _ _ => rfl, ?_, ?_⟩
    · rintro ⟨⟨i,x⟩⟩
      exact move D (φ.cofinal_le i) x
    · rintro ⟨⟨i,x⟩⟩
      exact (backEq D φ (j := i) le_rfl x).trans
        (congrArg (colimIn (subDirSys D φ) i) (reflT D x))
  · intro M a p h
    let E := mulPDirSys a p
    let c : ℕ → M → Colim E := fun i x => colimIn E i x
    let f := nsmul a p
    have e (i) (x : M) : c (i+1) (f x) = c i x := nextIn E i x
    let b := liftC E (fun i x => c i (f x)) (fun i x => e i (f x))
    let s := liftC E (fun i x => c (i+1) x) (fun i x => e (i+1) x)
    have l : Function.LeftInverse s b := by
      rintro ⟨⟨i,x⟩⟩
      exact e i x
    refine ⟨injZero a p (fun {_ _} => h _ _), b, fun _ _ => rfl,
      fun _ _ eq => l.injective eq, ?_, ?_⟩
    · rintro ⟨⟨i,x⟩⟩
      exact ⟨c (i+1) x, e i x⟩
    · rintro ⟨⟨i,x⟩⟩
      refine ⟨i,x,?_⟩
      change iterFn b i (c i x) = c 0 x
      have t (n) (z : Colim E) : iterFn b (n+1) z = iterFn b n (b z) := by
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg b ih
      induction i with
      | zero => rfl
      | succ i ih => rw [t, show b (c (i+1) x) = c i x from e i x, ih x]
  · intro p hp
    have h := injZero intAb p (by
      intro x y he
      rw [intMul, intMul] at he
      exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) he)
    exact ⟨h, fun e => one_ne_zero (h 1 0 e), collapse _ p (finMul p (by omega))⟩
