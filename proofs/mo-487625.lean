import OMAStatements.S_mo_487625
import Mathlib

-- Problem: mo-487625
-- Upstream: https://mathoverflow.net/questions/487625
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_487625
open OMA.S_mo_487625
variable (R : CommRing0)
section
local instance cr : CommRing R.Carrier :=
  @CommRing.ofMinimalAxioms _ ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
    R.add_assoc R.zero_add R.neg_add R.mul_assoc R.mul_comm R.one_mul R.left_distrib

def D (x : R.Carrier) : List (FPS R) → R.Carrier
  | [] => 0
  | _ :: p => polyEval0 R p x + x * D x p

lemma deriv (x : R.Carrier) (p : List (FPS R)) (k : ℕ) :
    polyDeriv0Aux R (k+1) p x =
      x^k * (((k : R.Carrier)+1) * polyEval0 R p x + x * D R x p) := by
  have hp (i : ℕ) : ringPow R x i = x^i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [ringPow, ih, pow_succ]; rfl
  have hs (a : R.Carrier) (i : ℕ) : ringNsmul R i a = (i : R.Carrier)*a := by
    induction i with
    | zero => rw [Nat.cast_zero, zero_mul]; rfl
    | succ i ih =>
      rw [ringNsmul, ih, Nat.cast_succ, add_mul, one_mul]
      rfl
  induction p generalizing k with
  | nil =>
    change (0 : R.Carrier) = x^k * ((↑k+1)*0 + x*0)
    ring
  | cons c p ih =>
    rw [polyDeriv0Aux, ih, hs, hp, D]
    change _ * x^k + _ = x^k * ((↑k+1)*(c 0 + x * polyEval0 R p x) + _)
    push_cast
    ring

lemma derivEq (x : R.Carrier) (p : List (FPS R)) : polyDeriv0 R p x = D R x p := by
  cases p with
  | nil => rfl
  | cons c p =>
    change polyDeriv0Aux R (0+1) p x = _
    rw [deriv, D]
    simp

lemma central (p : List (FPS R)) (y : FPS R) :
    polyEvalFPS R p y 0 = polyEval0 R p (y 0) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [polyEvalFPS, fpsAdd, fpsMul, ringSum, R.zero_add, Nat.sub_zero, ih, polyEval0]

lemma sums (f g : FPS R) (n : ℕ) (h : ∀ i, 0 < i → i < n+1 → f i = g i) :
    ringSum R (n+1) f - ringSum R (n+1) g = f 0 - g 0 := by
  induction n with
  | zero => simp only [ringSum, R.zero_add]
  | succ n ih =>
    change ringSum R (n+1) f + f (n+1) - (ringSum R (n+1) g + g (n+1)) = _
    rw [h _ (by omega) (by omega), add_sub_add_right_eq_sub]
    exact ih fun i a b => h i a (by omega)

lemma diff (p : List (FPS R)) (y z : FPS R) (n : ℕ)
    (h : ∀ i, i < n+1 → y i = z i) :
    polyEvalFPS R p y (n+1) - polyEvalFPS R p z (n+1) =
      (y (n+1) - z (n+1)) * D R (y 0) p := by
  induction p generalizing n with
  | nil => rw [D, mul_zero]; exact sub_self _
  | cons c p ih =>
    let f := fun (a : FPS R) (i : ℕ) => a i * polyEvalFPS R p a (n+1-i)
    have mid : ∀ i, 0 < i → i < n+1 → f y i = f z i := by
      intro i hi hin
      obtain ⟨k, hk⟩ : ∃ k, n+1-i = k+1 := ⟨n-i, by omega⟩
      have e := ih k (fun j hj => h j (by omega))
      rw [h (k+1) (by omega), sub_self, zero_mul] at e
      unfold f
      rw [hk, sub_eq_zero.mp e, h i hin]
    change c (n+1) + (ringSum R (n+1) (f y) + f y (n+1)) -
      (c (n+1) + (ringSum R (n+1) (f z) + f z (n+1))) = _
    rw [add_sub_add_left_eq_sub, add_sub_add_comm, sums R _ _ n mid, D]
    unfold f
    rw [Nat.sub_zero, Nat.sub_self, central, central, ← h 0 (by omega), ← mul_sub, ih n h]
    ring

def liftSeries (p : PolyFPS R) (x v : R.Carrier) : ℕ → R.Carrier
  | 0 => x
  | n+1 => -polyEvalFPS R p (fun i => if _h : i < n+1 then liftSeries p x v i else 0) (n+1) * v
termination_by n => n

lemma lifting (p : PolyFPS R) (x : R.Carrier)
    (hx : polyEval0 R p x = R.zero) (hu : R.IsUnit (polyDeriv0 R p x)) :
    ∃ y : FPS R, y 0 = x ∧ polyEvalFPS R p y = fpsZero R ∧
      ∀ z : FPS R, z 0 = x → polyEvalFPS R p z = fpsZero R → z = y := by
  rw [derivEq R x p] at hu
  obtain ⟨v,hv⟩ := hu
  change D R x p * v = 1 at hv
  let y := liftSeries R p x v
  have hy : y 0 = x := by unfold y; rw [liftSeries]
  have root : polyEvalFPS R p y = fpsZero R := by
    funext j
    cases j with
    | zero => rw [central R p y, hy, hx]; rfl
    | succ n =>
      let z : FPS R := fun i => if i < n+1 then y i else 0
      have e := diff R p y z n (fun i hi => (if_pos hi).symm)
      have yn : y (n+1) = -polyEvalFPS R p z (n+1) * v := by
        unfold y
        rw [liftSeries]
        simp [z, y]
      have zn : z (n+1) = 0 := if_neg (by omega)
      rw [hy, yn, zn, sub_zero, mul_assoc, mul_comm v, hv, mul_one] at e
      exact (sub_eq_iff_eq_add.mp e).trans (neg_add_cancel _)
  refine ⟨y, hy, root, ?_⟩
  intro z hz hroot
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact hz.trans hy.symm
    | succ n =>
      have e := diff R p z y n ih
      rw [hz, hroot, root, sub_self] at e
      apply sub_eq_zero.mp
      rw [← mul_one (z _ - y _), ← hv, ← mul_assoc, ← e, zero_mul]

lemma homZero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  let a := f.toFun A.zero
  have e : B.add a a = a := (f.map_add _ _).symm.trans (congrArg f.toFun (A.zero_add _))
  calc
    _ = B.add (B.add (B.neg a) a) a := by rw [B.neg_add, B.zero_add]
    _ = _ := by rw [B.add_assoc, e, B.neg_add]

def trivialGroup : AbGrp :=
  ⟨Unit, (), fun _ _ => (), fun _ => (), by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl⟩

def toUnit (A : AbGrp) : AbHom A trivialGroup := ⟨fun _ => (), by intros; rfl⟩

def candidate : FPS intRing
  | 1 => (-1 : Int)
  | 2 => (1 : Int)
  | 3 => (-2 : Int)
  | _ => (0 : Int)

lemma initial (y : FPS intRing) (hy : y 0 = (0 : Int))
    (hr : polyEvalFPS intRing nodalSlicePoly y = fpsZero intRing) :
    ∀ j : ℕ, j ≤ 3 → y j = candidate j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact hy
    | succ n =>
      have e := diff intRing nodalSlicePoly y candidate n (fun i hi => ih i hi (by omega))
      have hc : polyEvalFPS intRing nodalSlicePoly candidate (n+1) = 0 := by
        have hn : n ≤ 2 := by omega
        interval_cases n <;> rfl
      rw [hr, hc, hy] at e
      have hd : D intRing (0 : Int) nodalSlicePoly = -(1 : intRing.Carrier) := rfl
      rw [hd, mul_neg_one] at e
      exact sub_eq_zero.mp (neg_eq_zero.mp e.symm)

end

lemma obstruction (a : FPS intRing) (n : ℕ)
    (h : fpsPow intRing a (n+2) = fpsT intRing) : False := by
  let b : ℕ → Int := a
  let f : ℕ → ℕ → Int := fpsPow intRing a
  have step (k : ℕ) : f (k+1) 0 = f k 0 * b 0 := by
    change 0 + f k 0 * b 0 = _
    rw [zero_add]
  have z : f (n+2) 0 = 0 := congrFun h 0
  have ha : b 0 = 0 := by
    by_contra hn
    have nz (k : ℕ) : f k 0 ≠ 0 := by
      induction k with
      | zero => exact one_ne_zero
      | succ k ih => rw [step]; exact mul_ne_zero ih hn
    exact nz _ z
  have e : 0 + f (n+1) 0 * b 1 + f (n+1) 1 * b 0 = 1 := congrFun h 1
  rw [step, ha, mul_zero, zero_mul, mul_zero, zero_add, zero_add] at e
  exact Int.zero_ne_one e

end OMA.Aux_mo_487625

open OMA.S_mo_487625 OMA.Aux_mo_487625

theorem OMA.solution : type_of% @OMA.S_mo_487625.main := by
  refine ⟨?_, ?_, ?_, ?_, lifting, ⟨⟨rfl,rfl,rfl,rfl⟩, ⟨rfl, ⟨(-1 : Int), rfl⟩⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, fun b => ⟨((0,b) : Int × Int), rfl⟩⟩
    · intro p
      simp [i1Monodromy, i1MonodromyInv, int2AbGrp]
      rfl
    · intro a b h
      exact congrArg Prod.fst h
    · rintro ⟨a,b⟩
      simp [i1Delta, i1Incl, int2AbGrp, intAbGrp, eq_comm]
    · rintro ⟨a,b⟩
      constructor
      · intro h
        exact ⟨((0,a) : Int × Int), Prod.ext rfl h.symm⟩
      · rintro ⟨q,h⟩
        exact (congrArg Prod.snd h).symm
  · intro A B C U V M sur u v x
    obtain ⟨y,rfl⟩ := (M.exact_at_H2B x).mp ⟨u _,v _⟩
    obtain ⟨z,rfl⟩ := sur y
    exact M.delta_comp_res z
  · intro A B C F E a f
    have ker (x : B.Carrier) (h : E.conn.toFun x = C.zero) : x = B.zero := by
      obtain ⟨w,rfl⟩ := (E.exact_at_H1J x).mp h
      rw [a w, homZero]
    refine ⟨⟨?_, fun y => (E.exact_at_H2Lam y).mp (f _)⟩, fun t x => ker x (t _)⟩
    intro x y h
    have e : B.add (B.neg y) x = B.zero := by
      apply ker
      rw [E.conn.map_add, h, ← E.conn.map_add, B.neg_add, homZero]
    calc
      x = B.add (B.add y (B.neg y)) x := by rw [B.add_comm y, B.neg_add, B.zero_add]
      _ = y := by rw [B.add_assoc, e, B.add_comm, B.zero_add]
  · let T := trivialGroup
    have t : T.IsTrivial := fun _ => rfl
    refine ⟨T,T,T,T,T,T,⟨⟨⟨id, fun _ _ => rfl⟩, toUnit _, toUnit _, toUnit _, ?_, fun _ => rfl⟩⟩,
      ⟨⟨toUnit _, toUnit _, toUnit _, ?_, ?_⟩⟩, t,t,t,t⟩
    · exact fun _ => ⟨fun _ => ⟨(0 : Int),rfl⟩, fun _ => ⟨rfl,rfl⟩⟩
    all_goals exact fun _ => ⟨fun _ => ⟨(),rfl⟩, fun _ => rfl⟩
  · obtain ⟨y,hy,hr,hu⟩ := lifting intRing nodalSlicePoly (0 : Int) rfl ⟨(-1 : Int),rfl⟩
    have h := initial y hy hr
    exact ⟨y,hy,hr,h 1 (by decide),h 2 (by decide),h 3 (by decide),hu⟩
  · intro m hm
    obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
    constructor
    · rintro ⟨a,h⟩
      exact obstruction a n h
    · rintro ⟨k,h⟩
      cases k <;> simp [Nat.mul_succ] at h
      omega
