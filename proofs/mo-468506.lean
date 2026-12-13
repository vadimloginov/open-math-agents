import OMAStatements.S_mo_468506
import Mathlib

-- Problem: mo-468506
-- Upstream: https://mathoverflow.net/questions/468506
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_468506
namespace OMA.Aux_mo_468506
variable {A : Type*} [CommRing A]

lemma plus {n : ℕ} {f g : A → A} (h : IsDiffOp n f) (j : IsDiffOp n g) :
    IsDiffOp n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => intro a b; dsimp; rw [h a b, j a b, mul_add]
  | succ n ih =>
    intro a
    convert ih (h a) (j a) using 1
    ext x
    ring

lemma scale {n : ℕ} {f : A → A} (c : A) (h : IsDiffOp n f) :
    IsDiffOp n (fun x => c * f x) := by
  induction n generalizing f with
  | zero => intro a b; dsimp; rw [h a b]; ring
  | succ n ih =>
    intro a
    convert ih (h a) using 1
    ext x
    ring

lemma dz (n : ℕ) : IsDiffOp n (fun _ : A => (0 : A)) := by
  induction n with
  | zero => intro a b; simp
  | succ n ih => intro a; simpa using ih

lemma ea (k : ℕ) (s : Fin k → Bool) (x y : IterDual A k) :
    evalMask k s (iterAdd k x y) = evalMask k s x + evalMask k s y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,u⟩ := x
    obtain ⟨y,v⟩ := y
    cases e : s 0 <;> simp [iterAdd, evalMask, e, ih]

lemma prodBound (n k : ℕ) (s : Fin k → Bool) (x : IterDual A k)
    (y : A → IterDual A k) (p : Bool)
    (h : ∀ t, maskWeight k t + (if p then 1 else 0) ≤ maskWeight k s →
      IsDiffOp n (fun b => evalMask k t (y b))) :
    IsDiffOp n (fun b => evalMask k s (iterMul k x (y b)) -
      (if p then baseProj k x * evalMask k s (y b) else 0)) := by
  induction k generalizing p with
  | zero =>
    cases p
    · simpa [evalMask, iterMul] using scale (A := A) x (h s (by simp))
    · simpa [evalMask, iterMul, baseProj] using dz (A := A) n
  | succ k ih =>
    obtain ⟨x,u⟩ := x
    let l : A → IterDual A k := fun b => (y b).1
    let r : A → IterDual A k := fun b => (y b).2
    let t := fun i : Fin k => s i.succ
    have yl (q : Fin k → Bool) (hq : maskWeight k q + (if p then 1 else 0) ≤ maskWeight (k+1) s) :
        IsDiffOp n (fun b => evalMask k q (l b)) := by
      simpa [evalMask, l] using h (Fin.cons false q) (by simpa [maskWeight] using hq)
    cases e : s 0
    · have z := ih t x l p (fun q hq => yl q (by simpa [maskWeight,e,t] using hq))
      simpa [evalMask,iterMul,baseProj,e,t,l] using z
    · have z := ih t x r p (by
        intro q hq
        have w := h (Fin.cons true q) (by
          simp [maskWeight,e]
          change maskWeight k q + _ ≤ maskWeight k (fun i => s i.succ) at hq
          rw [show (fun i => q i) = q from rfl]
          omega)
        simpa [evalMask,r] using w)
      have v := ih t u l false (by
        intro q hq
        apply yl
        simp [maskWeight,e]
        simp [t] at hq
        split <;> omega)
      simpa [evalMask,iterMul,baseProj,e,t,l,r,ea,sub_add_eq_add_sub] using plus z v

omit [CommRing A] in
lemma base (k : ℕ) (s : Fin k → Bool) (x : IterDual A k) (h : maskWeight k s = 0) :
    evalMask k s x = baseProj k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,u⟩ := x
    cases e : s 0 <;> simp [maskWeight,e] at h
    simpa [evalMask,baseProj,e] using ih (fun i => s i.succ) x h

lemma bound (k : ℕ) (φ : A → IterDual A k) (h : IsIterTangentSec k φ)
    (n : ℕ) (s : Fin k → Bool) (w : maskWeight k s ≤ n) :
    IsDiffOp n (fun a => evalMask k s (φ a)) := by
  induction n generalizing s with
  | zero =>
    intro a b
    simp [base k s _ (Nat.eq_zero_of_le_zero w), h.2.2.2.2]
  | succ n ih =>
    intro a
    simpa only [h.2.2.2.1, h.2.2.2.2, if_true] using
      prodBound n k s (φ a) φ true (fun t ht => ih t (by simp at ht; omega))

lemma deriv01 {D : A → A} (h : IsDerivation D) : D 0 = 0 ∧ D 1 = 0 := by
  constructor
  · have e := h.1 0 0
    simpa using e
  · have e := h.2 1 1
    simpa using e

lemma liftSec (k : ℕ) (D : Fin k → A → A) (h : ∀ i, IsDerivation (D i)) :
    IsIterTangentSec k (derLift k D) := by
  induction k with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨z,o,a,m,b⟩ := ih (fun i => D i.succ) (fun i => h i.succ)
    obtain ⟨z',o'⟩ := deriv01 (h 0)
    simp only [IsIterTangentSec,derLift,iterZero,iterOne,iterAdd,iterMul,baseProj,
      z',o',z,o,(h 0).1,(h 0).2,a,m,b,and_self,forall_const]

omit [CommRing A] in
lemma comp (k : ℕ) (D : Fin k → A → A) (s : Fin k → Bool) (a : A) :
    evalMask k s (derLift k D a) = compMask k s D a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [evalMask,derLift,compMask,ih]

lemma sn (f : ℕ → A) (n : ℕ) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp_all [sumNat,Finset.sum_range_succ]

def conv (f g : ℕ → A) (m : ℕ) := ∑ i ∈ Finset.range (m+1), f i * g (m-i)
def shift (f : ℕ → A) (m : ℕ) := ((m+1 : ℕ) : A) * f (m+1)

lemma rule (f g : ℕ → A) (m : ℕ) :
    shift (conv f g) m = conv f (shift g) m + conv (shift f) g m := by
  have l : conv f (shift g) m =
      ∑ i ∈ Finset.range (m+2), ((m+1-i : ℕ) : A) * (f i * g (m+1-i)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    unfold shift
    rw [show m+1-i = m-i+1 by omega]
    ring
  have r : conv (shift f) g m =
      ∑ i ∈ Finset.range (m+2), (i : A) * (f i * g (m+1-i)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.add_sub_add_right]
    apply Finset.sum_congr rfl
    intro i _
    unfold shift
    ring
  rw [l,r,← Finset.sum_add_distrib]
  unfold shift conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp hi; omega)]

lemma da (k : ℕ) (f g h : ℕ → A) (e : ∀ i ≤ k, h i = f i + g i) :
    diagWeil k h = iterAdd k (diagWeil k f) (diagWeil k g) := by
  induction k generalizing f g h with
  | zero => exact e 0 le_rfl
  | succ k ih =>
    rw [diagWeil,diagWeil,diagWeil,iterAdd]
    exact congrArg₂ Prod.mk (ih f g h (fun i hi => e i (by omega)))
      (ih (shift f) (shift g) (shift h) (by intro i hi; unfold shift; rw [e _ (by omega),mul_add]))

lemma dm (k : ℕ) (f g h : ℕ → A) (e : ∀ i ≤ k, h i = conv f g i) :
    diagWeil k h = iterMul k (diagWeil k f) (diagWeil k g) := by
  induction k generalizing f g h with
  | zero => simpa [conv,diagWeil,iterMul] using e 0 le_rfl
  | succ k ih =>
    rw [diagWeil,diagWeil,diagWeil,iterMul]
    refine congrArg₂ Prod.mk (ih f g h (fun i hi => e i (by omega))) ?_
    change diagWeil k (shift h) = iterAdd k (iterMul k (diagWeil k f) (diagWeil k (shift g)))
      (iterMul k (diagWeil k (shift f)) (diagWeil k g))
    rw [← ih f (shift g) (conv f (shift g)) (fun _ _ => rfl),
        ← ih (shift f) g (conv (shift f) g) (fun _ _ => rfl)]
    apply da
    intro i hi
    rw [← rule]
    unfold shift
    rw [e _ (by omega)]

lemma dunit (k : ℕ) (f : ℕ → A) (e : ∀ i, 1 ≤ i → i ≤ k → f i = 0) :
    (f 0 = 0 → diagWeil k f = iterZero k) ∧ (f 0 = 1 → diagWeil k f = iterOne k) ∧
    baseProj k (diagWeil k f) = f 0 := by
  induction k generalizing f with
  | zero => exact ⟨id,id,rfl⟩
  | succ k ih =>
    obtain ⟨z,o,b⟩ := ih f (fun i hi hi' => e i hi (by omega))
    have v := (ih (shift f) (by intro i _ hi; simp [shift,e (i+1) (by omega) (by omega)])).1
      (by simp [shift,e 1 le_rfl (by omega)])
    exact ⟨fun h => congrArg₂ Prod.mk (z h) v, fun h => congrArg₂ Prod.mk (o h) v,b⟩

lemma db (k : ℕ) (f : ℕ → A) : baseProj k (diagWeil k f) = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

lemma de (k : ℕ) (f : ℕ → A) (s : Fin k → Bool) :
    evalMask k s (diagWeil k f) = (natFact (maskWeight k s) : A) * f (maskWeight k s) := by
  induction k generalizing f with
  | zero => simp [evalMask,diagWeil,maskWeight,natFact]
  | succ k ih =>
    cases e : s 0
    · simp [evalMask,diagWeil,maskWeight,e,ih]
    · simp only [evalMask,diagWeil,maskWeight,e,if_true,ih, Nat.one_add,natFact,Nat.cast_mul]
      ring

lemma ds (k : ℕ) (H : ℕ → A → A) (h : IsHasseSchmidt k H) :
    IsIterTangentSec k (diagEmbed k H) := by
  obtain ⟨b,z,o,a,m⟩ := h
  exact ⟨(dunit k (fun i => H i 0) (fun i _ hi => z i hi)).1 (b 0),
    (dunit k (fun i => H i 1) o).2.1 (b 1),
    fun x y => da k (fun i => H i x) (fun i => H i y) (fun i => H i (x+y))
      (fun i hi => a i hi x y),
    fun x y => dm k (fun i => H i x) (fun i => H i y) (fun i => H i (x*y))
      (fun i hi => by rw [m i hi x y,sn]; rfl),
    fun x => (db k (fun i => H i x)).trans (b x)⟩

lemma sumBound (n : ℕ) (f : ℕ → A → A) (m : ℕ) (h : ∀ i < m, IsDiffOp n (f i)) :
    IsDiffOp n (fun b => ∑ i ∈ Finset.range m, f i b) := by
  induction m with
  | zero => simpa using dz (A := A) n
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact plus (ih (fun i hi => h i (by omega))) (h m (by omega))

lemma hb (k : ℕ) (H : ℕ → A → A) (h : IsHasseSchmidt k H) (n m : ℕ)
    (hm : m ≤ k) (hn : m ≤ n) : IsDiffOp n (H m) := by
  induction n generalizing m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    intro x y
    simp [h.1]
  | succ n ih =>
    intro x
    simp only [h.2.2.2.2 m hm,sn,Finset.sum_range_succ',h.1,Nat.sub_zero,add_sub_cancel_right]
    exact sumBound n (fun i b => H (i+1) x * H (m-(i+1)) b) m
      (fun i _ => scale _ (ih _ (by omega) (by omega)))

lemma symbol (H : ℕ → A → A) (h : IsHasseSchmidt 2 H) (x y : A) :
    H 2 (x*y) - x * H 2 y - H 2 x * y = H 1 x * H 1 y := by
  rw [h.2.2.2.2 2 le_rfl]
  norm_num [sumNat,h.1]
  ring

lemma witness : ∃ (B : Type) (_ : CommRing B) (X Y : B) (ev0 : B → Int) (dX dY : B → B),
      IsCoordDiffRing B X Y ev0 dX dY := by
  let D := fun i : Bool => MvPolynomial.pderiv (R := ℤ) i
  have hd (i : Bool) : IsDerivation (D i) := by
    refine ⟨map_add _,fun x y => ?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
  refine ⟨MvPolynomial Bool ℤ, inferInstance, MvPolynomial.X false, MvPolynomial.X true,
    MvPolynomial.constantCoeff, D false, D true, map_one _,map_add _,map_mul _,?_,?_,
    hd false,hd true,?_,?_,?_,?_⟩ <;> simp [D,MvPolynomial.pderiv_X]

lemma symIter (φ : A → IterDual A 2) (h : IsIterTangentSec 2 φ) (x y : A) :
    (φ (x*y)).2.2 - x * (φ y).2.2 - (φ x).2.2 * y =
      (φ x).2.1 * (φ y).1.2 + (φ x).1.2 * (φ y).2.1 := by
  have b (a : A) : (φ a).1.1 = a := h.2.2.2.2 a
  rw [h.2.2.2.1]
  change ((φ x).1.1 * (φ y).2.2 + (φ x).1.2 * (φ y).2.1 +
    ((φ x).2.1 * (φ y).1.2 + (φ x).2.2 * (φ y).1.1)) - _ - _ = _
  rw [b,b]
  ring

lemma squareBound (D : A → A) (h : IsDerivation D) :
    IsDiffOp 2 (fun a => D (D a)) :=
  bound 2 _ (liftSec 2 (fun _ => D) (fun _ => h)) 2 (fun _ => true) (by decide)

end OMA.Aux_mo_468506
open OMA.Aux_mo_468506

theorem OMA.solution : type_of% @OMA.S_mo_468506.main := by
  refine ⟨fun k φ h s => bound k φ h _ s le_rfl, ?_, ?_, ?_, ?_, ?_, witness⟩
  · intro A _ k D h
    have l := liftSec k D h
    refine ⟨l,comp k D,fun s => ?_⟩
    simpa only [comp] using bound k _ l _ s le_rfl
  · intro A _ k H h
    exact ⟨ds k H h,fun s a => de k (fun i => H i a) s,fun m hm => hb k H h m m hm le_rfl⟩
  · intro A _ φ h
    exact symIter φ h
  · intro A _ H h
    exact symbol H h
  · intro A _ X Y ev D E h
    obtain ⟨o,add,mul,_,_,d,e,dx,_,ex,_⟩ := h
    refine ⟨plus (squareBound D d) (squareBound E e),fun _ => rfl,?_⟩
    rintro ⟨H,hH,eq⟩
    have z := symbol H hH X X
    simp only [eq,d.2,e.2,dx,ex,mul_one,one_mul,mul_zero,zero_mul,add_zero,d.1,
      (deriv01 d).2,(deriv01 e).1,sub_zero] at z
    have v := congrArg ev z
    simp only [add,mul,o] at v
    generalize ev (H 1 X) = a at v
    rcases le_or_gt a (-2) with ha | ha
    · nlinarith
    rcases le_or_gt 2 a with hb | hb
    · nlinarith
    interval_cases a <;> norm_num at v
