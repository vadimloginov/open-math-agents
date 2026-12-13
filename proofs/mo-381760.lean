import OMAStatements.S_mo_381760
import Mathlib

-- Problem: mo-381760
-- Upstream: https://mathoverflow.net/questions/381760
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_381760
open OMA.S_mo_381760
variable {K : Type} [CommRing K] {m : ℕ}
abbrev V (K : Type) (m : ℕ) := Fin m → K
variable {b p : V K m → V K m → V K m}

lemma linSub {f : V K m → V K m} (h : isLinearMap f) (x y : V K m) :
    f (x-y) = f x - f y := by
  rw [sub_eq_add_neg, h.1, ← neg_one_smul K y, h.2, neg_one_smul, sub_eq_add_neg]

lemma anti (h : isLieAlgebra b) (x y : V K m) : b x y = -b y x := by
  have e := h.2.1 (x+y)
  simp only [(h.1.2 _).1, (h.1.1 _).1, h.2.1, zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

lemma modify (h : isLieAlgebra b) (g : isNormalMod b p) :
    isLieAlgebra (modBracket b p) ∧ ∀ x y z, p (modBracket b p x y) z = 0 := by
  have van : ∀ x y z, p (modBracket b p x y) z = 0 := by
    intro x y z
    unfold modBracket
    simp only [linSub (g.1.2 z), (g.1.2 z).1, g.2.2.1, g.2.2.2.1, zero_add, sub_zero]
  have ba := fun x => (h.1.1 x).1
  have bb := fun x => (h.1.2 x).1
  have pa := fun x => (g.1.1 x).1
  have pb := fun x => (g.1.2 x).1
  refine ⟨⟨?_, ?_, ?_⟩, van⟩
  · constructor <;> intro x <;> constructor
    all_goals
      intros
      simp only [modBracket, ba, bb, pa, pb, (h.1.1 _).2, (h.1.2 _).2,
        (g.1.1 _).2, (g.1.2 _).2, smul_add, smul_sub]
      try abel
  · intro x
    simp [modBracket, h.2.1]
  · intro x y z
    have step (u v w : V K m) :
        modBracket b p (modBracket b p u v) w =
        b (b u v) w + b (p u v) w - b (p v u) w -
        (b (p w u) v - b (p w v) u + p w (p u v) - p w (p v u)) := by
      rw [modBracket, van, add_zero, modBracket]
      simp only [linSub (h.1.2 w), bb, linSub (g.1.1 w), pa, (g.2.1 w).2]
      rw [anti h u (p w v), sub_eq_add_neg (b (p w u) v)]
    have c := g.2.2.2.2
    rw [step, step, step, c z x y, c z y x, c x y z]
    exact (by abel : _ = b (b x y) z + b (b y z) x + b (b z x) y).trans (h.2.2 x y z)

lemma da (x y z : V K m) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma ds (x y z : V K m) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
lemma dc (x y : V K m) : dot x y = dot y x := by simp [dot, mul_comm]
lemma de (x : V K m) (i : Fin m) : dot x (stdBasis i) = x i := by
  simp [dot, stdBasis]
lemma dr (x y z : V K m) : dot x (y+z) = dot x y + dot x z := by
  rw [dc, da, dc y, dc z]
lemma dm (x y : V K m) (c : K) : dot (c • x) y = c * dot x y := by
  simp [dot, mul_assoc, Finset.mul_sum]

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {B P : V F m → V F m → V F m}

lemma kos (h : isLieAlgebra B) (x y z : V F m) :
    dot (leviCivita B x y) z =
    1/2 * (dot (B x y) z - dot (B y z) x + dot (B z x) y) := by
  have rep : z = ∑ i, z i • (stdBasis i : V F m) := by
    funext j
    simp [Finset.sum_apply, stdBasis]
  rw [rep]
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty =>
    have u := (h.1.1 y).2 0 x
    have v := (h.1.2 x).2 0 y
    simp only [zero_smul] at u v
    simp [u,v,dot]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, dr, ih]
    simp only [(h.1.1 _).1, (h.1.2 _).1, (h.1.1 _).2, (h.1.2 _).2, da, dr, dm]
    rw [dc _ (z i • _), dm, dc (stdBasis i), de, dc _ (z i • _), dm, dc (stdBasis i)]
    unfold leviCivita
    ring

lemma shift (sk : ∀ x, isSkewSymm (P x)) (x y : V F m) :
    leviCivita (modBracket B P) x y = leviCivita B x y + P x y := by
  funext i
  let e : V F m := stdBasis i
  have t (u v w : V F m) : dot (P u v) w + dot (P u w) v = 0 := by
    rw [dc (P u w)]
    exact sk u v w
  simp only [leviCivita, modBracket, ds, da, Pi.add_apply]
  rw [← de (P x y) i]
  linear_combination -(t x y e)/2 - (t y x e)/2 + (t e x y)/2

lemma equivD (h : isLieAlgebra B) {D : V F m → V F m}
    (d : isDerivation B D) (s : isSkewSymm D) (x y : V F m) :
    D (leviCivita B x y) = leviCivita B (D x) y + leviCivita B x (D y) := by
  funext i
  rw [← de (D (leviCivita B x y)) i, ← de (leviCivita B (D x) y + _) i, da,
    eq_neg_of_add_eq_zero_left (s _ _), kos h, kos h, kos h]
  have t (u v w : V F m) := s (B u v) w
  simp only [d.2, da] at t
  linear_combination -(t x y (stdBasis i))/2 + (t y (stdBasis i) x)/2 - (t (stdBasis i) x y)/2

lemma curv (h : isLieAlgebra B) (g : isNormalMod B P) (s : ∀ x, isSkewSymm (P x))
    (x y z : V F m) :
    riemannCurv (modBracket B P) x y z = riemannCurv B x y z := by
  have l (u v w : V F m) : leviCivita B (u+v) w =
      leviCivita B u w + leviCivita B v w := by
    funext i
    simp only [leviCivita, Pi.add_apply, (h.1.1 _).1, (h.1.2 _).1, da, dr]
    ring
  have r (u v w : V F m) : leviCivita B u (v+w) =
      leviCivita B u v + leviCivita B u w := by
    funext i
    simp only [leviCivita, Pi.add_apply, (h.1.1 _).1, (h.1.2 _).1, da, dr]
    ring
  have sub (u v w : V F m) : leviCivita B (u-v) w =
      leviCivita B u w - leviCivita B v w := by
    rw [eq_sub_iff_add_eq, ← l, sub_add_cancel]
  simp only [riemannCurv, shift s, (modify h g).2, add_zero, r, (g.1.1 _).1]
  rw [equivD h (g.2.1 x) (s x), equivD h (g.2.1 y) (s y), g.2.2.2.2 x y z,
    modBracket, sub, l]
  abel
end

variable {k n : ℕ}
def fstV (x : V K (k+n)) : V K k := fun i => x (Fin.castAdd n i)
def sndV (x : V K (k+n)) : V K n := fun i => x (Fin.natAdd k i)
def liftV (k : ℕ) (u : V K n) : V K (k+n) :=
  fun i => if h : i.val < k then 0 else u ⟨i.val-k, by omega⟩
lemma lf (u : V K n) : fstV (liftV k u) = (0 : V K k) := by
  funext i
  simp [fstV,liftV]
lemma ls (u : V K n) : sndV (liftV k u) = u := by
  funext i
  simp [sndV,liftV]
lemma la (u v : V K n) : liftV k (u+v) = liftV k u + liftV k v := by
  funext i
  simp [liftV]
  split <;> simp
lemma lm (u : V K n) (c : K) : liftV k (c • u) = c • liftV k u := by
  funext i
  simp [liftV]
lemma lz : liftV k (0 : V K n) = 0 := by funext i; simp [liftV]
lemma ld (u : V K n) (x : V K (k+n)) : dot (liftV k u) x = dot u (sndV x) := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp [liftV,sndV]
lemma fa (x y : V K (k+n)) : fstV (x+y) = fstV x + fstV y := rfl
lemma sa (x y : V K (k+n)) : sndV (x+y) = sndV x + sndV y := rfl
lemma fm (x : V K (k+n)) (c : K) : fstV (c • x) = c • fstV x := rfl
lemma sm (x : V K (k+n)) (c : K) : sndV (c • x) = c • sndV x := rfl

variable {N : V K n → V K n → V K n} {D T : V K k → V K n → V K n}
lemma sb (x y : V K (k+n)) : sdpBracket N D x y =
    liftV k (N (sndV x) (sndV y) + D (fstV x) (sndV y) - D (fstV y) (sndV x)) := by
  funext i
  unfold sdpBracket liftV
  split <;> rfl
lemma sp (x y : V K (k+n)) : sdpModMap T x y =
    liftV k (0 - T (fstV x) (sndV y)) := by
  funext i
  unfold sdpModMap liftV
  split <;> rfl

structure Act (N : V K n → V K n → V K n) (D : V K k → V K n → V K n) : Prop where
  add : ∀ a b u, D (a+b) u = D a u + D b u
  mul : ∀ (c : K) a u, D (c • a) u = c • D a u
  der : ∀ a, isDerivation N (D a)
  comm : ∀ a b u, D a (D b u) = D b (D a u)

lemma az (d : Act N D) (u : V K n) : D 0 u = 0 := by
  simpa using d.mul 0 0 u

lemma sLie (h : isLieAlgebra N) (d : Act N D) : isLieAlgebra (sdpBracket N D) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro x <;> constructor <;> intros
    all_goals
      simp only [sb, fa, sa, fm, sm, (h.1.1 _).1, (h.1.2 _).1, (h.1.1 _).2, (h.1.2 _).2,
        d.add, d.mul, (d.der _).1.1, (d.der _).1.2, ← la, ← lm, smul_sub, smul_add]
      try congr 1 <;> abel
  · intro x
    simp [sb,h.2.1,lz]
  · intro x y z
    simp only [sb, ls, lf, az d, add_zero, ← la]
    rw [← lz (k := k) (n := n) (K := K)]
    congr 1
    simp only [linSub (h.1.2 _), (h.1.2 _).1, linSub (d.der _).1, (d.der _).1.1, (d.der _).2]
    rw [anti h (sndV x) (D (fstV z) (sndV y)), anti h (sndV y) (D (fstV x) (sndV z)),
      anti h (sndV z) (D (fstV y) (sndV x)), d.comm (fstV z) (fstV x),
      d.comm (fstV z) (fstV y), d.comm (fstV x) (fstV y)]
    apply Eq.trans _ (h.2.2 (sndV x) (sndV y) (sndV z))
    abel

lemma sNorm (h : isLieAlgebra N) (d : Act N D) (t : Act N T)
    (c : ∀ a b u, D a (T b u) = T b (D a u)) :
    isNormalMod (sdpBracket N D) (sdpModMap T) := by
  have bil : isBilinearOp (sdpModMap T) := by
    constructor <;> intro x <;> constructor <;> intros
    all_goals
      simp only [sp, fa, sa, fm, sm, t.add, t.mul, (t.der _).1.1, (t.der _).1.2,
        ← la, ← lm, smul_sub, smul_zero]
      try congr 1 <;> abel
  refine ⟨bil, fun x => ⟨bil.1 x, ?_⟩, ?_, ?_, ?_⟩
  · intro y z
    simp only [sp, sb, lf, ls, az d, add_zero, sub_zero, ← la]
    have nz (u : V K n) : N 0 u = 0 := by simpa using (h.1.2 u).2 0 u
    have zn (u : V K n) : N u 0 = 0 := by simpa using (h.1.1 u).2 0 u
    have dz (a : V K k) : D a 0 = 0 := by simpa using (d.der a).1.2 0 0
    simp only [linSub (t.der _).1, (t.der _).1.1, (t.der _).2, linSub (h.1.2 _),
      linSub (h.1.1 _), linSub (d.der _).1, nz, zn, dz, c]
    congr 1
    abel
  · intros; simp only [sp,sb,lf,az t,sub_zero,lz]
  · intros; simp only [sp,lf,az t,sub_zero,lz]
  · intro x y z
    have tz (a : V K k) : T a 0 = 0 := by simpa using (t.der a).1.2 0 0
    simp only [sp,ls,linSub (t.der _).1,tz,t.comm (fstV x) (fstV y)]

lemma sShadow (x y : V K (k+n)) :
    modBracket (sdpBracket N (fun a u => D a u + T a u)) (sdpModMap T) x y =
      sdpBracket N D x y := by
  funext i
  simp only [modBracket, Pi.sub_apply, Pi.add_apply, sdpBracket, sdpModMap]
  split <;> abel

lemma sSkew (t : ∀ a, isSkewSymm (T a)) (x : V K (k+n)) :
    isSkewSymm (sdpModMap T x) := by
  intro y z
  rw [dc y, sp, sp, ld, ld, ds, ds, dc (T _ (sndV z))]
  have zero (u : V K n) : dot 0 u = 0 := by simp [dot]
  rw [zero, zero, zero_sub, zero_sub, ← neg_add, t _ _ _, neg_zero]

lemma plusAct (hn : isLieAlgebra N) (d : Act N D) (t : Act N T)
    (c : ∀ a b u, D a (T b u) = T b (D a u)) :
    Act N (fun a u => D a u + T a u) := by
  refine ⟨?_, ?_, fun a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intros; rw [d.add,t.add]; abel
  · intros; rw [d.mul,t.mul,smul_add]
  · intros; simp only [(d.der a).1.1,(t.der a).1.1]; abel
  · intros; simp only [(d.der a).1.2,(t.der a).1.2,smul_add]
  · intro x y
    simp only [(d.der a).2,(t.der a).2]
    simp only [(hn.1.1 _).1, (hn.1.2 _).1]
    abel
  · intro a b u
    simp only [(d.der _).1.1,(t.der _).1.1,c,d.comm a b,t.comm a b]
    abel

section
variable {F : Type} [Field F]
lemma spiralLie (a b : F) : isLieAlgebra (spiralHeintzeBracket a b) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro x <;> constructor <;> intros <;> funext i <;>
      simp [spiralHeintzeBracket] <;> split_ifs <;> ring
  · intro x
    funext i
    simp [spiralHeintzeBracket]
  · intro x y z
    funext i
    simp [spiralHeintzeBracket]
    split_ifs <;> ring

lemma spiralNormal (a b : F) :
    isNormalMod (spiralHeintzeBracket a b) (spiralModMap b) := by
  have bil : isBilinearOp (spiralModMap b) := by
    constructor <;> intro x <;> constructor <;> intros <;> funext i <;>
      simp [spiralModMap] <;> split_ifs <;> ring
  refine ⟨bil, fun x => ⟨bil.1 x, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    intros
    funext i
    simp [spiralModMap, spiralHeintzeBracket] <;> split_ifs <;> ring

lemma spiralSkew (b : F) (x : V F 3) : isSkewSymm (spiralModMap b x) := by
  intro y z
  simp [dot,Fin.sum_univ_succ,spiralModMap]
  ring

lemma spiralEq (a b : F) :
    modBracket (spiralHeintzeBracket a b) (spiralModMap b) = spiralHeintzeBracket a 0 := by
  funext x y i
  simp [modBracket, spiralHeintzeBracket, spiralModMap]
  split_ifs <;> ring

variable [LinearOrder F] [IsStrictOrderedRing F]
lemma conn (a : F) (x y : V F 3) :
    leviCivita (spiralHeintzeBracket a 0) x y =
    ![a*(x 1*y 1+x 2*y 2), -a*x 1*y 0, -a*x 2*y 0] := by
  funext i
  fin_cases i <;> norm_num [leviCivita, dot, Fin.sum_univ_succ, stdBasis, spiralHeintzeBracket] <;> split_ifs <;> first | contradiction | ring

lemma spiralCurv (a : F) (x y : V F 3) :
    dot (riemannCurv (spiralHeintzeBracket a 0) x y y) x =
      -(a*a)*(dot x x * dot y y - dot x y * dot x y) := by
  simp only [riemannCurv, conn]
  simp [dot, Fin.sum_univ_succ, spiralHeintzeBracket]
  ring
end

end OMA.Aux_mo_381760

open OMA.S_mo_381760 OMA.Aux_mo_381760

theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m b p h g
    exact modify h g
  · intro K _ _ _ m b p h g s
    exact ⟨shift s, curv h g s, fun x y => by rw [curv h g s]⟩
  · intro A N D _ _ σ κ d hs hk c inv iso
    have one (a : A) : σ a 1 = 1 := by
      have e := hs.2.2 a 1 1
      simpa using (mul_left_cancel (a := σ a 1)
        (show σ a 1 * σ a 1 = σ a 1 * 1 by simpa using e.symm))
    have back (a : A) (v : N) : σ a (σ (-a) v) = v := by
      rw [← hs.2.1, add_neg_cancel, hs.1]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro v; simp only [hk.1, hs.1]
    · intro a b v
      simp only [hs.2.1, hk.2.1, c b a]
    · intro a u v; simp only [hk.2.2, hs.2.2]
    · intro p q r
      simp only [sdpMul, add_assoc, mul_assoc, hs.2.1, hs.2.2]
    · intro p
      simp [sdpMul, hs.1, one]
    · intro p
      refine ⟨(-p.1, σ (-p.1) p.2⁻¹), ?_, ?_⟩
      · simp [sdpMul,back]
      · simp [sdpMul, ← hs.2.2, one]
    · intro p q r
      have e := inv p (q.1, κ (-p.1) q.2) (r.1, κ (-p.1) r.2)
      rw [iso (-p.1) q r] at e
      simpa only [sdpMul, ← hk.2.1, add_neg_cancel, hk.1] using e
  · intro K _ _ _ k n N S T h sa' sm' sd ta tm td sk sc tc c
    have s : Act N S := ⟨sa',sm',sd,sc⟩
    have t : Act N T := ⟨ta,tm,td,tc⟩
    have d := plusAct h s t c
    have l := sLie h d
    have g := sNorm h d t (by
      intro a b u
      simp only [c,tc a b,(td b).1.1])
    have e := funext fun x => funext fun y => sShadow (N := N) (D := S) (T := T) x y
    refine ⟨l,g,sSkew sk,e,?_⟩
    intro x y z
    have w := curv l g (sSkew sk) x y z
    rw [e] at w
    exact w
  · intro F _ _ _ a b
    have l := spiralLie a b
    have g := spiralNormal a b
    refine ⟨l,g,spiralSkew b,spiralEq a b,?_,?_,?_⟩
    · intro hb r v _ hv e
      have u := congrFun e 1
      have w := congrFun e 2
      norm_num [spiralHeintzeBracket, stdBasis, Fin.ext_iff] at u w
      have zero : b * (v 1 ^ 2 + v 2 ^ 2) = 0 := by
        linear_combination v 1 * w - v 2 * u
      have q := (mul_eq_zero.mp zero).resolve_left hb
      rcases hv with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1), sq_nonneg (v 2)]
    · intro x v hv
      funext i
      fin_cases i <;> norm_num [spiralHeintzeBracket,hv] <;> ring!
    · intro x y
      have w := curv l g (spiralSkew b) x y y
      rw [spiralEq] at w
      rw [← w, spiralCurv]
      refine ⟨rfl,rfl,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg _)) ?_⟩
      simp [dot,Fin.sum_univ_succ]
      nlinarith only [sq_nonneg (x 0*y 1-x 1*y 0), sq_nonneg (x 0*y 2-x 2*y 0),
        sq_nonneg (x 1*y 2-x 2*y 1)]
