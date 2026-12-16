import OMAStatements.S_mo_377568
import Mathlib

-- Problem: mo-377568
-- Upstream: https://mathoverflow.net/questions/377568
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_377568.Sol

theorem mul_zero' (R : IntDomain) (x : R.carrier) : R.mul x R.zero = R.zero := by
  have hz : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_zero]
  have hneg := congrArg (R.add (R.neg (R.mul x R.zero))) hz
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at hneg
  exact hneg

theorem zero_mul' (R : IntDomain) (x : R.carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm]; exact mul_zero' R x

theorem finSum_zero (R : IntDomain) (t : Nat → R.carrier) (n : Nat)
    (h : ∀ i, i < n → t i = R.zero) : finSum R n t = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (finSum R n t) (t n) = R.zero
    rw [ih (fun i hi => h i (by omega)), h n (by omega), R.zero_add]

theorem finSum_single (R : IntDomain) (t : Nat → R.carrier) (k n : Nat) (hk : k < n)
    (h : ∀ i, i < n → i ≠ k → t i = R.zero) : finSum R n t = t k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change R.add (finSum R n t) (t n) = t k
    by_cases hkn : k = n
    · subst hkn
      rw [finSum_zero R t k (fun i hi => h i (by omega) (by omega)), R.zero_add]
    · rw [ih (by omega) (fun i hi hik => h i (by omega) hik), h n (by omega) (by omega),
        R.add_zero]

theorem lead (R : IntDomain) (c : Nat → R.carrier) (N : Nat) (h : ∀ k, N ≤ k → c k = R.zero)
    (h0 : c 0 ≠ R.zero) : ∃ n, c n ≠ R.zero ∧ ∀ k, n < k → c k = R.zero := by
  induction N with
  | zero => exact absurd (h 0 (Nat.le_refl 0)) h0
  | succ N ih =>
    by_cases hN : c N = R.zero
    · apply ih
      intro k hk
      by_cases hkN : k = N
      · rw [hkN]; exact hN
      · exact h k (by omega)
    · exact ⟨N, hN, fun k hk => h k hk⟩

theorem part1 (R : IntDomain) (u : PolyUnit R) :
    ∃ c : Units R, PolyEq u.val (constPolyUnit R c).val := by
  have h0 : R.mul (u.val.coeff 0) (u.inv.coeff 0) = R.one := by
    have h := u.val_inv 0
    change R.add R.zero (R.mul (u.val.coeff 0) (u.inv.coeff 0)) = R.one at h
    rw [R.zero_add] at h
    exact h
  have hu : u.val.coeff 0 ≠ R.zero := by
    intro h; rw [h, zero_mul'] at h0; exact R.zero_ne_one h0
  have hv : u.inv.coeff 0 ≠ R.zero := by
    intro h; rw [h, mul_zero'] at h0; exact R.zero_ne_one h0
  obtain ⟨A, hA⟩ := u.val.finite_support
  obtain ⟨B, hB⟩ := u.inv.finite_support
  obtain ⟨n, hn, hn'⟩ := lead R _ A hA hu
  obtain ⟨m, hm, hm'⟩ := lead R _ B hB hv
  have key : polyMulCoeff u.val u.inv (n + m) = R.mul (u.val.coeff n) (u.inv.coeff m) := by
    have h := finSum_single R
      (fun i => R.mul (u.val.coeff i) (u.inv.coeff (n + m - i))) n (n + m + 1) (by omega) (by
        intro i hi hin
        by_cases hlt : n < i
        · rw [hn' i hlt, zero_mul']
        · rw [hm' (n + m - i) (by omega), mul_zero'])
    have e : n + m - n = m := by omega
    rw [e] at h
    exact h
  have hn0 : n = 0 := by
    apply Classical.byContradiction
    intro hne
    have h := u.val_inv (n + m)
    rw [key] at h
    obtain ⟨s, hs⟩ : ∃ s, n + m = s + 1 := ⟨n + m - 1, by omega⟩
    rw [hs] at h
    cases R.mul_eq_zero _ _ h with
    | inl h => exact hn h
    | inr h => exact hm h
  refine ⟨⟨u.val.coeff 0, u.inv.coeff 0, h0⟩, ?_⟩
  intro k
  cases k with
  | zero => rfl
  | succ k => exact hn' (k + 1) (by omega)

theorem constPt_constKan (A : Type) (a : A) (n : Nat) : constPt (constKan A a) n = a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem part3 : IsMotHomotopyFiberSeq (MotMap.id ptMot) gmBasepointMap := by
  intro R
  refine ⟨fun n x => (constPt_constKan (Units R) (Units.one R) n).symm,
    Quot.lift (fun x => Quot.mk _ ⟨x, Units.one R, rfl, rfl⟩) (fun a b _ => rfl),
    fun x => rfl, ?_, ?_⟩
  · intro a b _
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  · intro y
    induction y using Quot.ind with
    | mk y =>
      obtain ⟨e, g, h1, h2⟩ := y
      refine ⟨Quot.mk _ (), ?_⟩
      have hg : g = Units.one R := h2
      subst hg
      rfl

def v {E : PointedKan} (f : PointedMap E BZ) (e : E.obj 1) : Int :=
  BZSimplex.val (f.toFun 1 e) ⟨1, by omega⟩

theorem bz2 (s : BZSimplex 2) :
    (bzFace ⟨1, by omega⟩ s).val ⟨1, by omega⟩ =
      (bzFace ⟨2, by omega⟩ s).val ⟨1, by omega⟩ + (bzFace ⟨0, by omega⟩ s).val ⟨1, by omega⟩ := by
  change s.val ⟨2, by omega⟩ - s.val ⟨0, by omega⟩ =
    (s.val ⟨1, by omega⟩ - s.val ⟨0, by omega⟩) + (s.val ⟨2, by omega⟩ - s.val ⟨1, by omega⟩)
  omega

theorem v_add {E : PointedKan} (f : PointedMap E BZ) (s : E.obj 2) :
    v f (E.face ⟨1, by omega⟩ s) = v f (E.face ⟨2, by omega⟩ s) + v f (E.face ⟨0, by omega⟩ s) := by
  unfold v
  rw [f.map_face, f.map_face, f.map_face]
  exact bz2 (f.toFun 2 s)

theorem v_degen {E : PointedKan} (f : PointedMap E BZ) (x : E.obj 0) :
    v f (E.degen ⟨0, by omega⟩ x) = 0 := by
  unfold v
  rw [f.map_degen]
  exact BZSimplex.zero_eq (f.toFun 0 x)

def w {E : PointedKan} (f : PointedMap E BZ) : Pi1 E → Int :=
  Quot.lift (fun g => v f g.edge) (by
    intro a b ⟨s, h2, h1, h0⟩
    have h := v_add f s
    rw [h2, h1, h0, v_degen] at h
    omega)

def S {E B : PointedKan} (p : PointedMap E B) (q : PointedMap B BZ) (x y : HofibObj p) : Prop :=
  ∃ a : E.obj 1, E.face ⟨1, by omega⟩ a = x.ptE ∧ E.face ⟨0, by omega⟩ a = y.ptE ∧
    v q x.pathB = v (PointedMap.comp q p) a + v q y.pathB

theorem S_symm {E B : PointedKan} (p : PointedMap E B) (q : PointedMap B BZ) (x y : HofibObj p)
    (h : S p q x y) : S p q y x := by
  obtain ⟨a, h1, h0, hv⟩ := h
  obtain ⟨s, s1, s2⟩ := E.fill2_0 (E.degen ⟨0, by omega⟩ x.ptE) a
    ((E.face_degen_succ ⟨0, by omega⟩ x.ptE).trans h1.symm)
  have f1 : E.face ⟨0, by omega⟩ (E.face ⟨1, by omega⟩ s) =
      E.face ⟨0, by omega⟩ (E.face ⟨0, by omega⟩ s) :=
    E.face_face (n := 0) ⟨0, by omega⟩ ⟨0, by omega⟩ s (Nat.le_refl 0)
  have f2 : E.face ⟨0, by omega⟩ (E.face ⟨2, by omega⟩ s) =
      E.face ⟨1, by omega⟩ (E.face ⟨0, by omega⟩ s) :=
    E.face_face (n := 0) ⟨0, by omega⟩ ⟨1, by omega⟩ s (Nat.zero_le 1)
  refine ⟨E.face ⟨0, by omega⟩ s, ?_, ?_, ?_⟩
  · rw [← f2, s2, h0]
  · rw [← f1, s1]; exact E.face_degen_eq ⟨0, by omega⟩ x.ptE
  · have h := v_add (PointedMap.comp q p) s
    rw [s1, s2, v_degen] at h
    omega

theorem S_trans {E B : PointedKan} (p : PointedMap E B) (q : PointedMap B BZ)
    (x y z : HofibObj p) (h : S p q x y) (h' : S p q y z) : S p q x z := by
  obtain ⟨a, h1, h0, hv⟩ := h
  obtain ⟨b, k1, k0, kv⟩ := h'
  obtain ⟨s, s0, s2⟩ := E.fill2_1 b a (k1.trans h0.symm)
  have f1 : E.face ⟨0, by omega⟩ (E.face ⟨1, by omega⟩ s) =
      E.face ⟨0, by omega⟩ (E.face ⟨0, by omega⟩ s) :=
    E.face_face (n := 0) ⟨0, by omega⟩ ⟨0, by omega⟩ s (Nat.le_refl 0)
  have f2 : E.face ⟨1, by omega⟩ (E.face ⟨2, by omega⟩ s) =
      E.face ⟨1, by omega⟩ (E.face ⟨1, by omega⟩ s) :=
    E.face_face (n := 0) ⟨1, by omega⟩ ⟨1, by omega⟩ s (Nat.le_refl 1)
  refine ⟨E.face ⟨1, by omega⟩ s, ?_, ?_, ?_⟩
  · rw [← f2, s2, h1]
  · rw [f1, s0, k0]
  · have h := v_add (PointedMap.comp q p) s
    rw [s0, s2] at h
    omega

theorem S_of_rel {E B : PointedKan} (p : PointedMap E B) (q : PointedMap B BZ) (x y : HofibObj p)
    (h : HofibRel p x y) : S p q x y := by
  obtain ⟨a, s, h1, h0, s2, s0, s1⟩ := h
  refine ⟨a, h1, h0, ?_⟩
  have h := v_add q s
  rw [s0, s1, s2] at h
  exact h

theorem S_of_eq {E B : PointedKan} (p : PointedMap E B) (q : PointedMap B BZ) (x y : HofibObj p)
    (h : Quot.mk (HofibRel p) x = Quot.mk (HofibRel p) y) : S p q x y := by
  let L : Pi0Hofib p → Prop := Quot.lift (fun z => S p q x z) (fun a b hab =>
    propext ⟨fun t => S_trans p q _ _ _ t (S_of_rel p q _ _ hab),
      fun t => S_trans p q _ _ _ t (S_symm p q _ _ (S_of_rel p q _ _ hab))⟩)
  have hx : L (Quot.mk _ x) := by
    refine ⟨E.degen ⟨0, by omega⟩ x.ptE, E.face_degen_succ ⟨0, by omega⟩ x.ptE,
      E.face_degen_eq ⟨0, by omega⟩ x.ptE, ?_⟩
    rw [v_degen]; omega
  rw [h] at hx
  exact hx

theorem bz0 (a b : BZSimplex 0) : a = b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have : a = b := by
    funext k
    have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hk, ha, hb]
  subst this
  rfl

def oneLoop : Loop BZ where
  edge := (⟨fun k => (k.val : Int), rfl⟩ : BZSimplex 1)
  src_eq := bz0 _ _
  tgt_eq := bz0 _ _

theorem obs {F E B : PointedKan} (i : PointedMap F E) (p : PointedMap E B)
    (hF : ∀ x y : Pi0 F, x = y) (hE : ∀ a b : Pi1 E, a = b) (q : PointedMap B BZ)
    (hq : ∀ z : Pi1 BZ, ∃ x : Pi1 B, mapPi1 q x = z) : ¬ IsHomotopyFiberSeq i p := by
  rintro ⟨_, comp, _, _, hs⟩
  have sub : ∀ a b : Pi0Hofib p, a = b := by
    intro a b
    obtain ⟨a', rfl⟩ := hs a
    obtain ⟨b', rfl⟩ := hs b
    rw [hF a' b']
  obtain ⟨x, hx⟩ := hq (Quot.mk _ oneLoop)
  induction x using Quot.ind with
  | mk g =>
    have h1 : v q g.edge = 1 := congrArg (w (PointedMap.id BZ)) hx
    obtain ⟨a, a1, a0, av⟩ := S_of_eq p q
      ⟨E.pt, g.edge, g.src_eq.trans p.map_pt.symm, g.tgt_eq⟩
      ⟨E.pt, B.degen ⟨0, by omega⟩ B.pt,
        (B.face_degen_succ ⟨0, by omega⟩ B.pt).trans p.map_pt.symm,
        B.face_degen_eq ⟨0, by omega⟩ B.pt⟩ (sub _ _)
    have h2 : v (PointedMap.comp q p) a = v (PointedMap.comp q p) (E.degen ⟨0, by omega⟩ E.pt) :=
      congrArg (w (PointedMap.comp q p)) (hE (Quot.mk _ ⟨a, a1, a0⟩)
        (Quot.mk _ ⟨E.degen ⟨0, by omega⟩ E.pt, E.face_degen_succ ⟨0, by omega⟩ E.pt,
          E.face_degen_eq ⟨0, by omega⟩ E.pt⟩))
    rw [v_degen] at h2
    dsimp only at av
    rw [v_degen, h1, h2] at av
    omega

/-! Non-vacuity -/

def ZZ : IntDomain where
  carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_ne_one := by decide
  mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

def z (n : Nat) : BZSimplex n := ⟨fun _ => 0, rfl⟩

def H (A : Type) (a : A) : Type := {h : A → Bool // h a = false}

def H0 (A : Type) (a : A) : H A a := ⟨fun _ => false, rfl⟩

def KO (A : Type) (a : A) (n : Nat) : Type := {f : H A a → BZSimplex n // f (H0 A a) = z n}

theorem KO_ext {A : Type} {a : A} {n : Nat} (x y : KO A a n) (h : ∀ t, x.1 t = y.1 t) : x = y :=
  Subtype.ext (funext h)

theorem choice_fill {A : Type} {a : A} {n : Nat} (P : H A a → BZSimplex n → Prop)
    (h : ∀ t, ∃ s, P t s) (h0 : P (H0 A a) (z n)) : ∃ s : KO A a n, ∀ t, P t (s.1 t) := by
  have h' : ∀ t, ∃ s, P t s ∧ (t = H0 A a → s = z n) := by
    intro t
    by_cases ht : t = H0 A a
    · subst ht; exact ⟨z n, h0, fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, fun e => absurd e ht⟩
  exact ⟨⟨fun t => Classical.choose (h' t), (Classical.choose_spec (h' _)).2 rfl⟩,
    fun t => (Classical.choose_spec (h' t)).1⟩

def K (A : Type) (a : A) : PointedKan where
  obj := KO A a
  face := fun i x => ⟨fun t => bzFace i (x.1 t), (congrArg (bzFace i) x.2).trans rfl⟩
  degen := fun i x => ⟨fun t => bzDegen i (x.1 t), (congrArg (bzDegen i) x.2).trans rfl⟩
  face_face := fun i j x h => KO_ext _ _ fun t => BZ.face_face i j (x.1 t) h
  face_degen_eq := fun i x => KO_ext _ _ fun t => BZ.face_degen_eq i (x.1 t)
  face_degen_succ := fun i x => KO_ext _ _ fun t => BZ.face_degen_succ i (x.1 t)
  pt := ⟨fun _ => z 0, rfl⟩
  fill2_0 := by
    intro e1 e2 h
    obtain ⟨s, hs⟩ := choice_fill (a := a)
      (fun t s => bzFace ⟨1, by omega⟩ s = e1.1 t ∧ bzFace ⟨2, by omega⟩ s = e2.1 t)
      (fun t => BZ.fill2_0 (e1.1 t) (e2.1 t) (bz0 _ _))
      (by rw [e1.2, e2.2]; exact ⟨rfl, rfl⟩)
    exact ⟨s, KO_ext _ _ fun t => (hs t).1, KO_ext _ _ fun t => (hs t).2⟩
  fill2_1 := by
    intro e1 e2 h
    obtain ⟨s, hs⟩ := choice_fill (a := a)
      (fun t s => bzFace ⟨0, by omega⟩ s = e1.1 t ∧ bzFace ⟨2, by omega⟩ s = e2.1 t)
      (fun t => BZ.fill2_1 (e1.1 t) (e2.1 t) (bz0 _ _))
      (by rw [e1.2, e2.2]; exact ⟨rfl, rfl⟩)
    exact ⟨s, KO_ext _ _ fun t => (hs t).1, KO_ext _ _ fun t => (hs t).2⟩
  fill2_2 := by
    intro e1 e2 h
    obtain ⟨s, hs⟩ := choice_fill (a := a)
      (fun t s => bzFace ⟨0, by omega⟩ s = e1.1 t ∧ bzFace ⟨1, by omega⟩ s = e2.1 t)
      (fun t => BZ.fill2_2 (e1.1 t) (e2.1 t) (bz0 _ _))
      (by rw [e1.2, e2.2]; exact ⟨rfl, rfl⟩)
    exact ⟨s, KO_ext _ _ fun t => (hs t).1, KO_ext _ _ fun t => (hs t).2⟩

def Kmap {A B : Type} {a : A} {b : B} (f : A → B) (hf : f a = b) : PointedMap (K A a) (K B b) where
  toFun := fun _ x => ⟨fun t => x.1 ⟨fun s => t.1 (f s), (congrArg t.1 hf).trans t.2⟩, x.2⟩
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

theorem K_unit (n : Nat) (x y : KO Unit () n) : x = y := by
  apply KO_ext
  intro t
  have ht : t = H0 Unit () := Subtype.ext (funext fun _ => t.2)
  rw [ht, x.2, y.2]

def neg1 : Units ZZ := ⟨(-1 : Int), (-1 : Int), rfl⟩

def isNeg (x : Int) : Bool := decide (x = -1)

def hh : H (Units ZZ) (Units.one ZZ) := ⟨fun u => isNeg u.val, rfl⟩

def toBZ : PointedMap (K (Units ZZ) (Units.one ZZ)) BZ where
  toFun := fun _ x => x.1 hh
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

def real : ComplexRealization where
  realizeObj := fun X => K ((X.eval ZZ).obj 0) (X.eval ZZ).pt
  realizeMap := fun m => Kmap ((m.app ZZ).toFun 0) (m.app ZZ).map_pt
  realize_id := fun _ _ _ => rfl
  realize_comp := fun _ _ _ _ => rfl
  realize_pt := by
    constructor
    · intro x y
      induction x using Quot.ind with
      | mk x =>
      induction y using Quot.ind with
      | mk y => exact congrArg (Quot.mk _) (K_unit 0 x y)
    · intro x y
      induction x using Quot.ind with
      | mk x =>
      induction y using Quot.ind with
      | mk y =>
        obtain ⟨x, _, _⟩ := x
        obtain ⟨y, _, _⟩ := y
        have h : x = y := K_unit 1 x y
        subst h
        rfl
  realize_Gm_to_BZ := toBZ
  realize_Gm_pi1_surj := by
    intro y
    induction y using Quot.ind with
    | mk g =>
      let e : KO (Units ZZ) (Units.one ZZ) 1 :=
        ⟨fun t => cond (t.1 neg1) g.edge (z 1), rfl⟩
      exact ⟨Quot.mk _ ⟨e, KO_ext _ _ fun _ => bz0 _ _, KO_ext _ _ fun _ => bz0 _ _⟩, rfl⟩

theorem part4 (T : ComplexRealization) :
    ¬ IsHomotopyFiberSeq (T.realizeMap (MotMap.id ptMot)) (T.realizeMap gmBasepointMap) :=
  obs _ _ T.realize_pt.1 T.realize_pt.2 T.realize_Gm_to_BZ T.realize_Gm_pi1_surj

end OMA.S_mo_377568.Sol

theorem OMA.solution : type_of% @OMA.S_mo_377568.main :=
  ⟨OMA.S_mo_377568.Sol.part1, fun _ _ _ h => h 0, OMA.S_mo_377568.Sol.part3,
    OMA.S_mo_377568.Sol.part4,
    fun T => ⟨_, _, _, _, _, OMA.S_mo_377568.Sol.part3, OMA.S_mo_377568.Sol.part4 T⟩,
    ⟨OMA.S_mo_377568.Sol.real⟩⟩
