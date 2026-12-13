import OMAStatements.S_mo_232243
import Mathlib

-- Problem: mo-232243
-- Upstream: https://mathoverflow.net/questions/232243
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P232243
open OMA.S_mo_232243

theorem K_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem K_mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

theorem K_rdist (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem K_neg_add_cancel (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm]; exact K.add_neg a

theorem K_idem (K : FieldData) (t : K.Carrier) (h : K.add t t = t) : t = K.zero := by
  have h2 : K.add (K.add t t) (K.neg t) = K.add t (K.neg t) := by rw [h]
  rw [K.add_assoc, K.add_neg, K_add_zero] at h2
  exact h2

theorem K_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  apply K_idem K
  rw [← K_rdist, K.zero_add]

theorem K_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm]; exact K_zero_mul K a

def kRing (K : FieldData) : CommRing K.Carrier where
  add := K.add
  zero := K.zero
  neg := K.neg
  mul := K.mul
  one := K.one
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K_add_zero K
  add_comm := K.add_comm
  neg_add_cancel := K_neg_add_cancel K
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := K_mul_one K
  left_distrib := K.left_distrib
  right_distrib := K_rdist K
  zero_mul := K_zero_mul K
  mul_zero := K_mul_zero K
  mul_comm := K.mul_comm

theorem K_neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a := by
  letI := kRing K; exact neg_neg a

theorem K_neg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  letI := kRing K; exact neg_zero

theorem K_nn_add (K : FieldData) (a b : K.Carrier) :
    K.neg (K.neg (K.add a b)) = K.neg (K.add (K.neg a) (K.neg b)) := by
  letI := kRing K
  show -(-(a + b)) = -(-a + -b)
  ring

theorem K_nn_mul (K : FieldData) (a b : K.Carrier) :
    K.neg (K.neg (K.mul a b)) = K.neg (K.mul (K.neg a) b) := by
  letI := kRing K
  show -(-(a * b)) = -(-a * b)
  ring

theorem A_add_zero {K : FieldData} (A : AugAlg K) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm]; exact A.zero_add x

theorem A_neg_add_cancel {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.add (A.neg x) x = A.zero := by
  rw [A.add_comm]; exact A.add_neg x

theorem A_idem {K : FieldData} (A : AugAlg K) (t : A.Carrier) (h : A.add t t = t) : t = A.zero := by
  have h2 : A.add (A.add t t) (A.neg t) = A.add t (A.neg t) := by rw [h]
  rw [A.add_assoc, A.add_neg, A_add_zero] at h2
  exact h2

theorem A_mul_zero {K : FieldData} (A : AugAlg K) (x : A.Carrier) : A.mul x A.zero = A.zero := by
  apply A_idem A
  rw [← A.left_distrib, A.zero_add]

theorem A_zero_mul {K : FieldData} (A : AugAlg K) (x : A.Carrier) : A.mul A.zero x = A.zero := by
  apply A_idem A
  rw [← A.right_distrib, A.zero_add]

def aRing {K : FieldData} (A : AugAlg K) : Ring A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  mul := A.mul
  one := A.one
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A_add_zero A
  add_comm := A.add_comm
  neg_add_cancel := A_neg_add_cancel A
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one
  left_distrib := A.left_distrib
  right_distrib := A.right_distrib
  zero_mul := A_zero_mul A
  mul_zero := A_mul_zero A

theorem A_neg_neg {K : FieldData} (A : AugAlg K) (x : A.Carrier) : A.neg (A.neg x) = x := by
  letI := aRing A; exact neg_neg x

theorem A_neg_zero {K : FieldData} (A : AugAlg K) : A.neg A.zero = A.zero := by
  letI := aRing A; exact neg_zero

theorem A_neg_add {K : FieldData} (A : AugAlg K) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  letI := aRing A; exact neg_add x y

theorem A_smul_zero {K : FieldData} (A : AugAlg K) (c : K.Carrier) : A.smul c A.zero = A.zero := by
  apply A_idem A
  rw [← A.smul_add, A.zero_add]

theorem A_zero_smul {K : FieldData} (A : AugAlg K) (x : A.Carrier) : A.smul K.zero x = A.zero := by
  apply A_idem A
  rw [← A.add_smul, K.zero_add]

theorem A_neg_smul {K : FieldData} (A : AugAlg K) (c : K.Carrier) (x : A.Carrier) :
    A.smul (K.neg c) x = A.neg (A.smul c x) := by
  have h : A.add (A.smul c x) (A.smul (K.neg c) x) = A.zero := by
    rw [← A.add_smul, K.add_neg, A_zero_smul]
  letI := aRing A
  have h' : A.smul c x + A.smul (K.neg c) x = 0 := h
  exact eq_neg_of_add_eq_zero_right h'

theorem A_aug_zero {K : FieldData} (A : AugAlg K) : A.aug A.zero = K.zero := by
  apply K_idem K
  rw [← A.aug_add, A.zero_add]

theorem A_pair {K : FieldData} (A : AugAlg K) (u : A.Carrier) :
    A.add u (A.add (A.neg u) A.zero) = A.zero := by
  letI := aRing A
  show u + (-u + 0) = 0
  abel

theorem A_lin3 {K : FieldData} (A : AugAlg K) (u v : A.Carrier) :
    A.add u (A.add v (A.add (A.neg (A.add u v)) A.zero)) = A.zero := by
  letI := aRing A
  show u + (v + (-(u + v) + 0)) = 0
  abel

theorem A_lin3' {K : FieldData} (A : AugAlg K) (s t : A.Carrier) :
    A.add (A.add s t) (A.add (A.neg s) (A.add (A.neg t) A.zero)) = A.zero := by
  letI := aRing A
  show (s + t) + (-s + (-t + 0)) = 0
  abel

theorem A_swap {K : FieldData} (A : AugAlg K) (a b c : A.Carrier) :
    A.add (A.add a c) b = A.add (A.add a b) c := by
  letI := aRing A
  show (a + c) + b = (a + b) + c
  abel

theorem A_cancel_mid {K : FieldData} (A : AugAlg K) (s x : A.Carrier) :
    A.add s (A.add x (A.neg s)) = x := by
  letI := aRing A
  show s + (x + -s) = x
  abel

theorem p_mono {K : FieldData} (A : AugAlg K) :
    ∀ n x, InAugPower A n x → ∀ m, m ≤ n → InAugPower A m x := by
  intro n x h
  induction h with
  | zero x =>
    intro m hm
    have : m = 0 := by omega
    subst this
    exact InAugPower.zero x
  | zero_elem p => intro m _; exact InAugPower.zero_elem m
  | @prod p a x ha hx ih =>
    intro m hm
    cases m with
    | zero => exact InAugPower.zero _
    | succ m => exact InAugPower.prod ha (ih m (by omega))
  | add hx hy ihx ihy => intro m hm; exact InAugPower.add (ihx m hm) (ihy m hm)
  | smul c hx ih => intro m hm; exact InAugPower.smul c (ih m hm)

theorem p_left {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    ∀ q y, InAugPower A q y → InAugPower A q (A.mul x y) := by
  intro q y h
  induction h with
  | zero y => exact InAugPower.zero _
  | zero_elem p => rw [A_mul_zero]; exact InAugPower.zero_elem p
  | @prod p a y ha hy ih =>
    rw [← A.mul_assoc]
    exact InAugPower.prod (by rw [A.aug_mul, ha, K_mul_zero]) hy
  | add hx hy ihx ihy => rw [A.left_distrib]; exact InAugPower.add ihx ihy
  | smul c hx ih => rw [A.smul_mul_right]; exact InAugPower.smul c ih

theorem p_mul_mem {K : FieldData} (A : AugAlg K) :
    ∀ p x, InAugPower A p x → ∀ q y, InAugPower A q y → InAugPower A (p + q) (A.mul x y) := by
  intro p x h
  induction h with
  | zero x => intro q y hy; rw [Nat.zero_add]; exact p_left A x q y hy
  | zero_elem p => intro q y _; rw [A_zero_mul]; exact InAugPower.zero_elem _
  | @prod p a x ha hx ih =>
    intro q y hy
    rw [A.mul_assoc, show p + 1 + q = (p + q) + 1 by omega]
    exact InAugPower.prod ha (ih q y hy)
  | add hx1 hx2 ih1 ih2 =>
    intro q y hy; rw [A.right_distrib]; exact InAugPower.add (ih1 q y hy) (ih2 q y hy)
  | smul c hx ih =>
    intro q y hy; rw [A.smul_mul_left]; exact InAugPower.smul c (ih q y hy)

theorem p_gr {K : FieldData} (A : AugAlg K) : ∀ p q x₁ x₂ y₁ y₂,
    InAugPower A p x₁ → InAugPower A p x₂ →
    InAugPower A q y₁ → InAugPower A q y₂ →
    InAugPower A (p + 1) (A.add x₁ (A.neg x₂)) →
    InAugPower A (q + 1) (A.add y₁ (A.neg y₂)) →
    InAugPower A (p + q + 1) (A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂))) := by
  intro p q x1 x2 y1 y2 _ hx2 hy1 _ hdx hdy
  have e : A.add (A.mul x1 y1) (A.neg (A.mul x2 y2)) =
      A.add (A.mul (A.add x1 (A.neg x2)) y1) (A.mul x2 (A.add y1 (A.neg y2))) := by
    letI := aRing A
    show x1 * y1 + -(x2 * y2) = (x1 + -x2) * y1 + x2 * (y1 + -y2)
    simp only [add_mul, mul_add, neg_mul, mul_neg]
    abel
  rw [e]
  have h1 := p_mul_mem A _ _ hdx _ _ hy1
  have h2 := p_mul_mem A _ _ hx2 _ _ hdy
  rw [show p + 1 + q = p + q + 1 by omega] at h1
  rw [show p + (q + 1) = p + q + 1 by omega] at h2
  exact InAugPower.add h1 h2

theorem p_proj_zero {K : FieldData} (G : GradedConnectedAlg K) (d : Nat) :
    G.proj d G.zero = G.zero := by
  apply A_idem G.toAugAlg
  rw [← G.proj_add, G.zero_add]

theorem p_graded {K : FieldData} (G : GradedConnectedAlg K) (p : Nat) (x : G.Carrier)
    (h : InAugPower G.toAugAlg p x) : ∀ d, d < p → G.proj d x = G.zero := by
  induction h with
  | zero x => intro d hd; exact absurd hd (Nat.not_lt_zero d)
  | zero_elem p => intro d _; exact p_proj_zero G d
  | @prod p a x ha hx ih =>
    intro d hd
    apply G.proj_mul_vanish 1 p a x _ ih d (by omega)
    intro e he
    have : e = 0 := by omega
    subst this
    rw [G.proj_zero_eq, ha, A_zero_smul]
  | add hx hy ihx ihy => intro d hd; rw [G.proj_add, ihx d hd, ihy d hd, G.zero_add]
  | smul c hx ih => intro d hd; rw [G.proj_smul, ih d hd, A_smul_zero]

theorem p_wordProd_append {K : FieldData} (A : AugAlg K) (L w : List (AugElem A)) :
    wordProd A (L ++ w) = A.mul (wordProd A L) (wordProd A w) := by
  induction L with
  | nil => simp only [List.nil_append, wordProd, A.one_mul]
  | cons a L ih => simp only [List.cons_append, wordProd, ih, A.mul_assoc]

theorem p_eval_append {K : FieldData} (A : AugAlg K) (z1 z2 : Cobar0 K A) :
    cobarEval A (z1 ++ z2) = A.add (cobarEval A z1) (cobarEval A z2) := by
  induction z1 with
  | nil => exact (A.zero_add _).symm
  | cons t r ih =>
    obtain ⟨c, w⟩ := t
    simp only [List.cons_append, cobarEval, ih, A.add_assoc]

theorem p_eval_neg {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) :
    cobarEval A (cobarNeg A z) = A.neg (cobarEval A z) := by
  induction z with
  | nil => exact (A_neg_zero A).symm
  | cons t r ih =>
    obtain ⟨c, w⟩ := t
    simp only [cobarNeg, cobarEval, ih, A_neg_smul, A_neg_add]

theorem p_sound {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) (h : IsCobarBdry A z) :
    cobarEval A z = A.zero := by
  induction h with
  | nil => rfl
  | d_bar c L R a b hab =>
    simp only [cobarEval, p_wordProd_append, wordProd, A.mul_assoc, A_neg_smul]
    exact A_pair A _
  | lin_zero w =>
    simp only [cobarEval, A_zero_smul, A.zero_add]
  | lin_add c1 c2 w =>
    simp only [cobarEval, A_neg_smul, A.add_smul]
    exact A_lin3 A _ _
  | lin_zero_elem c L R hz =>
    simp only [cobarEval, p_wordProd_append, wordProd, A_zero_mul, A_mul_zero, A_smul_zero,
      A.zero_add]
  | lin_add_elem c L R a b hab =>
    simp only [cobarEval, p_wordProd_append, wordProd, A.right_distrib, A.left_distrib,
      A.smul_add, A_neg_smul]
    exact A_lin3' A _ _
  | lin_smul_elem c s L R a hsa =>
    simp only [cobarEval, p_wordProd_append, wordProd, A.smul_mul_left, A.smul_mul_right,
      ← A.mul_smul, A_neg_smul]
    exact A_pair A _
  | @append z1 z2 _ _ ih1 ih2 =>
    rw [p_eval_append, ih1, ih2, A.zero_add]
  | @swap_mid z1 z2 z3 _ ih =>
    simp only [p_eval_append] at ih ⊢
    rw [A_swap]; exact ih
  | @sub_cancel z1 z2 _ _ ih1 ih2 =>
    rw [p_eval_append, p_eval_neg, ih2, A_neg_zero, A_add_zero] at ih1
    exact ih1

theorem p_neg_append {K : FieldData} (A : AugAlg K) (z1 z2 : Cobar0 K A) :
    cobarNeg A (z1 ++ z2) = cobarNeg A z1 ++ cobarNeg A z2 := by
  induction z1 with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨c, w⟩ := t
    simp only [List.cons_append, cobarNeg, ih]

theorem p_neg_neg {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) :
    cobarNeg A (cobarNeg A z) = z := by
  induction z with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨c, w⟩ := t
    simp only [cobarNeg, K_neg_neg, ih]

theorem p_bneg {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) (h : IsCobarBdry A z) :
    IsCobarBdry A (cobarNeg A z) := by
  induction h with
  | nil => exact IsCobarBdry.nil
  | d_bar c L R a b hab =>
    simp only [cobarNeg]
    exact IsCobarBdry.d_bar (K.neg c) L R a b hab
  | lin_zero w =>
    simp only [cobarNeg, K_neg_zero]
    exact IsCobarBdry.lin_zero w
  | lin_add c1 c2 w =>
    simp only [cobarNeg]
    rw [K_nn_add]
    exact IsCobarBdry.lin_add _ _ w
  | lin_zero_elem c L R hz =>
    simp only [cobarNeg]
    exact IsCobarBdry.lin_zero_elem (K.neg c) L R hz
  | lin_add_elem c L R a b hab =>
    simp only [cobarNeg]
    exact IsCobarBdry.lin_add_elem (K.neg c) L R a b hab
  | lin_smul_elem c s L R a hsa =>
    simp only [cobarNeg]
    rw [K_nn_mul]
    exact IsCobarBdry.lin_smul_elem (K.neg c) s L R a hsa
  | @append z1 z2 _ _ ih1 ih2 =>
    rw [p_neg_append]; exact IsCobarBdry.append ih1 ih2
  | @swap_mid z1 z2 z3 _ ih =>
    simp only [p_neg_append] at ih ⊢
    exact IsCobarBdry.swap_mid ih
  | @sub_cancel z1 z2 _ _ ih1 ih2 =>
    rw [p_neg_append] at ih1
    exact IsCobarBdry.sub_cancel ih1 ih2

theorem p_cancel {K : FieldData} (A : AugAlg K) {z b : Cobar0 K A}
    (h : IsCobarBdry A (z ++ b)) (hb : IsCobarBdry A b) : IsCobarBdry A z :=
  IsCobarBdry.sub_cancel (z₂ := cobarNeg A b) (by rw [p_neg_neg]; exact h) (p_bneg A b hb)

theorem p_bperm_aux {K : FieldData} (A : AugAlg K) {l1 l2 : Cobar0 K A}
    (hp : List.Perm l1 l2) :
    ∀ pre : Cobar0 K A, IsCobarBdry A (pre ++ l1) → IsCobarBdry A (pre ++ l2) := by
  induction hp with
  | nil => intro pre h; exact h
  | cons x _ ih =>
    intro pre h
    have := ih (pre ++ [x]) (by simpa using h)
    simpa using this
  | swap x y l =>
    intro pre h
    have h1 := IsCobarBdry.swap_mid (z₁ := pre) (z₂ := [y]) (z₃ := x :: l) (by simpa using h)
    have h2 := IsCobarBdry.swap_mid (z₁ := pre ++ [x]) (z₂ := l) (z₃ := [y]) (by simpa using h1)
    simpa using h2
  | trans _ _ ih1 ih2 => intro pre h; exact ih2 pre (ih1 pre h)

theorem p_bperm {K : FieldData} (A : AugAlg K) {z z' : Cobar0 K A}
    (h : IsCobarBdry A z) (hp : List.Perm z z') : IsCobarBdry A z' := by
  have := p_bperm_aux A hp [] (by simpa using h)
  simpa using this

theorem p_pair {K : FieldData} (A : AugAlg K) (c : K.Carrier) (w : List (AugElem A)) :
    IsCobarBdry A [(c, w), (K.neg c, w)] := by
  have h := IsCobarBdry.lin_add (A := A) c (K.neg c) w
  rw [K.add_neg, K_neg_zero] at h
  exact p_cancel A (z := [(c, w), (K.neg c, w)]) (b := [(K.zero, w)]) h (IsCobarBdry.lin_zero w)

theorem p_selfneg {K : FieldData} (A : AugAlg K) :
    ∀ z : Cobar0 K A, IsCobarBdry A (z ++ cobarNeg A z)
  | [] => IsCobarBdry.nil
  | (c, w) :: z => by
    have h := IsCobarBdry.append (p_pair A c w) (p_selfneg A z)
    refine p_bperm A h ?_
    classical
    exact List.perm_iff_count.mpr (fun x => by
      simp only [cobarNeg, List.cons_append, List.nil_append, List.count_append,
        List.count_cons, List.count_nil]
      omega)

def Eqv {K : FieldData} (A : AugAlg K) (z z' : Cobar0 K A) : Prop :=
  IsCobarBdry A (z ++ cobarNeg A z')

theorem p_esymm {K : FieldData} (A : AugAlg K) {z z' : Cobar0 K A} (h : Eqv A z z') :
    Eqv A z' z := by
  unfold Eqv at *
  have h2 := p_bneg A _ h
  rw [p_neg_append, p_neg_neg] at h2
  exact p_bperm A h2 List.perm_append_comm

theorem p_etrans {K : FieldData} (A : AugAlg K) {a b c : Cobar0 K A} (h1 : Eqv A a b)
    (h2 : Eqv A b c) : Eqv A a c := by
  unfold Eqv at *
  have h := IsCobarBdry.append h1 h2
  have h' : IsCobarBdry A ((a ++ cobarNeg A c) ++ (b ++ cobarNeg A b)) := by
    refine p_bperm A h ?_
    classical
    exact List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)
  exact p_cancel A h' (p_selfneg A b)

theorem p_eappend {K : FieldData} (A : AugAlg K) {a a' b b' : Cobar0 K A} (h1 : Eqv A a a')
    (h2 : Eqv A b b') : Eqv A (a ++ b) (a' ++ b') := by
  unfold Eqv at *
  rw [p_neg_append]
  refine p_bperm A (IsCobarBdry.append h1 h2) ?_
  classical
  exact List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

def zE {K : FieldData} (A : AugAlg K) : AugElem A := ⟨A.zero, A_aug_zero A⟩

def addE {K : FieldData} (A : AugAlg K) (a b : AugElem A) : AugElem A :=
  ⟨A.add a.val b.val, by rw [A.aug_add, a.2, b.2, K.zero_add]⟩

def wpE {K : FieldData} (A : AugAlg K) (b : AugElem A) (w : List (AugElem A)) : AugElem A :=
  ⟨A.mul b.val (wordProd A w), by rw [A.aug_mul, b.2, K_zero_mul]⟩

def smE {K : FieldData} (A : AugAlg K) (c : K.Carrier) (a : AugElem A) : AugElem A :=
  ⟨A.smul c a.val, by rw [A.aug_smul, a.2, K_mul_zero]⟩

theorem p_nf_nil {K : FieldData} (A : AugAlg K) :
    Eqv A [] [(K.zero, []), (K.one, [zE A])] := by
  unfold Eqv
  simp only [List.nil_append, cobarNeg, K_neg_zero]
  exact IsCobarBdry.append (z₁ := [(K.zero, [])]) (z₂ := [(K.neg K.one, [zE A])])
    (IsCobarBdry.lin_zero []) (IsCobarBdry.lin_zero_elem (K.neg K.one) [] [] (A_aug_zero A))

theorem p_nf_comb {K : FieldData} (A : AugAlg K) (c1 c2 : K.Carrier) (a1 a2 : AugElem A) :
    Eqv A [(c1, []), (K.one, [a1]), (c2, []), (K.one, [a2])]
      [(K.add c1 c2, []), (K.one, [addE A a1 a2])] := by
  unfold Eqv
  have B1 := IsCobarBdry.lin_add (A := A) c1 c2 []
  have B2 : IsCobarBdry A [(K.neg K.one, [addE A a1 a2]), (K.one, [a1]), (K.one, [a2])] := by
    have := p_bneg A _ (IsCobarBdry.lin_add_elem (A := A) K.one [] [] a1 a2 (addE A a1 a2).2)
    simp only [cobarNeg, K_neg_neg] at this
    exact this
  refine p_bperm A (IsCobarBdry.append B1 B2) ?_
  classical
  exact List.perm_iff_count.mpr (fun x => by
    simp only [cobarNeg, List.cons_append, List.nil_append, List.count_append,
      List.count_cons, List.count_nil]
    omega)

theorem p_collapse {K : FieldData} (A : AugAlg K) (c : K.Carrier) :
    ∀ (w : List (AugElem A)) (b : AugElem A), Eqv A [(c, b :: w)] [(c, [wpE A b w])]
  | [], b => by
    have e : wpE A b [] = b := Subtype.ext (A.mul_one b.val)
    rw [e]
    unfold Eqv
    exact p_selfneg A _
  | b2 :: w, b => by
    have hab : A.aug (A.mul b.val b2.val) = K.zero := by rw [A.aug_mul, b.2, K_zero_mul]
    have h1 : Eqv A [(c, ⟨A.mul b.val b2.val, hab⟩ :: w)] [(c, b :: b2 :: w)] :=
      IsCobarBdry.d_bar c [] w b b2 hab
    have h2 := p_collapse A c w ⟨A.mul b.val b2.val, hab⟩
    have e : wpE A ⟨A.mul b.val b2.val, hab⟩ w = wpE A b (b2 :: w) :=
      Subtype.ext (A.mul_assoc _ _ _)
    rw [e] at h2
    exact p_etrans A (p_esymm A h1) h2

theorem p_nf_single {K : FieldData} (A : AugAlg K) (t : K.Carrier × List (AugElem A)) :
    ∃ c a, Eqv A [t] [(c, []), (K.one, [a])] := by
  obtain ⟨c, w⟩ := t
  cases w with
  | nil =>
    refine ⟨c, zE A, ?_⟩
    unfold Eqv
    simp only [cobarNeg, List.cons_append, List.nil_append]
    exact IsCobarBdry.append (z₁ := [(c, []), (K.neg c, [])]) (z₂ := [(K.neg K.one, [zE A])])
      (p_pair A c []) (IsCobarBdry.lin_zero_elem (K.neg K.one) [] [] (A_aug_zero A))
  | cons b w =>
    refine ⟨K.zero, smE A c (wpE A b w), ?_⟩
    have E1 := p_collapse A c w b
    have E2 : Eqv A [(c, [wpE A b w])] [(K.one, [smE A c (wpE A b w)])] := by
      have h := IsCobarBdry.lin_smul_elem (A := A) K.one c [] [] (wpE A b w)
        (smE A c (wpE A b w)).2
      rw [K.one_mul] at h
      exact p_esymm A (z := [(K.one, [smE A c (wpE A b w)])]) (z' := [(c, [wpE A b w])]) h
    have E3 : Eqv A [(K.one, [smE A c (wpE A b w)])]
        [(K.zero, []), (K.one, [smE A c (wpE A b w)])] := by
      unfold Eqv
      refine p_bperm A (IsCobarBdry.append (p_pair A K.one [smE A c (wpE A b w)])
        (IsCobarBdry.lin_zero (A := A) [])) ?_
      classical
      exact List.perm_iff_count.mpr (fun x => by
        simp only [cobarNeg, K_neg_zero, List.cons_append, List.nil_append, List.count_append,
          List.count_cons, List.count_nil]
        omega)
    exact p_etrans A E1 (p_etrans A E2 E3)

theorem p_nf {K : FieldData} (A : AugAlg K) :
    ∀ z : Cobar0 K A, ∃ c a, Eqv A z [(c, []), (K.one, [a])]
  | [] => ⟨K.zero, zE A, p_nf_nil A⟩
  | t :: z => by
    obtain ⟨c1, a1, h1⟩ := p_nf_single A t
    obtain ⟨c2, a2, h2⟩ := p_nf A z
    exact ⟨K.add c1 c2, addE A a1 a2,
      p_etrans A (p_eappend A h1 h2) (p_nf_comb A c1 c2 a1 a2)⟩

theorem p_ker {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) (hz : cobarEval A z = A.zero) :
    IsCobarBdry A z := by
  obtain ⟨c, a, h⟩ := p_nf A z
  unfold Eqv at h
  have hs := p_sound A _ h
  rw [p_eval_append, p_eval_neg, hz, A.zero_add] at hs
  have hv : cobarEval A [(c, []), (K.one, [a])] = A.zero := by
    have := congrArg A.neg hs
    rwa [A_neg_neg, A_neg_zero] at this
  simp only [cobarEval, wordProd, A.mul_one, A.one_smul, A_add_zero] at hv
  have hc : c = K.zero := by
    have h2 := congrArg A.aug hv
    rw [A.aug_add, A.aug_smul, A.aug_one, K_mul_one, a.2, K_add_zero, A_aug_zero] at h2
    exact h2
  subst hc
  rw [A_zero_smul, A.zero_add] at hv
  have ha : a = zE A := Subtype.ext hv
  subst ha
  exact IsCobarBdry.sub_cancel h (IsCobarBdry.append (z₁ := [(K.zero, [])])
    (z₂ := [(K.one, [zE A])]) (IsCobarBdry.lin_zero [])
    (IsCobarBdry.lin_zero_elem K.one [] [] (A_aug_zero A)))

theorem p_surj {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    ∃ z : Cobar0 K A, cobarEval A z = x := by
  have hm : A.aug (A.add x (A.smul (K.neg (A.aug x)) A.one)) = K.zero := by
    rw [A.aug_add, A.aug_smul, A.aug_one, K_mul_one, K.add_neg]
  refine ⟨[(A.aug x, []), (K.one, [⟨A.add x (A.smul (K.neg (A.aug x)) A.one), hm⟩])], ?_⟩
  simp only [cobarEval, wordProd, A.mul_one, A.one_smul, A_add_zero, A_neg_smul]
  exact A_cancel_mid A _ _

theorem p_wordProd_mem {K : FieldData} (A : AugAlg K) :
    ∀ w : List (AugElem A), InAugPower A w.length (wordProd A w)
  | [] => InAugPower.zero _
  | a :: w => InAugPower.prod a.2 (p_wordProd_mem A w)

theorem p_filt_fwd {K : FieldData} (A : AugAlg K) (p : Nat) :
    ∀ z : Cobar0 K A, InCobarFilt p z → InAugPower A p (cobarEval A z)
  | [], _ => InAugPower.zero_elem p
  | (c, w) :: z, h => by
    have hw : p ≤ w.length := h (c, w) (by simp)
    have hz : InCobarFilt p z := fun t ht => h t (by simp [ht])
    exact InAugPower.add (InAugPower.smul c (p_mono A _ _ (p_wordProd_mem A w) p hw))
      (p_filt_fwd A p z hz)

theorem p_eval_map_mul {K : FieldData} (A : AugAlg K) (a : AugElem A) :
    ∀ z : Cobar0 K A,
      cobarEval A (z.map (fun t => (t.1, a :: t.2))) = A.mul a.val (cobarEval A z)
  | [] => (A_mul_zero A _).symm
  | (c, w) :: z => by
    simp only [List.map_cons, cobarEval, wordProd, p_eval_map_mul A a z, A.left_distrib,
      A.smul_mul_right]

theorem p_eval_map_smul {K : FieldData} (A : AugAlg K) (s : K.Carrier) :
    ∀ z : Cobar0 K A,
      cobarEval A (z.map (fun t => (K.mul s t.1, t.2))) = A.smul s (cobarEval A z)
  | [] => (A_smul_zero A s).symm
  | (c, w) :: z => by
    simp only [List.map_cons, cobarEval, p_eval_map_smul A s z, A.smul_add, A.mul_smul]

theorem p_filt_bwd {K : FieldData} (A : AugAlg K) (p : Nat) (x : A.Carrier)
    (h : InAugPower A p x) : ∃ z : Cobar0 K A, InCobarFilt p z ∧ cobarEval A z = x := by
  induction h with
  | zero x =>
    obtain ⟨z, hz⟩ := p_surj A x
    exact ⟨z, fun t _ => Nat.zero_le _, hz⟩
  | zero_elem p => exact ⟨[], fun t ht => by simp at ht, rfl⟩
  | @prod p a x ha hx ih =>
    obtain ⟨z, hf, he⟩ := ih
    refine ⟨z.map (fun t => (t.1, (⟨a, ha⟩ : AugElem A) :: t.2)), ?_, ?_⟩
    · intro t ht
      rw [List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      have := hf s hs
      simp only [List.length_cons]
      omega
    · simp only [p_eval_map_mul, he]
  | @add p x y hx hy ihx ihy =>
    obtain ⟨z1, hf1, he1⟩ := ihx
    obtain ⟨z2, hf2, he2⟩ := ihy
    refine ⟨z1 ++ z2, ?_, ?_⟩
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · exact hf1 t ht
      · exact hf2 t ht
    · rw [p_eval_append, he1, he2]
  | @smul p c x hx ih =>
    obtain ⟨z, hf, he⟩ := ih
    refine ⟨z.map (fun t => (K.mul c t.1, t.2)), ?_, ?_⟩
    · intro t ht
      rw [List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact hf s hs
    · rw [p_eval_map_smul, he]

theorem mem_of_eq {K : FieldData} {A : AugAlg K} {n : Nat} {u v : A.Carrier}
    (h : InAugPower A n u) (e : u = v) : InAugPower A n v := e ▸ h

abbrev fF2 : FieldData where
  Carrier := Fin 2
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv := by decide

def w5Sm (c : Fin 2) (x : W5Carrier) : W5Carrier :=
  (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2.1, c * x.2.2.2.2)

def w5One : W5Carrier := (1, 0, 0, 0, 0)

def w5Proj (d : Nat) (x : W5Carrier) : W5Carrier := if d = 0 then w5Sm x.1 w5One else 0

section W5ring
open Fin.CommRing

theorem w5_mul_assoc (x y z : W5Carrier) : w5Mul (w5Mul x y) z = w5Mul x (w5Mul y z) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  obtain ⟨c0, c1, c2, c3, c4⟩ := z
  simp only [w5Mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_one_mul (x : W5Carrier) : w5Mul w5One x = x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [w5Mul, w5One, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_mul_one (x : W5Carrier) : w5Mul x w5One = x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [w5Mul, w5One, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_ldist (x y z : W5Carrier) : w5Mul x (y + z) = w5Mul x y + w5Mul x z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  obtain ⟨c0, c1, c2, c3, c4⟩ := z
  simp only [w5Mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_rdist (x y z : W5Carrier) : w5Mul (x + y) z = w5Mul x z + w5Mul y z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  obtain ⟨c0, c1, c2, c3, c4⟩ := z
  simp only [w5Mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_one_smul (x : W5Carrier) : w5Sm 1 x = x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [w5Sm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_mul_smul (c d : Fin 2) (x : W5Carrier) : w5Sm (c * d) x = w5Sm c (w5Sm d x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [w5Sm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_smul_add (c : Fin 2) (x y : W5Carrier) : w5Sm c (x + y) = w5Sm c x + w5Sm c y := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [w5Sm, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_add_smul (c d : Fin 2) (x : W5Carrier) : w5Sm (c + d) x = w5Sm c x + w5Sm d x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  simp only [w5Sm, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_sml (c : Fin 2) (x y : W5Carrier) : w5Mul (w5Sm c x) y = w5Sm c (w5Mul x y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [w5Mul, w5Sm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w5_smr (c : Fin 2) (x y : W5Carrier) : w5Mul x (w5Sm c y) = w5Sm c (w5Mul x y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  simp only [w5Mul, w5Sm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end W5ring

theorem w5_aug_mul (x y : W5Carrier) : (w5Mul x y).1 = x.1 * y.1 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  rfl

theorem w5_proj_add (d : Nat) (x y : W5Carrier) :
    w5Proj d (x + y) = w5Proj d x + w5Proj d y := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  by_cases hd : d = 0
  · simp [w5Proj, hd, w5Sm, w5One]
  · simp [w5Proj, hd]

theorem w5_proj_smul (d : Nat) (c : Fin 2) (x : W5Carrier) :
    w5Proj d (w5Sm c x) = w5Sm c (w5Proj d x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  by_cases hd : d = 0
  · simp [w5Proj, hd, w5Sm, w5One]
  · simp [w5Proj, hd, w5Sm]
    rfl

theorem w5_vanish (p q : Nat) (x y : W5Carrier) (hx : ∀ d, d < p → w5Proj d x = 0)
    (hy : ∀ d, d < q → w5Proj d y = 0) (d : Nat) (hd : d < p + q) :
    w5Proj d (w5Mul x y) = 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := x
  obtain ⟨b0, b1, b2, b3, b4⟩ := y
  by_cases hd0 : d = 0
  · subst hd0
    have key : a0 * b0 = 0 := by
      by_cases hp : 0 < p
      · have h := hx 0 hp
        simp [w5Proj, w5Sm, w5One] at h
        simp [h]
      · have h := hy 0 (by omega)
        simp [w5Proj, w5Sm, w5One] at h
        simp [h]
    simp [w5Proj, w5Mul, w5Sm, w5One, key]
  · simp [w5Proj, hd0]

def W5 : GradedConnectedAlg fF2 where
  Carrier := W5Carrier
  zero := 0
  one := w5One
  add := fun x y => x + y
  neg := fun x => -x
  mul := w5Mul
  smul := w5Sm
  aug := fun x => x.1
  add_assoc := fun x y z => add_assoc x y z
  zero_add := fun x => zero_add x
  add_comm := fun x y => add_comm x y
  add_neg := fun x => add_neg_cancel x
  mul_assoc := w5_mul_assoc
  one_mul := w5_one_mul
  mul_one := w5_mul_one
  left_distrib := w5_ldist
  right_distrib := w5_rdist
  one_smul := w5_one_smul
  mul_smul := w5_mul_smul
  smul_add := w5_smul_add
  add_smul := w5_add_smul
  smul_mul_left := w5_sml
  smul_mul_right := w5_smr
  aug_one := rfl
  aug_add := fun _ _ => rfl
  aug_mul := w5_aug_mul
  aug_smul := fun _ _ => rfl
  proj := w5Proj
  proj_add := w5_proj_add
  proj_smul := w5_proj_smul
  proj_zero_eq := fun _ => rfl
  proj_mul_vanish := w5_vanish

theorem lz_add (n : Nat) (x y : W5Carrier)
    (hx : (1 ≤ n → x.1 = 0) ∧ (2 ≤ n → x.2.1 = 0 ∧ x.2.2.1 = 0))
    (hy : (1 ≤ n → y.1 = 0) ∧ (2 ≤ n → y.2.1 = 0 ∧ y.2.2.1 = 0)) :
    (1 ≤ n → (x + y).1 = 0) ∧ (2 ≤ n → (x + y).2.1 = 0 ∧ (x + y).2.2.1 = 0) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show x.1 + y.1 = 0
    rw [hx1 h, hy1 h]; rfl
  · obtain ⟨e1, e2⟩ := hx2 h
    obtain ⟨f1, f2⟩ := hy2 h
    refine ⟨?_, ?_⟩
    · show x.2.1 + y.2.1 = 0
      rw [e1, f1]; rfl
    · show x.2.2.1 + y.2.2.1 = 0
      rw [e2, f2]; rfl

theorem lz_smul (n : Nat) (c : Fin 2) (x : W5Carrier)
    (hx : (1 ≤ n → x.1 = 0) ∧ (2 ≤ n → x.2.1 = 0 ∧ x.2.2.1 = 0)) :
    (1 ≤ n → (w5Sm c x).1 = 0) ∧ (2 ≤ n → (w5Sm c x).2.1 = 0 ∧ (w5Sm c x).2.2.1 = 0) := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show c * x.1 = 0
    rw [hx1 h]; exact mul_zero c
  · obtain ⟨e1, e2⟩ := hx2 h
    refine ⟨?_, ?_⟩
    · show c * x.2.1 = 0
      rw [e1]; exact mul_zero c
    · show c * x.2.2.1 = 0
      rw [e2]; exact mul_zero c

theorem lz_mul (p : Nat) (a x : W5Carrier) (ha : a.1 = 0)
    (hx : (1 ≤ p → x.1 = 0) ∧ (2 ≤ p → x.2.1 = 0 ∧ x.2.2.1 = 0)) :
    (1 ≤ p + 1 → (w5Mul a x).1 = 0) ∧
      (2 ≤ p + 1 → (w5Mul a x).2.1 = 0 ∧ (w5Mul a x).2.2.1 = 0) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨hx1, _⟩ := hx
  have ha' : a0 = 0 := ha
  subst ha'
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · simp [w5Mul]
  · have hx0 : x0 = 0 := hx1 (by omega)
    subst hx0
    simp [w5Mul]

abbrev lzP (n : Nat) (z : W5Carrier) : Prop :=
  (1 ≤ n → z.1 = 0) ∧ (2 ≤ n → z.2.1 = 0 ∧ z.2.2.1 = 0)

theorem w5_lz (n : Nat) (z : W5.toAugAlg.Carrier) (h : InAugPower W5.toAugAlg n z) :
    lzP n z := by
  induction h with
  | zero x => exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  | zero_elem p => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | @prod p a x ha hx ih => exact lz_mul p a x ha ih
  | @add p x y hx hy ihx ihy => exact lz_add p x y ihx ihy
  | @smul p c x hx ih => exact lz_smul p c x ih

theorem cardS : (Finset.univ.filter (fun v : W5Carrier => grW5Mul v v = 0)).card = 8 := by
  decide

theorem cardT : (Finset.univ.filter (fun u : W5Carrier => w5Mul u u = 0)).card = 4 := by
  decide

theorem w5_noiso : ¬ ∃ f : W5Carrier → W5Carrier,
    (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ a, f a = y) ∧
    (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)) := by
  rintro ⟨f, hinj, hsurj, hmul⟩
  choose g hg using hsurj
  have z1 : ∀ b : W5Carrier, w5Mul 0 b = 0 := by decide
  have z2 : ∀ a : W5Carrier, grW5Mul a 0 = 0 := by decide
  have hf0 : f 0 = 0 := by
    have h := hmul 0 (g 0)
    rw [z1, hg, z2] at h
    exact h
  have hle := Finset.card_le_card_of_injOn g
    (s := Finset.univ.filter (fun v : W5Carrier => grW5Mul v v = 0))
    (t := Finset.univ.filter (fun u : W5Carrier => w5Mul u u = 0))
    (by
      intro v hv
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq] at hv ⊢
      apply hinj
      rw [hmul, hg, hv, hf0])
    (by
      intro a _ b _ hab
      calc a = f (g a) := (hg a).symm
        _ = f (g b) := by rw [hab]
        _ = b := hg b)
  rw [cardS, cardT] at hle
  omega

end OMA.P232243

open OMA.P232243
open OMA.S_mo_232243

theorem OMA.solution : type_of% @OMA.S_mo_232243.main := by
  refine ⟨fun K A => ⟨p_surj A, fun z => ⟨p_ker A z, p_sound A z⟩,
      fun p x => ⟨?_, p_filt_bwd A p x⟩⟩,
    ⟨fun K A => ⟨fun p x h => p_mono A _ _ h p (Nat.le_succ p),
      fun p q x y hx hy => p_mul_mem A p x hx q y hy, p_gr A⟩,
      fun K G p x h => p_graded G p x h⟩, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact p_filt_fwd A p z hz
  · refine ⟨fF2, rfl, W5, rfl, fun _ _ => rfl, fun _ => rfl,
      ⟨((0, 0, 1, 0, 0) : W5Carrier), rfl, ?_, ?_, ?_, ?_⟩, w5_noiso⟩
    · exact mem_of_eq (InAugPower.prod (A := W5.toAugAlg) (p := 0)
        (a := ((0, 0, 1, 0, 0) : W5Carrier)) (x := W5.one) rfl (InAugPower.zero _)) rfl
    · intro h
      have := (w5_lz 2 _ h).2 (le_refl 2)
      exact absurd this.2 (by decide)
    · exact (by decide : w5Mul ((0, 0, 1, 0, 0) : W5Carrier) (0, 0, 1, 0, 0) ≠ 0)
    · have hy : W5.toAugAlg.aug ((0, 1, 0, 0, 0) : W5Carrier) = fF2.zero := rfl
      exact mem_of_eq (InAugPower.prod hy (InAugPower.prod hy (InAugPower.prod hy
        (InAugPower.zero (A := W5.toAugAlg) W5.one)))) rfl
