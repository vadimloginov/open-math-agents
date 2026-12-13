import OMAStatements.S_mo_295876
import Mathlib

-- Problem: mo-295876
-- Upstream: https://mathoverflow.net/questions/295876
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.M295876

open OMA.S_mo_295876

section

variable {A : Type} (R : RingData A)

theorem m95_add_zero (a : A) : R.add a R.zero = a := by
  rw [R.add_comm a R.zero]
  exact R.zero_add a

theorem m95_neg_add_self (a : A) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm (R.neg a) a]
  exact R.add_neg a

theorem m95_add4 (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d,
    ← R.add_assoc a c (R.add b d)]

theorem m95_add_left_cancel {a b c : A} (h : R.add a b = R.add a c) : b = c := by
  calc b = R.add (R.add (R.neg a) a) b := by rw [m95_neg_add_self R a, R.zero_add b]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = c := by rw [m95_neg_add_self R a, R.zero_add c]

theorem m95_neg_unique (x y : A) (h : R.add x y = R.zero) : R.neg x = y := by
  calc R.neg x = R.add (R.neg x) R.zero := (m95_add_zero R _).symm
    _ = R.add (R.neg x) (R.add x y) := by rw [h]
    _ = R.add (R.add (R.neg x) x) y := (R.add_assoc _ _ _).symm
    _ = y := by rw [m95_neg_add_self R x, R.zero_add y]

theorem m95_neg_add (a b : A) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply m95_neg_unique R
  rw [m95_add4 R a b (R.neg a) (R.neg b), R.add_neg a, R.add_neg b, R.zero_add R.zero]

theorem m95_subsub (a b c d : A) :
    R.add (R.add a b) (R.neg (R.add c d)) = R.add (R.add a (R.neg c)) (R.add b (R.neg d)) := by
  rw [m95_neg_add R c d, m95_add4 R a b (R.neg c) (R.neg d)]

theorem m95_mul_zero (a : A) : R.mul a R.zero = R.zero := by
  apply m95_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib a R.zero R.zero, R.zero_add R.zero, m95_add_zero R (R.mul a R.zero)]

theorem m95_zero_mul (a : A) : R.mul R.zero a = R.zero := by
  apply m95_add_left_cancel R (a := R.mul R.zero a)
  rw [← R.right_distrib R.zero R.zero a, R.zero_add R.zero, m95_add_zero R (R.mul R.zero a)]

theorem m95_sumdiff_list {B : Type} (P : A → Prop) (hz : P R.zero)
    (hadd : ∀ x y, P x → P y → P (R.add x y)) (f g : B → A)
    (hfg : ∀ p, P (R.add (f p) (R.neg (g p)))) (l : List B) :
    P (R.add (listSum R (l.map f)) (R.neg (listSum R (l.map g)))) := by
  induction l with
  | nil =>
    show P (R.add R.zero (R.neg R.zero))
    rw [R.add_neg R.zero]
    exact hz
  | cons p l ih =>
    show P (R.add (R.add (f p) (listSum R (l.map f)))
      (R.neg (R.add (g p) (listSum R (l.map g)))))
    rw [m95_subsub R]
    exact hadd _ _ (hfg p) ih

theorem m95_sumdiff_fin (P : A → Prop) (hz : P R.zero)
    (hadd : ∀ x y, P x → P y → P (R.add x y)) :
    ∀ (n : Nat) (f g : Fin n → A), (∀ i, P (R.add (f i) (R.neg (g i)))) →
      P (R.add (finSum R f) (R.neg (finSum R g))) := by
  intro n
  induction n with
  | zero =>
    intro f g _
    show P (R.add R.zero (R.neg R.zero))
    rw [R.add_neg R.zero]
    exact hz
  | succ n ih =>
    intro f g hfg
    show P (R.add (R.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum R (fun i : Fin n => f i.succ)))
      (R.neg (R.add (g ⟨0, Nat.zero_lt_succ _⟩) (finSum R (fun i : Fin n => g i.succ)))))
    rw [m95_subsub R]
    exact hadd _ _ (hfg ⟨0, Nat.zero_lt_succ _⟩)
      (ih (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ) (fun i => hfg i.succ))

theorem m95_finSum_add : ∀ (n : Nat) (f g : Fin n → A),
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  intro n
  induction n with
  | zero =>
    intro f g
    show R.zero = R.add R.zero R.zero
    rw [R.zero_add R.zero]
  | succ n ih =>
    intro f g
    show R.add (R.add (f ⟨0, Nat.zero_lt_succ _⟩) (g ⟨0, Nat.zero_lt_succ _⟩))
        (finSum R (fun i : Fin n => R.add (f i.succ) (g i.succ))) =
      R.add (R.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum R (fun i : Fin n => f i.succ)))
        (R.add (g ⟨0, Nat.zero_lt_succ _⟩) (finSum R (fun i : Fin n => g i.succ)))
    rw [ih (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ), m95_add4 R]

theorem m95_finSum_zero : ∀ (n : Nat), finSum R (fun _ : Fin n => R.zero) = R.zero := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show R.add R.zero (finSum R (fun _ : Fin n => R.zero)) = R.zero
    rw [ih, R.zero_add R.zero]

theorem m95_finSum_comm : ∀ (n m : Nat) (h : Fin n → Fin m → A),
    finSum R (fun i => finSum R (fun j => h i j)) =
      finSum R (fun j => finSum R (fun i => h i j)) := by
  intro n
  induction n with
  | zero =>
    intro m h
    exact (m95_finSum_zero R m).symm
  | succ n ih =>
    intro m h
    show R.add (finSum R (fun j => h ⟨0, Nat.zero_lt_succ _⟩ j))
        (finSum R (fun i : Fin n => finSum R (fun j => h i.succ j))) =
      finSum R (fun j => R.add (h ⟨0, Nat.zero_lt_succ _⟩ j)
        (finSum R (fun i : Fin n => h i.succ j)))
    rw [ih m (fun i j => h i.succ j), m95_finSum_add R m]

theorem m95_mul_listSum {B : Type} (c : A) (f : B → A) (l : List B) :
    R.mul c (listSum R (l.map f)) = listSum R (l.map (fun p => R.mul c (f p))) := by
  induction l with
  | nil => exact m95_mul_zero R c
  | cons p l ih =>
    show R.mul c (R.add (f p) (listSum R (l.map f))) =
      R.add (R.mul c (f p)) (listSum R (l.map (fun p => R.mul c (f p))))
    rw [R.left_distrib, ih]

theorem m95_listSum_mul {B : Type} (c : A) (f : B → A) (l : List B) :
    R.mul (listSum R (l.map f)) c = listSum R (l.map (fun p => R.mul (f p) c)) := by
  induction l with
  | nil => exact m95_zero_mul R c
  | cons p l ih =>
    show R.mul (R.add (f p) (listSum R (l.map f))) c =
      R.add (R.mul (f p) c) (listSum R (l.map (fun p => R.mul (f p) c)))
    rw [R.right_distrib, ih]

theorem m95_listSum_congr {B : Type} (l : List B) {f g : B → A} (h : ∀ p, f p = g p) :
    listSum R (l.map f) = listSum R (l.map g) :=
  congrArg (fun k => listSum R (l.map k)) (funext h)

end

theorem m95_part1 : ∀ {A : Type} (R : RingData A),
    (∀ {n m : Nat} (U : Fin n → Fin m → A) (V : Fin m → Fin n → A),
      CommEq R (matTrace R (matMul R U V)) (matTrace R (matMul R V U))) ∧
    (∀ a : A, matTrace R (rankOneMat a) = a) := by
  intro A R
  refine ⟨?_, ?_⟩
  · intro n m U V
    show InCommSubspace R (R.add (finSum R (fun i => finSum R (fun j => R.mul (U i j) (V j i))))
      (R.neg (finSum R (fun j => finSum R (fun i => R.mul (V j i) (U i j))))))
    rw [← m95_finSum_comm R n m (fun i j => R.mul (V j i) (U i j))]
    exact m95_sumdiff_fin R (InCommSubspace R) InCommSubspace.zero
      (fun _ _ => InCommSubspace.add) n
      (fun i => finSum R (fun j => R.mul (U i j) (V j i)))
      (fun i => finSum R (fun j => R.mul (V j i) (U i j)))
      (fun i => m95_sumdiff_fin R (InCommSubspace R) InCommSubspace.zero
        (fun _ _ => InCommSubspace.add) m
        (fun j => R.mul (U i j) (V j i)) (fun j => R.mul (V j i) (U i j))
        (fun j => InCommSubspace.comm (U i j) (V j i)))
  · intro a
    show R.add a R.zero = a
    exact m95_add_zero R a

theorem m95_part2 : ∀ {K A : Type} (alg : AugAlg K A),
    TrivialModSplitProj alg ↔ ∃ t : A, IsNormalizedIntegral alg t := by
  intro K A alg
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨s alg.Kring.one, fun a => ?_, h3 _⟩
    rw [h2, alg.Kring.mul_one, h1 (alg.eps a)]
  · rintro ⟨t, ht1, ht2⟩
    refine ⟨fun c => alg.smul c t, fun c => ?_, fun a c => ?_, fun c => ?_⟩
    · show alg.smul c t = alg.smul c (alg.smul alg.Kring.one t)
      rw [alg.smul_one]
    · show alg.Aring.mul a (alg.smul c t) = alg.smul (alg.Kring.mul (alg.eps a) c) t
      rw [alg.smul_mul_right, ht1, ← alg.smul_smul, alg.Kring_comm]
    · show alg.eps (alg.smul c t) = c
      rw [alg.eps_smul, ht2, alg.Kring.mul_one]

theorem m95_part3 : ∀ {K A : Type} (H : HopfAlg K A),
    (∀ a x : A,
      InCommSubspace H.Aring (H.Aring.add (hopfAd H a x) (H.Aring.neg (H.smul (H.eps a) x)))) ∧
    (∀ a x : A,
      InAdCoinv H (H.Aring.add (H.Aring.mul a x) (H.Aring.neg (H.Aring.mul x a)))) := by
  intro K A H
  refine ⟨fun a x => ?_, fun a x => ?_⟩
  · have e : H.smul (H.eps a) x =
        listSum H.Aring ((H.delta a).map fun p => H.Aring.mul (H.Aring.mul x (H.S p.1)) p.2) := by
      calc H.smul (H.eps a) x = H.smul (H.eps a) (H.Aring.mul x H.Aring.one) := by
            rw [H.Aring.mul_one x]
        _ = H.Aring.mul x (H.smul (H.eps a) H.Aring.one) := (H.smul_mul_right _ _ _).symm
        _ = H.Aring.mul x
              (listSum H.Aring ((H.delta a).map fun p => H.Aring.mul (H.S p.1) p.2)) := by
            rw [H.antipode_left a]
        _ = listSum H.Aring ((H.delta a).map fun p =>
              H.Aring.mul x (H.Aring.mul (H.S p.1) p.2)) :=
            m95_mul_listSum H.Aring x _ _
        _ = listSum H.Aring ((H.delta a).map fun p =>
              H.Aring.mul (H.Aring.mul x (H.S p.1)) p.2) :=
            m95_listSum_congr H.Aring _ (fun p => by exact (H.Aring.mul_assoc _ _ _).symm)
    rw [e]
    exact m95_sumdiff_list H.Aring (InCommSubspace H.Aring) InCommSubspace.zero
      (fun _ _ => InCommSubspace.add)
      (fun p => H.Aring.mul p.2 (H.Aring.mul x (H.S p.1)))
      (fun p => H.Aring.mul (H.Aring.mul x (H.S p.1)) p.2)
      (fun p => InCommSubspace.comm p.2 (H.Aring.mul x (H.S p.1))) (H.delta a)
  · have e2 : H.Aring.mul x a =
        listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.2) (H.Aring.mul x p.1)) := by
      calc H.Aring.mul x a
          = H.Aring.mul x (listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.2) p.1)) := by
            rw [H.counit_right a]
        _ = listSum H.Aring ((H.delta a).map fun p => H.Aring.mul x (H.smul (H.eps p.2) p.1)) :=
            m95_mul_listSum H.Aring x _ _
        _ = listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.2) (H.Aring.mul x p.1)) :=
            m95_listSum_congr H.Aring _ (fun p => by exact H.smul_mul_right _ _ _)
    have hc := H.coassoc_trilin
      (fun u v w => H.Aring.mul w (H.Aring.mul (H.Aring.mul x u) (H.S v)))
      (by
        intro u1 u2 v w
        show H.Aring.mul w (H.Aring.mul (H.Aring.mul x (H.Aring.add u1 u2)) (H.S v)) =
          H.Aring.add (H.Aring.mul w (H.Aring.mul (H.Aring.mul x u1) (H.S v)))
            (H.Aring.mul w (H.Aring.mul (H.Aring.mul x u2) (H.S v)))
        rw [H.Aring.left_distrib x u1 u2, H.Aring.right_distrib, H.Aring.left_distrib w])
      (by
        intro u v1 v2 w
        show H.Aring.mul w (H.Aring.mul (H.Aring.mul x u) (H.S (H.Aring.add v1 v2))) =
          H.Aring.add (H.Aring.mul w (H.Aring.mul (H.Aring.mul x u) (H.S v1)))
            (H.Aring.mul w (H.Aring.mul (H.Aring.mul x u) (H.S v2)))
        rw [H.S_add, H.Aring.left_distrib (H.Aring.mul x u), H.Aring.left_distrib w])
      (by
        intro u v w1 w2
        show H.Aring.mul (H.Aring.add w1 w2) (H.Aring.mul (H.Aring.mul x u) (H.S v)) =
          H.Aring.add (H.Aring.mul w1 (H.Aring.mul (H.Aring.mul x u) (H.S v)))
            (H.Aring.mul w2 (H.Aring.mul (H.Aring.mul x u) (H.S v)))
        rw [H.Aring.right_distrib])
      a
    have inner : ∀ p : A × A,
        listSum H.Aring ((H.delta p.1).map fun q =>
          H.Aring.mul p.2 (H.Aring.mul (H.Aring.mul x q.1) (H.S q.2))) =
        H.Aring.mul (H.smul (H.eps p.1) p.2) x := by
      intro p
      calc listSum H.Aring ((H.delta p.1).map fun q =>
            H.Aring.mul p.2 (H.Aring.mul (H.Aring.mul x q.1) (H.S q.2)))
          = listSum H.Aring ((H.delta p.1).map fun q =>
            H.Aring.mul p.2 (H.Aring.mul x (H.Aring.mul q.1 (H.S q.2)))) :=
            m95_listSum_congr H.Aring _ (fun q => by rw [H.Aring.mul_assoc x q.1 (H.S q.2)])
        _ = H.Aring.mul p.2 (listSum H.Aring ((H.delta p.1).map fun q =>
            H.Aring.mul x (H.Aring.mul q.1 (H.S q.2)))) :=
            (m95_mul_listSum H.Aring p.2 _ _).symm
        _ = H.Aring.mul p.2 (H.Aring.mul x (listSum H.Aring ((H.delta p.1).map fun q =>
            H.Aring.mul q.1 (H.S q.2)))) :=
            congrArg (H.Aring.mul p.2) (m95_mul_listSum H.Aring x _ _).symm
        _ = H.Aring.mul p.2 (H.Aring.mul x (H.smul (H.eps p.1) H.Aring.one)) := by
            rw [H.antipode_right p.1]
        _ = H.Aring.mul p.2 (H.smul (H.eps p.1) x) := by
            rw [H.smul_mul_right (H.eps p.1) x H.Aring.one, H.Aring.mul_one x]
        _ = H.smul (H.eps p.1) (H.Aring.mul p.2 x) := H.smul_mul_right _ _ _
        _ = H.Aring.mul (H.smul (H.eps p.1) p.2) x := (H.smul_mul_left _ _ _).symm
    have e1 : H.Aring.mul a x =
        listSum H.Aring ((H.delta a).map fun p => hopfAd H p.2 (H.Aring.mul x p.1)) := by
      refine Eq.trans ?_ hc.symm
      calc H.Aring.mul a x
          = H.Aring.mul (listSum H.Aring ((H.delta a).map fun p => H.smul (H.eps p.1) p.2)) x := by
            rw [H.counit_left a]
        _ = listSum H.Aring ((H.delta a).map fun p => H.Aring.mul (H.smul (H.eps p.1) p.2) x) :=
            m95_listSum_mul H.Aring x _ _
        _ = listSum H.Aring ((H.delta a).map fun p => listSum H.Aring ((H.delta p.1).map fun q =>
              H.Aring.mul p.2 (H.Aring.mul (H.Aring.mul x q.1) (H.S q.2)))) :=
            m95_listSum_congr H.Aring _ (fun p => by exact (inner p).symm)
    rw [e1, e2]
    exact m95_sumdiff_list H.Aring (InAdCoinv H) InAdCoinv.zero (fun _ _ => InAdCoinv.add)
      (fun p => hopfAd H p.2 (H.Aring.mul x p.1))
      (fun p => H.smul (H.eps p.2) (H.Aring.mul x p.1))
      (fun p => InAdCoinv.gen p.2 (H.Aring.mul x p.1)) (H.delta a)

theorem m95_part4 : TrivialModSplitProj f3Z2Alg ∧ ¬ TrivialModSplitProj f2DualAlg := by
  refine ⟨(m95_part2 f3Z2Alg).mpr ⟨⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨a0, a1⟩
    revert a0 a1
    decide
  · decide
  · intro h
    obtain ⟨⟨t0, t1⟩, ht1, ht2⟩ := (m95_part2 f2DualAlg).mp h
    have h3 := ht1 ⟨false, true⟩
    revert h3 ht2
    cases t0 <;> cases t1 <;> decide

end OMA.M295876

theorem OMA.solution : type_of% @OMA.S_mo_295876.main :=
  ⟨OMA.M295876.m95_part1, OMA.M295876.m95_part2, OMA.M295876.m95_part3,
    OMA.M295876.m95_part4⟩
