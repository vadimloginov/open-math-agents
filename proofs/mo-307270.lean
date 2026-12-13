import OMAStatements.S_mo_307270
import Mathlib

-- Problem: mo-307270
-- Upstream: https://mathoverflow.net/questions/307270
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_307270
open OMA.S_mo_307270
local instance instZero (M : S_mo_307270.ZMod) : Zero M.carrier := ⟨M.zero⟩
local instance instAdd (M : S_mo_307270.ZMod) : Add M.carrier := ⟨M.add⟩
local instance instNeg (M : S_mo_307270.ZMod) : Neg M.carrier := ⟨M.neg⟩
local instance instGroup (M : S_mo_307270.ZMod) : AddCommGroup M.carrier where
  add := M.add
  neg := M.neg
  zero := M.zero
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm _ _).trans (M.zero_add x)
  neg_add_cancel x := (M.add_comm _ _).trans (M.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec


def moduleOf (A : Type) [AddCommGroup A] : S_mo_307270.ZMod where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := fun c x => c • x
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul _

lemma fi0 (x y a b c : IntVec 4) :
    nambuA4 x y (nambuA4 a b c) 0 =
    nambuA4 (nambuA4 x y a) b c 0 + (nambuA4 a (nambuA4 x y b) c 0 +
    nambuA4 a b (nambuA4 x y c) 0) := by
  simp [nambuA4, det3, drop4]
  ring
lemma fi1 (x y a b c : IntVec 4) :
    nambuA4 x y (nambuA4 a b c) 1 =
    nambuA4 (nambuA4 x y a) b c 1 + (nambuA4 a (nambuA4 x y b) c 1 +
    nambuA4 a b (nambuA4 x y c) 1) := by
  simp [nambuA4, det3, drop4]
  ring
lemma fi2 (x y a b c : IntVec 4) :
    nambuA4 x y (nambuA4 a b c) 2 =
    nambuA4 (nambuA4 x y a) b c 2 + (nambuA4 a (nambuA4 x y b) c 2 +
    nambuA4 a b (nambuA4 x y c) 2) := by
  simp [nambuA4, det3, drop4]
  ring
lemma fi3 (x y a b c : IntVec 4) :
    nambuA4 x y (nambuA4 a b c) 3 =
    nambuA4 (nambuA4 x y a) b c 3 + (nambuA4 a (nambuA4 x y b) c 3 +
    nambuA4 a b (nambuA4 x y c) 3) := by
  simp [nambuA4, det3, drop4]
  ring

def four : Nambu3Alg (moduleOf (IntVec 4)) where
  br := nambuA4
  br_add_1 := by
    dsimp only [moduleOf]
    intro x w y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  br_smul_1 := by
    dsimp only [moduleOf]
    intro r x y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  br_skew_12 := by
    dsimp only [moduleOf]
    intro x y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  br_skew_23 := by
    dsimp only [moduleOf]
    intro x y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  fi := by
    dsimp only [moduleOf]
    intro x y a b c
    unfold fiDefect S_mo_307270.ZMod.sub
    dsimp only [moduleOf]
    rw [← sub_eq_add_neg, sub_eq_zero]
    funext i
    fin_cases i
    · exact fi0 .. 
    · exact fi1 ..
    · exact fi2 ..
    · exact fi3 ..

def stringLie : StrongHomotopyLie2Alg (moduleOf (IntVec 3)) (moduleOf Int) where
  d := ⟨fun _ => (0 : IntVec 3), by intros; rfl, by dsimp [moduleOf]; simp⟩
  l2 := cross3
  l3 := det3
  l2_add_1 := by
    dsimp only [moduleOf]
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  l2_smul_1 := by
    dsimp only [moduleOf]
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  l2_skew := by
    dsimp only [moduleOf]
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  l3_add_1 := by simp [moduleOf, det3]; intros; ring
  l3_smul_1 := by simp [moduleOf, det3]; intros; ring
  l3_skew_12 := by simp [moduleOf, det3]; intros; ring
  l3_skew_23 := by simp [moduleOf, det3]; intros; ring
  hjac := by
    dsimp only [moduleOf]
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  l_infty_4 := by
    dsimp only [moduleOf]
    intros
    simp [det3, cross3]
    ring

def form (x y z : IntVec 5) : Int :=
  let p : IntVec 5 → IntVec 3 := fun v => ![v 0, v 1, v 2]
  let q : IntVec 5 → IntVec 3 := fun v => ![v 0, v 3, v 4]
  det3 (p x) (p y) (p z) + det3 (q x) (q y) (q z)

def weak : HomotopyNambu3Alg (moduleOf (IntVec 5)) (moduleOf Int) where
  d := ⟨fun t _ => t, by intros; rfl, by intros; rfl⟩
  l3 := fun x y z _ => form x y z
  l5 := fun x y a b c =>
    form x y (fun _ => form a b c) + -(form (fun _ => form x y a) b c +
      (form a (fun _ => form x y b) c + form a b (fun _ => form x y c)))
  l3_add_1 := by
    dsimp only [moduleOf]
    intros
    funext i
    simp [form, det3]
    ring
  l3_smul_1 := by
    dsimp only [moduleOf]
    intros
    funext i
    simp [form, det3]
    ring
  l3_skew_12 := by
    dsimp only [moduleOf]
    intros
    funext i
    simp [form, det3]
    ring
  l3_skew_23 := by
    dsimp only [moduleOf]
    intros
    funext i
    simp [form, det3]
    ring
  hfi := by intros; rfl

variable {M V : S_mo_307270.ZMod}

lemma addE (A : S_mo_307270.ZMod) (x y : A.carrier) : A.add x y = x + y := rfl
lemma negE (A : S_mo_307270.ZMod) (x : A.carrier) : A.neg x = -x := rfl
lemma zeroE (A : S_mo_307270.ZMod) : A.zero = 0 := rfl

lemma mapNeg (d : ZLinMap V M) (x : V.carrier) : d.toFun (-x) = -d.toFun x := by
  have h : ∀ a b, d.toFun (a + b) = d.toFun a + d.toFun b := d.map_add
  have hz := h 0 0
  simp at hz
  exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz])

lemma strict (N : Nambu3Alg M) (x y a b c : M.carrier) :
    N.br x y (N.br a b c) = N.br (N.br x y a) b c +
      (N.br a (N.br x y b) c + N.br a b (N.br x y c)) := by
  have h := N.fi x y a b c
  simp only [fiDefect, S_mo_307270.ZMod.sub, addE, negE, zeroE, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

lemma perturb (N : Nambu3Alg M) (d : ZLinMap V M)
    (η : M.carrier → M.carrier → M.carrier → V.carrier)
    (hc : ∀ x y u, N.br x y (d.toFun u) = M.zero)
    (ha : ∀ x w y z, η (M.add x w) y z = V.add (η x y z) (η w y z))
    (hs : ∀ r x y z, η (M.smul r x) y z = V.smul r (η x y z))
    (hp : ∀ x y z, η y x z = V.neg (η x y z))
    (hq : ∀ x y z, η x z y = V.neg (η x y z)) :
    ∃ H : HomotopyNambu3Alg M V, H.d = d ∧
      ∀ x y z, H.l3 x y z = M.add (N.br x y z) (d.toFun (η x y z)) := by
  let f := fun x y z => M.add (N.br x y z) (d.toFun (η x y z))
  have p := N.br_skew_12
  have q := N.br_skew_23
  simp only [negE] at p q
  have fst : ∀ u v w y z, N.br (f u v w) y z = N.br (N.br u v w) y z := by
    intro u v w y z
    unfold f
    rw [N.br_add_1, p y (d.toFun _), q y z (d.toFun _), hc, zeroE, neg_zero,
      neg_zero, addE, add_zero]
  have snd : ∀ x u v w z, N.br x (f u v w) z = N.br x (N.br u v w) z := by
    intro x u v w z
    rw [p (f _ _ _) x, fst, p x, neg_neg]
  have thd : ∀ x y u v w, N.br x y (f u v w) = N.br x y (N.br u v w) := by
    intro x y u v w
    rw [q x (f _ _ _) y, snd, q x y, neg_neg]
  refine ⟨⟨d, f, fun x y a b c => η x y (f a b c) +
    -(η (f x y a) b c + (η a (f x y b) c + η a b (f x y c))), ?_, ?_, ?_, ?_, ?_⟩,
    rfl, fun _ _ _ => rfl⟩
  · intros
    unfold f
    rw [ha, N.br_add_1, d.map_add]
    simp only [addE]
    abel
  · intros
    unfold f
    rw [hs, N.br_smul_1, d.map_smul, M.smul_add]
  · intro x y z
    unfold f
    rw [hp x y, p x y, negE, mapNeg, negE, addE, addE]
    abel
  · intro x y z
    unfold f
    rw [hq x y z, q x y z, negE, mapNeg, negE, addE, addE]
    abel
  · intro x y a b c
    have dm : ∀ u v, d.toFun (u + v) = d.toFun u + d.toFun v := d.map_add
    have fe : ∀ u v w, f u v w = N.br u v w + d.toFun (η u v w) := fun _ _ _ => rfl
    unfold fiDefect S_mo_307270.ZMod.sub
    rw [fe x y, fe (f x y a), fe a (f x y b), fe a b (f x y c), fst, snd, thd, thd, strict]
    simp only [dm, mapNeg, addE, negE]
    abel

lemma commutator (N : Nambu3Alg M) (x y a b z : M.carrier) :
    M.sub (N.br x y (N.br a b z)) (N.br a b (N.br x y z)) =
      M.add (N.br (N.br x y a) b z) (N.br a (N.br x y b) z) := by
  rw [strict]
  simp only [S_mo_307270.ZMod.sub, addE, negE]
  abel

end OMA.Aux_mo_307270

open OMA.Aux_mo_307270 OMA.S_mo_307270

theorem OMA.solution : type_of% @OMA.S_mo_307270.main := by
  refine ⟨fun _ N => commutator N, ?_, fun _ N _ => perturb N, ?_, ?_⟩
  · refine ⟨_, four, fun x => x, fun _ _ h => h, fun v => ⟨v, rfl⟩,
      fun _ _ _ => rfl, ?_⟩
    intro h
    have e : (-1 : Int) = 0 := congrFun h 3
    contradiction
  · refine ⟨_, _, weak, fun _ _ h => congrFun h (0 : Fin 5), ⟨stdBasis (0 : Fin 5), ?_⟩,
      stdBasis (0 : Fin 5), stdBasis (1 : Fin 5), stdBasis (2 : Fin 5),
      stdBasis (3 : Fin 5), stdBasis (4 : Fin 5), ?_⟩
    · intro u h
      have e : (1 : Int) = 0 := (congrFun h 0).symm.trans (congrFun h 1)
      contradiction
    · intro h
      have e : (-1 : Int) = 0 := congrFun h (0 : Fin 5)
      contradiction
  · exact ⟨_, _, stringLie, fun x => x, fun x => x, fun _ _ h => h,
      fun v => ⟨v, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
