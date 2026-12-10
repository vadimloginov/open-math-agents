import OMAStatements.S_mo_473188
import Mathlib

-- Problem: mo-473188
-- Upstream: https://mathoverflow.net/questions/473188
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_473188
open OMA.S_mo_473188

theorem map_zero_mod {R : RingStruct} {M N : LeftMod R} (f : ModHom R M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = f.toFun M.zero := by
    rw [← f.map_add, M.add_zero]
  calc
    f.toFun M.zero = N.add N.zero (f.toFun M.zero) := (N.zero_add _).symm
    _ = N.add (N.add (N.neg (f.toFun M.zero)) (f.toFun M.zero)) (f.toFun M.zero) := by
      rw [N.add_left_neg]
    _ = N.add (N.neg (f.toFun M.zero)) (N.add (f.toFun M.zero) (f.toFun M.zero)) :=
      N.add_assoc _ _ _
    _ = N.zero := by rw [h, N.add_left_neg]

theorem sum_map {R : RingStruct} {M N : LeftMod R} (f : ModHom R M N)
    (n : Nat) (v : Fin n → M.Carrier) :
    f.toFun (modFinSum R M n v) = modFinSum R N n (fun i => f.toFun (v i)) := by
  induction n with
  | zero => exact map_zero_mod f
  | succ n ih =>
    simp only [modFinSum, f.map_add, ih]

theorem sum_reg (R : RingStruct) (n : Nat) (v : Fin n → R.Carrier) :
    modFinSum R (regLeftMod R) n v = ringFinSum R n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (modFinSum R (regLeftMod R) n _) _ = R.add (ringFinSum R n _) _
    rw [ih]

theorem sum_zero (R : RingStruct) (n : Nat) :
    ringFinSum R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ringFinSum, ih, R.add_zero]

theorem sum_add (R : RingStruct) (n : Nat) (u v : Fin n → R.Carrier) :
    ringFinSum R n (fun i => R.add (u i) (v i)) =
      R.add (ringFinSum R n u) (ringFinSum R n v) := by
  induction n with
  | zero => exact (R.add_zero _).symm
  | succ n ih =>
    simp only [ringFinSum, ih]
    rw [R.add_assoc, R.add_assoc, ← R.add_assoc (ringFinSum R n (fun i => v i.castSucc)),
      R.add_comm (ringFinSum R n (fun i => v i.castSucc)), R.add_assoc]

theorem sum_swap (R : RingStruct) (n m : Nat) (u : Fin n → Fin m → R.Carrier) :
    ringFinSum R n (fun i => ringFinSum R m (u i)) =
      ringFinSum R m (fun j => ringFinSum R n (fun i => u i j)) := by
  induction n with
  | zero => exact (sum_zero R m).symm
  | succ n ih =>
    simp only [ringFinSum, ih, sum_add]

theorem sum_rel (R : RingStruct) (n : Nat) (u v : Fin n → R.Carrier)
    (h : ∀ i, HH0Rel R (u i) (v i)) :
    HH0Rel R (ringFinSum R n u) (ringFinSum R n v) := by
  induction n with
  | zero => exact HH0Rel.refl _
  | succ n ih => exact HH0Rel.add_congr (ih _ _ (fun i => h i.castSucc)) (h (Fin.last n))

theorem expand (R : RingStruct) (M N : LeftMod R) (B : DualBasis R M)
    (f : ModHom R M N) (c : ModHom R N (regLeftMod R)) (x : M.Carrier) :
    c.toFun (f.toFun x) = ringFinSum R B.rank
      (fun i => R.mul ((B.coord i).toFun x) (c.toFun (f.toFun (B.basis i)))) := by
  calc
    c.toFun (f.toFun x) = c.toFun (f.toFun (modFinSum R M B.rank
      (fun i => M.smul ((B.coord i).toFun x) (B.basis i)))) :=
      congrArg (fun y => c.toFun (f.toFun y)) (B.recon x).symm
    _ = _ := ?_
  rw [sum_map, sum_map]
  refine (sum_reg R B.rank _).trans ?_
  apply congrArg (ringFinSum R B.rank)
  funext i
  exact (congrArg c.toFun (f.map_smul ((B.coord i).toFun x) (B.basis i))).trans
    (c.map_smul ((B.coord i).toFun x) (f.toFun (B.basis i)))

theorem cyclic (R : RingStruct) (M N : LeftMod R)
    (BM : DualBasis R M) (BN : DualBasis R N)
    (f : ModHom R M N) (g : ModHom R N M) :
    hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f) := by
  unfold hsTrace hh0Mk
  apply Quot.sound
  change HH0Rel R (ringFinSum R BN.rank (fun i => (BN.coord i).toFun (f.toFun (g.toFun (BN.basis i)))))
    (ringFinSum R BM.rank (fun j => (BM.coord j).toFun (g.toFun (f.toFun (BM.basis j)))))
  have h₁ := fun i : Fin BN.rank => expand R M N BM f (BN.coord i) (g.toFun (BN.basis i))
  have h₂ := fun j : Fin BM.rank => expand R N M BN g (BM.coord j) (f.toFun (BM.basis j))
  rw [funext h₁, funext h₂]
  rw [sum_swap R BN.rank BM.rank]
  apply sum_rel
  intro j
  apply sum_rel
  intro i
  exact HH0Rel.comm _ _

theorem additive (R : RingStruct) (M : LeftMod R) (B B' : DualBasis R M)
    (f g : ModHom R M M) :
    hsTrace R M B (modHomZero R M M) = hh0Zero R ∧
      hsTrace R M B (modHomAdd R f g) =
        hh0Add R (hsTrace R M B f) (hsTrace R M B g) ∧
      hsTrace R M B f = hsTrace R M B' f := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hsTrace hh0Zero
    change hh0Mk R (ringFinSum R B.rank (fun i => (B.coord i).toFun M.zero)) = hh0Mk R R.zero
    simp only [map_zero_mod, regLeftMod, sum_zero]
  · unfold hsTrace
    change hh0Mk R (ringFinSum R B.rank (fun i =>
      (B.coord i).toFun (M.add (f.toFun (B.basis i)) (g.toFun (B.basis i))))) =
      hh0Mk R (R.add (ringFinSum R B.rank (fun i => (B.coord i).toFun (f.toFun (B.basis i))))
        (ringFinSum R B.rank (fun i => (B.coord i).toFun (g.toFun (B.basis i)))))
    simp only [ModHom.map_add, regLeftMod, sum_add]
  · exact cyclic R M M B' B f (modHomId R M)


theorem vanish (A B : CochainComplex) (φ : CochainMap A B)
    (ha : SupportedNonNeg A) (hb : SupportedNonPos B) (n : Int) (hn : n ≠ 0)
    (c : Cohom A n) : cohomMap φ n c = cohomZero B n := by
  rcases Int.lt_trichotomy n 0 with h | h | h
  · rw [ha n h c]
    change Quot.mk (CoboundaryRel B n)
      ⟨(φ.f n).toFun (A.obj n).zero, _⟩ = cohomZero B n
    unfold cohomZero
    apply congrArg (Quot.mk (CoboundaryRel B n))
    apply Subtype.ext
    exact (φ.f n).map_zero
  · exact (hn h).elim
  · exact hb n h _

def diagonal (x : mat2Ring.Carrier) : Int := x.a + x.d

theorem diagonal_rel {x y : mat2Ring.Carrier} (h : HH0Rel mat2Ring x y) :
    diagonal x = diagonal y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ =>
    simp only [diagonal, mat2Ring] at *
    omega
  | comm a b =>
    change a.a * b.a + a.b * b.c + (a.c * b.b + a.d * b.d) =
      b.a * a.a + b.b * a.c + (b.c * a.b + b.d * a.d)
    simp only [Int.add_assoc, Int.add_left_comm, Int.mul_comm]

def diagonalQuot : HH0 mat2Ring → Int := Quot.lift diagonal (fun _ _ => diagonal_rel)

theorem matrix_witness :
    (∃ x y : mat2Ring.Carrier, mat2Ring.mul x y ≠ mat2Ring.mul y x) ∧
      hsTrace mat2Ring (regLeftMod mat2Ring) mat2RegDualBasis
        (modHomId mat2Ring (regLeftMod mat2Ring)) ≠ hh0Zero mat2Ring := by
  constructor
  · refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩
    intro h
    have hh := congrArg Mat2.a h
    change (1 : Int) = 0 at hh
    omega
  · intro h
    have hh := congrArg diagonalQuot h
    change (2 : Int) = 0 at hh
    omega

theorem zero_cast (C : CochainComplex) (m n : Int) (h : m = n) :
    h ▸ (C.obj m).zero = (C.obj n).zero := by
  cases h
  rfl

theorem single_rel (k n : Int) (x y : Cocycle (singleDegComplex k) n)
    (h : CoboundaryRel (singleDegComplex k) n x y) : x.1 = y.1 := by
  obtain ⟨w, hw⟩ := h
  change (Int.sub_add_cancel n 1) ▸ ((singleDegComplex k).obj (n - 1 + 1)).zero =
    ((singleDegComplex k).obj n).add x.1 (((singleDegComplex k).obj n).neg y.1) at hw
  rw [zero_cast] at hw
  let A := (singleDegComplex k).obj n
  change A.zero = A.add x.1 (A.neg y.1) at hw
  calc
    x.1 = A.add x.1 A.zero := (A.add_zero _).symm
    _ = A.add x.1 (A.add (A.neg y.1) y.1) := by rw [A.add_left_neg]
    _ = A.add (A.add x.1 (A.neg y.1)) y.1 := (A.add_assoc _ _ _).symm
    _ = y.1 := by rw [← hw, A.zero_add]

def singleValue (k n : Int) : Cohom (singleDegComplex k) n → ((singleDegComplex k).obj n).Carrier :=
  Quot.lift (fun x => x.1) (single_rel k n)

theorem single_trivial (k n : Int) (h : n ≠ k) :
    CohomVanishesAt (singleDegComplex k) n := by
  have aux : ∀ x : ((singleDegComplex k).obj n).Carrier, x = ((singleDegComplex k).obj n).zero := by
    change ∀ x : (if n = k then intAbGroup else zeroAbGroup).Carrier,
      x = (if n = k then intAbGroup else zeroAbGroup).zero
    rw [if_neg h]
    intro x
    cases x
    rfl
  intro c
  refine Quot.inductionOn c ?_
  intro x
  unfold cohomZero
  apply congrArg (Quot.mk (CoboundaryRel (singleDegComplex k) n))
  apply Subtype.ext
  exact aux x.1

theorem single_witness (k : Int) :
    ∃ c : Cohom (singleDegComplex k) k,
      cohomMap (idCochainMap (singleDegComplex k)) k c ≠ cohomZero (singleDegComplex k) k := by
  have h : ∃ x : ((singleDegComplex k).obj k).Carrier, x ≠ ((singleDegComplex k).obj k).zero := by
    change ∃ x : (if k = k then intAbGroup else zeroAbGroup).Carrier,
      x ≠ (if k = k then intAbGroup else zeroAbGroup).zero
    rw [if_pos rfl]
    change ∃ x : Int, x ≠ 0
    exact ⟨1, by decide⟩
  obtain ⟨x, hx⟩ := h
  refine ⟨Quot.mk (CoboundaryRel (singleDegComplex k) k) ⟨x, rfl⟩, ?_⟩
  intro heq
  exact hx (congrArg (singleValue k k) heq)

end OMA.Aux_mo_473188

open OMA.S_mo_473188 OMA.Aux_mo_473188 in
theorem OMA.solution : type_of% @OMA.S_mo_473188.main := by
  refine ⟨vanish, additive, cyclic, matrix_witness, ⟨⟨?_, single_witness (-1)⟩, ⟨?_, single_witness 1⟩⟩⟩
  · intro n hn
    apply single_trivial
    omega
  · intro n hn
    apply single_trivial
    omega
