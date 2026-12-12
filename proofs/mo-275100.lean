import OMAStatements.S_mo_275100
import Mathlib

-- Problem: mo-275100
-- Upstream: https://mathoverflow.net/questions/275100
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_275100
open OMA.S_mo_275100

instance (R : RingWithHalf) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

variable {R : RingWithHalf}

lemma ra (x y : R.Carrier) : R.add x y = x + y := rfl
lemma rm (x y : R.Carrier) : R.mul x y = x * y := rfl
lemma rn (x : R.Carrier) : R.neg x = -x := rfl
lemma rz (R : RingWithHalf) : R.zero = (0 : R.Carrier) := rfl
lemma ro (R : RingWithHalf) : R.one = (1 : R.Carrier) := rfl

lemma twice (x : R.Carrier) : R.half * x + R.half * x = x := by
  have h : (1 + 1 : R.Carrier) * R.half = 1 := R.two_mul_half
  rw [add_mul, one_mul] at h
  rw [← add_mul, h, one_mul]

lemma merge (x y : R.Carrier) :
    R.half * (x + y) + R.half * (x + -y) = x := by
  rw [← mul_add, show x + y + (x + -y) = x + x by ring, mul_add, twice]

lemma eqComplexR (x y : ComplexR R) : x = y ↔
    x.re = y.re ∧ x.im = y.im := by
  cases x
  cases y
  simp

lemma eqForm2 (x y : Form2 R) : x = y ↔
    x.c12 = y.c12 ∧ x.c13 = y.c13 ∧ x.c14 = y.c14 ∧ x.c23 = y.c23 ∧ x.c24 = y.c24 ∧ x.c34 = y.c34 := by
  cases x
  cases y
  simp

lemma eqForm2C (x y : Form2C R) : x = y ↔
    x.c12 = y.c12 ∧ x.c13 = y.c13 ∧ x.c14 = y.c14 ∧ x.c23 = y.c23 ∧ x.c24 = y.c24 ∧ x.c34 = y.c34 := by
  cases x
  cases y
  simp

lemma eqForm3 (x y : Form3 R) : x = y ↔
    x.c123 = y.c123 ∧ x.c124 = y.c124 ∧ x.c134 = y.c134 ∧ x.c234 = y.c234 := by
  cases x
  cases y
  simp

lemma eqForm3C (x y : Form3C R) : x = y ↔
    x.c123 = y.c123 ∧ x.c124 = y.c124 ∧ x.c134 = y.c134 ∧ x.c234 = y.c234 := by
  cases x
  cases y
  simp

lemma eqVec4 (x y : Vec4 R) : x = y ↔
    x.x1 = y.x1 ∧ x.x2 = y.x2 ∧ x.x3 = y.x3 ∧ x.x4 = y.x4 := by
  cases x
  cases y
  simp


lemma dh (x : R.Carrier) : 2 * (R.half * x) = x := by rw [two_mul, twice]
lemma cancelTwo {x y : R.Carrier} (e : 2 * x = 2 * y) : x = y := by
  simpa [two_mul, mul_add, twice] using congrArg (fun z => R.half * z) e

lemma part0 (R : RingWithHalf) : ∀ ω : Form2 R, hodgeStar (hodgeStar ω) = ω := by
  intro w
  simp [hodgeStar, rn]

lemma part1 (R : RingWithHalf) : ∀ α β : Form2 R, inner2 (hodgeStar α) β = inner2 α (hodgeStar β) := by
  intro a b
  simp [inner2, hodgeStar, ra, rm, rn]
  ring

lemma part2 (R : RingWithHalf) : ∀ ω : Form2 R, ∃ ωp ωm : Form2 R,
       ω = addForm2 ωp ωm ∧
       hodgeStar ωp = ωp ∧
       hodgeStar ωm = negForm2 ωm ∧
       inner2 ωp ωm = R.zero ∧
       ∀ ωp' ωm' : Form2 R,
         ω = addForm2 ωp' ωm' → hodgeStar ωp' = ωp' → hodgeStar ωm' = negForm2 ωm' →
         ωp' = ωp ∧ ωm' = ωm := by
  intro w
  refine ⟨⟨R.half * (w.c12 + (hodgeStar w).c12),
      R.half * (w.c13 + (hodgeStar w).c13),
      R.half * (w.c14 + (hodgeStar w).c14),
      R.half * (w.c23 + (hodgeStar w).c23),
      R.half * (w.c24 + (hodgeStar w).c24),
      R.half * (w.c34 + (hodgeStar w).c34)⟩,
      ⟨R.half * (w.c12 + -(hodgeStar w).c12),
      R.half * (w.c13 + -(hodgeStar w).c13),
      R.half * (w.c14 + -(hodgeStar w).c14),
      R.half * (w.c23 + -(hodgeStar w).c23),
      R.half * (w.c24 + -(hodgeStar w).c24),
      R.half * (w.c34 + -(hodgeStar w).c34)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [addForm2, ra, merge]
  · simp [hodgeStar, rn]
    repeat' apply And.intro
    all_goals ring
  · simp [hodgeStar, negForm2, rn]
    repeat' apply And.intro
    all_goals ring
  · simp [inner2, hodgeStar, ra, rm, rn, rz]
    ring
  · intro p m e hp hm
    have he : hodgeStar w = addForm2 p (negForm2 m) := by
      rw [e, show hodgeStar (addForm2 p m) = addForm2 (hodgeStar p) (hodgeStar m) by
        simp [addForm2, hodgeStar, ra, rn, add_comm], hp, hm]
    rw [he, e]
    simp [eqForm2, addForm2, negForm2, ra, rn]
    repeat' apply And.intro
    all_goals (apply cancelTwo; simp only [mul_add, mul_neg, dh]; ring)

lemma part3 (R : RingWithHalf) : ∀ u : Vec4 R, acsI (acsI u) = neg4 u := by
  intro u
  rfl

lemma part4 (R : RingWithHalf) : ∀ u v : Vec4 R, inner4 (acsI u) (acsI v) = inner4 u v := by
  intro u v
  simp [inner4, acsI, ra, rm, rn]
  ring

lemma part5 (R : RingWithHalf) : ∀ u v : Vec4 R, inner4 (acsI u) v = evalForm2 (omegaPrime R) u v := by
  intro u v
  simp [inner4, acsI, evalForm2, omegaPrime, ra, rm, rn, rz, ro]
  ring

lemma part6 (R : RingWithHalf) : IsType20 (gen20 R) := by
  intro u v
  simp [evalForm2C, acsI, gen20, addForm2C, ofReal2, smulForm2C, sdW2, sdW3, cAdd, cMul, cOfReal, cI, eqComplexR, ra, rm, rn, rz, ro]
  constructor <;> constructor <;> ring

lemma part7 (R : RingWithHalf) : IsType02 (gen02 R) := by
  intro u v
  simp [evalForm2C, acsI, gen02, addForm2C, ofReal2, smulForm2C, sdW2, sdW3, cAdd, cNeg, cMul, cOfReal, cI, eqComplexR, ra, rm, rn, rz, ro]
  constructor <;> constructor <;> ring

lemma part8 (R : RingWithHalf) : IsType11 (ofReal2 (omegaPrime R)) := by
  intro u v
  simp [evalForm2C, acsI, omegaPrime, ofReal2, cAdd, cMul, cOfReal, eqComplexR, ra, rm, rn, rz, ro]
  ring

lemma part9 (R : RingWithHalf) : ∀ α : Form2C R, hodgeStarC α = α ↔
       ∃ z20 z02 z11 : ComplexR R,
         α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                       (smulForm2C z11 (ofReal2 (omegaPrime R))) := by
  intro a
  constructor
  · intro h
    simp [eqForm2C, hodgeStarC, cNeg, eqComplexR, rn] at h
    obtain ⟨⟨h1,h2⟩, _, ⟨h3,h4⟩, _, ⟨h5,h6⟩, _⟩ := h
    refine ⟨⟨R.half * (a.c13.re + a.c14.im), R.half * (a.c13.im + -a.c14.re)⟩,
            ⟨R.half * (a.c13.re + -a.c14.im), R.half * (a.c13.im + a.c14.re)⟩, a.c12, ?_⟩
    simp [eqForm2C, gen20, gen02, omegaPrime, addForm2C, ofReal2, smulForm2C, sdW2, sdW3, cAdd, cNeg, cMul, cOfReal, cI, eqComplexR, ra, rm, rn, rz, ro, h1,h2,h3,h4,← h5,← h6]
    repeat' apply And.intro
    all_goals (apply cancelTwo; simp only [mul_add, mul_neg, dh]; ring)
  · rintro ⟨x,y,z,rfl⟩
    simp [hodgeStarC, gen20, gen02, omegaPrime, addForm2C, ofReal2, smulForm2C, sdW2, sdW3, cAdd, cNeg, cMul, cOfReal, cI, eqComplexR, ra, rm, rn, rz, ro]
    repeat' apply And.intro
    all_goals ring

lemma part10 (R : RingWithHalf) : ∀ α : Form2C R, hodgeStarC α = negForm2C α ↔
       IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero := by
  intro a
  constructor
  · intro h
    simp [eqForm2C, hodgeStarC, negForm2C, cNeg, eqComplexR, rn] at h
    obtain ⟨⟨h1,h2⟩, ⟨h3,h4⟩, ⟨h5,h6⟩, _⟩ := h
    constructor
    · intro u v
      simp [evalForm2C, acsI, cOfReal, cAdd, cMul, eqComplexR, ra, rm, rn, rz, h1,h2,h3,h4,h5,h6]
      constructor <;> ring
    · simp [inner2C, ofReal2, omegaPrime, cOfReal, cAdd, cMul, ra, rm, rn, rz, ro, h1, h2]
  · rintro ⟨h,k⟩
    have b := h ⟨R.one,R.zero,R.zero,R.zero⟩ ⟨R.zero,R.zero,R.one,R.zero⟩
    have d := h ⟨R.one,R.zero,R.zero,R.zero⟩ ⟨R.zero,R.zero,R.zero,R.one⟩
    simp [evalForm2C, acsI, cOfReal, cAdd, cMul, eqComplexR, ra, rm, rn, rz, ro] at b d
    simp [inner2C, ofReal2, omegaPrime, cOfReal, cAdd, cMul, eqComplexR, ra, rm, rn, rz, ro, add_eq_zero_iff_eq_neg] at k
    simp [eqForm2C, hodgeStarC, negForm2C, cNeg, eqComplexR, rn, b.1,b.2,← d.1,← d.2,k.1,k.2]

lemma part11 (R : RingWithHalf) : ∀ η : Form3 R, ∃ η21 η12 : Form3C R,
       ofReal3 η = addForm3C η21 η12 ∧
       IsType21 η21 ∧
       IsType12 η12 ∧
       η12 = conjForm3C η21 ∧
       ∀ η21' η12' : Form3C R,
         ofReal3 η = addForm3C η21' η12' → IsType21 η21' → IsType12 η12' →
         η21' = η21 ∧ η12' = η12 := by
  intro a
  refine ⟨⟨⟨R.half * a.c123, - (R.half * a.c124)⟩,
      ⟨R.half * a.c124,  (R.half * a.c123)⟩,
      ⟨R.half * a.c134, - (R.half * a.c234)⟩,
      ⟨R.half * a.c234,  (R.half * a.c134)⟩⟩,
      ⟨⟨R.half * a.c123,  (R.half * a.c124)⟩,
      ⟨R.half * a.c124, - (R.half * a.c123)⟩,
      ⟨R.half * a.c134,  (R.half * a.c234)⟩,
      ⟨R.half * a.c234, - (R.half * a.c134)⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ofReal3, cOfReal, addForm3C, cAdd, ra, rz, twice]
  · simp [IsType21, opJ3, smulForm3C, cI, cNeg, cMul, ra, rm, rn, rz, ro]
  · simp [IsType12, opJ3, smulForm3C, cI, cNeg, cMul, ra, rm, rn, rz, ro]
  · simp [conjForm3C, cConj, rn]
  · intro p m e hp hm
    simp [eqForm3C, eqComplexR, ofReal3, cOfReal, addForm3C, cAdd, ra, rz] at e
    simp [eqForm3C, eqComplexR, IsType21, IsType12, opJ3, smulForm3C, cI, cNeg, cMul, ra, rm, rn, rz, ro] at hp hm
    obtain ⟨⟨p1,p2⟩, _, ⟨p3,p4⟩, _⟩ := hp
    obtain ⟨⟨m1,m2⟩, _, ⟨m3,m4⟩, _⟩ := hm
    obtain ⟨⟨a1,b1⟩, ⟨a2,b2⟩, ⟨a3,b3⟩, ⟨a4,b4⟩⟩ := e
    have t1 := add_eq_zero_iff_eq_neg.mp b1.symm
    have t3 := add_eq_zero_iff_eq_neg.mp b3.symm
    rw [p2,m2] at b2
    rw [p4,m4] at b4
    have t2 := add_eq_zero_iff_eq_neg.mp b2.symm
    have t4 := add_eq_zero_iff_eq_neg.mp b4.symm
    simp [eqForm3C, eqComplexR, a1,a2,a3,a4,p1,p2,p3,p4,m1,m2,m3,m4,t1,t2,t3,t4,mul_add,twice]

lemma part12 (R : RingWithHalf) : ∀ η : Form3 R, IsType21 (ofReal3 η) ↔ η = zeroForm3 R := by
  intro a
  simp [ofReal3, zeroForm3, eqForm3, IsType21, opJ3, smulForm3C, eqForm3C, cNeg, cMul, cOfReal, cI, eqComplexR, ra, rm, rn, rz, ro]
  tauto

lemma part13 (R : RingWithHalf) : ∃ invL : Form3 R → Vec4 R,
       (∀ α : Vec4 R, invL (wedge12 α (omegaPrime R)) = α) ∧
       (∀ η : Form3 R, wedge12 (invL η) (omegaPrime R) = η) := by
  refine ⟨fun y => ⟨y.c134, y.c234, y.c123, y.c124⟩, ?_, ?_⟩ <;> intro x <;>
    simp [wedge12, omegaPrime, ra, rm, rn, rz, ro]

lemma part14 (R : RingWithHalf) : ∀ α : Vec4 R,
       let w21 := wedge12C (form1Part10 α) (ofReal2 (omegaPrime R))
       let w12 := wedge12C (form1Part01 α) (ofReal2 (omegaPrime R))
       ofReal3 (wedge12 α (omegaPrime R)) = addForm3C w21 w12 ∧
       IsType21 w21 ∧
       IsType12 w12 ∧
       w12 = conjForm3C w21 := by
  intro a
  simp [wedge12C, form1Part10, form1Part01, wedge12, omegaPrime, ofReal2, ofReal3, addForm3C, IsType21, IsType12, opJ3, smulForm3C, conjForm3C, cConj, cAdd, cNeg, cMul, cOfReal, cI, ra, rm, rn, rz, ro, twice]

lemma part15 (R : RingWithHalf) : ∀ p q : Vec4 R, ∃ pN pE : Vec4 R,
       p = add4 pN pE ∧
       q = add4 (neg4 (acsI pN)) (acsI pE) ∧
       R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero ∧
       altTangential pN (neg4 (acsI pN)) = zeroForm3 R ∧
       altTangential p q = altTangential pE (acsI pE) ∧
       ∀ r : Vec4 R,
         altSelfDual r p q = addForm3 (wedge12 r (omegaPrime R)) (altTangential pE (acsI pE)) := by
  intro p q
  refine ⟨⟨R.half * (p.x1 + -q.x2), R.half * (p.x2 + q.x1),
            R.half * (p.x3 + -q.x4), R.half * (p.x4 + q.x3)⟩,
          ⟨R.half * (p.x1 + q.x2), R.half * (p.x2 + -q.x1),
            R.half * (p.x3 + q.x4), R.half * (p.x4 + -q.x3)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eqVec4, add4, ra]
    repeat' apply And.intro
    all_goals (apply cancelTwo; simp only [mul_add, mul_neg, dh]; ring)
  · simp [eqVec4, add4, neg4, acsI, ra, rn]
    repeat' apply And.intro
    all_goals (apply cancelTwo; simp only [mul_add, mul_neg, dh]; ring)
  · simp [inner4, acsI, neg4, ra, rn, rm, rz]
    ring
  · simp [altTangential, addForm3, wedge12, sdW2, sdW3, neg4, acsI, zeroForm3, ra, rm, rn, rz, ro]
  · simp [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, ra, rm, rn, rz, ro]
    repeat' apply And.intro
    all_goals (apply cancelTwo; simp only [mul_add, mul_neg, dh]; ring)
  · intro r
    unfold altSelfDual
    apply congrArg
    simp [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, ra, rm, rn, rz, ro]
    repeat' apply And.intro
    all_goals (apply cancelTwo; simp only [mul_add, mul_neg, dh]; ring)

lemma part16 (R : RingWithHalf) : ∃ invExt : Form3 R → Vec4 R,
       (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
       (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η) := by
  refine ⟨fun y => ⟨-(R.half * y.c124), -(R.half * y.c123), R.half * y.c234, R.half * y.c134⟩, ?_, ?_⟩ <;> intro x <;>
    simp [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, ra, rm, rn, rz, ro, mul_add, twice]

end OMA.Aux_mo_275100

open OMA.Aux_mo_275100 in
theorem OMA.solution : type_of% @OMA.S_mo_275100.main := by
  intro R
  exact ⟨⟨part0 R, part1 R, part2 R⟩,
    ⟨part3 R, part4 R, part5 R, part6 R, part7 R, part8 R, part9 R, part10 R⟩,
    ⟨part11 R, part12 R, part13 R, part14 R⟩,
    ⟨part15 R, part16 R⟩⟩
