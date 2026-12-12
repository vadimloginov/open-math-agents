import OMAStatements.S_mo_404499
import Mathlib

-- Problem: mo-404499
-- Upstream: https://mathoverflow.net/questions/404499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_404499
open OMA.S_mo_404499

local instance (G : GroupData) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

variable {H : Type} [Group H]

lemma w0 (x y : H)
    (h : x * y * x = y * x * y)
    : x * y * x * y * x * y = x * y * x * x * y * x := by
  calc
    _ = x * y * x * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * x * q) h.symm
lemma w1 (x y : H)
    (h : x * y * x = y * x * y)
    : x * y * x * y * x * y * x = x * x * y * x * y * x * y := by
  calc
    _ = x * y * x * y * y * x * y := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * x * y * q) h
    _ = x * x * y * x * y * x * y := by
      simpa only [mul_assoc] using congrArg (fun q => x * q * y * x * y) h.symm
lemma w2 (x y : H)
    (h : x * y * x = y * x * y)
    : x * y * x * y * x * y * y = y * x * y * x * y * x * y := by
  calc
    _ = y * x * y * y * x * y * y := by
      simpa only [mul_assoc] using congrArg (fun q => q * y * x * y * y) h
    _ = y * x * y * x * y * x * y := by
      simpa only [mul_assoc] using congrArg (fun q => y * x * y * q * y) h.symm
lemma w3 (x y z : H)
    (h : x * y * x = y * x * y)
    (k : y * z * y = z * y * z)
    (l : x * z = z * x)
    : x * y * z * x * y * x * x = z * x * y * z * x * y * x := by
  calc
    _ = x * y * z * y * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * q * x) h
    _ = x * z * y * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * q * x * y * x) k
    _ = z * x * y * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => q * y * z * x * y * x) l
lemma w4 (x y z : H)
    (h : x * y * x = y * x * y)
    (l : x * z = z * x)
    : x * y * z * x * y * x * y = y * x * y * z * x * y * x := by
  calc
    _ = x * y * z * x * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * q) h.symm
    _ = x * y * x * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * q * x * y * x) l.symm
    _ = y * x * y * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => q * z * x * y * x) h
lemma w5 (x y z : H)
    (h : x * y * x = y * x * y)
    (k : y * z * y = z * y * z)
    (l : x * z = z * x)
    : x * y * z * x * y * x * z = x * x * y * z * x * y * x := by
  calc
    _ = x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * q) l
    _ = x * y * x * z * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * q * y * z * x) l.symm
    _ = x * y * x * y * z * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * x * q * x) k.symm
    _ = x * x * y * x * z * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * q * z * y * x) h.symm
    _ = x * x * y * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * x * y * q * y * x) l
lemma w6 (x y z : H)
    (h : x * y * x = y * x * y)
    (k : y * z * y = z * y * z)
    (l : x * z = z * x)
    : x * y * z * x * y * z * x * y * z * x * y * z = x * y * z * x * y * x * x * y * z * x * y * x := by
  calc
    _ = x * y * z * x * y * x * z * y * z * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * q * y * z * x * y * z) l.symm
    _ = x * y * z * x * y * x * y * z * y * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * q * x * y * z) k.symm
    _ = x * y * z * x * y * x * y * z * x * y * x * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * y * z * q * z) h.symm
    _ = x * y * z * x * y * x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * y * z * x * y * q) l
    _ = x * y * z * x * y * x * y * x * z * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * y * q * y * z * x) l.symm
    _ = x * y * z * x * y * x * y * x * y * z * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * y * x * q * x) k.symm
    _ = x * y * z * x * y * x * x * y * x * z * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * q * z * y * x) h.symm
    _ = x * y * z * x * y * x * x * y * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * x * y * q * y * x) l
lemma w7 (x y z : H)
    (h : x * y * x = y * x * y)
    (k : y * z * y = z * y * z)
    (l : x * z = z * x)
    : x * y * z * x * x * y * z * x * x * y * z * x = x * y * z * x * y * x * x * y * z * x * y * x := by
  calc
    _ = x * y * z * x * x * y * x * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * q * x * y * z * x) l.symm
    _ = x * y * z * x * y * x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * q * z * x * y * z * x) h
    _ = x * y * z * x * y * x * y * x * z * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * y * q * y * z * x) l.symm
    _ = x * y * z * x * y * x * y * x * y * z * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * y * x * q * x) k.symm
    _ = x * y * z * x * y * x * x * y * x * z * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * q * z * y * x) h.symm
    _ = x * y * z * x * y * x * x * y * z * x * y * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * x * y * q * y * x) l
lemma w8 (x y z : H)
    (h : x * y * x = y * x * y)
    (k : y * z * y = z * y * z)
    (l : x * z = z * x)
    : x * y * z * x * y * z * x * y * z * x * x * y * z * x * y * z * x = x * y * z * x * x * y * z * x * y * z * x * x * y * z * x * y * z := by
  calc
    _ = x * y * z * x * y * x * z * y * z * x * x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * q * y * z * x * x * y * z * x * y * z * x) l.symm
    _ = x * y * z * x * y * x * y * z * y * x * x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * y * x * q * x * x * y * z * x * y * z * x) k.symm
    _ = x * y * z * x * x * y * x * z * y * x * x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * q * z * y * x * x * y * z * x * y * z * x) h.symm
    _ = x * y * z * x * x * y * z * x * y * x * x * y * z * x * y * z * x := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * q * y * x * x * y * z * x * y * z * x) l
    _ = x * y * z * x * x * y * z * x * y * x * x * y * z * x * y * x * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * z * x * y * x * x * y * z * x * y * q) l.symm
    _ = x * y * z * x * x * y * z * x * y * x * x * y * z * y * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * z * x * y * x * x * y * z * q * z) h
    _ = x * y * z * x * x * y * z * x * y * x * x * z * y * z * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * z * x * y * x * x * q * x * y * z) k
    _ = x * y * z * x * x * y * z * x * y * x * z * x * y * z * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * z * x * y * x * q * y * z * x * y * z) l
    _ = x * y * z * x * x * y * z * x * y * z * x * x * y * z * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * z * x * x * y * z * x * y * q * x * y * z * x * y * z) l
lemma w9 (x y z : H)
    (h : x * y * x = y * x * y)
    (l : x * z = z * x)
    : x * y * z * x = y * x * y * z := by
  calc
    _ = x * y * x * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * y * q) l.symm
    _ = y * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => q * z) h
lemma w10 (x y z : H)
    (k : y * z * y = z * y * z)
    (l : x * z = z * x)
    : x * y * z * y = z * x * y * z := by
  calc
    _ = x * z * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => x * q) k
    _ = z * x * y * z := by
      simpa only [mul_assoc] using congrArg (fun q => q * y * z) l

lemma squareCentral (d x y : H) (h : d * x = y * d) (k : d * y = x * d) :
    d * d * x = x * (d * d) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]

lemma reverseFour (a b : H) (ha : a*a*a*a = 1) (hb : b*b*b = 1)
    (hc : a*a*(b*a*b) = b*a*b*(a*a)) :
    let u := a*a*a
    let x := u*b
    let y := b*u
    let z := a*b*(a*a)
    x*y*z = a ∧ a*x = b ∧ y*a = b ∧ a*y = z*a ∧ x*z = z*x := by
  dsimp only
  have ha' : a*(a*a*a) = 1 := by simpa only [mul_assoc] using ha
  have h5 : a*a*(a*a*a) = a := by rw [mul_assoc, ha', mul_one]
  refine ⟨?_, by rw [← mul_assoc, ha', one_mul], by rw [mul_assoc, ha, mul_one],
    by simp only [mul_assoc], ?_⟩
  · calc
      _ = a*a*a*(b*b*b)*(a*a) := by
        rw [show a*a*a*(b*b*b)*(a*a) = a*a*a*b*b*1*b*(a*a) by rw [mul_one]; simp only [mul_assoc], ← ha]
        simp only [mul_assoc]
      _ = a := by rw [hb, mul_one, ← mul_assoc, ha, one_mul]
  · calc
      _ = a*a*a*(b*a*b*(a*a)) := by simp only [mul_assoc]
      _ = a*a*a*(a*a*(b*a*b)) := by rw [hc]
      _ = a*(b*a*b) := by rw [← mul_assoc, ← mul_assoc _ a a, ha, one_mul]
      _ = a*b*(a*a*(a*a*a))*b := by rw [h5]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

lemma recover (x y z a : H) (hp : x*y*z = a)
    (hx : a*x = y*a) (hy : a*y = z*a) (hz : x*z = z*x) :
    x*y*x = y*x*y ∧ y*z*y = z*y*z := by
  subst a
  constructor
  · apply mul_right_cancel (b := z)
    calc
      _ = x*y*z*x := by rw [mul_assoc, hz, ← mul_assoc]
      _ = _ := by rw [hx]; simp only [mul_assoc]
  · apply mul_left_cancel (a := x)
    calc
      _ = z*(x*y*z) := by rw [← hy]; simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc z, ← mul_assoc z, ← hz]; simp only [mul_assoc]

variable {G : GroupData}

lemma gp (x : G.Carrier) (n : Nat) : gPow G x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gPow, ih, pow_succ]; rfl

lemma facts3 (r : B3Rep G) :
    b3FullTwist r = gPow G (G.mul (G.mul r.s1 r.s2) r.s1) 2 ∧
    G.mul (b3FullTwist r) r.s1 = G.mul r.s1 (b3FullTwist r) ∧
    G.mul (b3FullTwist r) r.s2 = G.mul r.s2 (b3FullTwist r) := by
  change (r.s1*r.s2)^3 = (r.s1*r.s2*r.s1)^2 ∧
    (r.s1*r.s2)^3*r.s1 = r.s1*(r.s1*r.s2)^3 ∧
    (r.s1*r.s2)^3*r.s2 = r.s2*(r.s1*r.s2)^3
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using w0 r.s1 r.s2 r.braid12
  · simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using w1 r.s1 r.s2 r.braid12
  · simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using w2 r.s1 r.s2 r.braid12

def to3 (r : B3CentralRep G) : Orb3Rep G :=
  ⟨r.s1*r.s2*r.s1, r.s1*r.s2, (facts3 r.toB3Rep).1.symm.trans r.twist_one, r.twist_one⟩

lemma rev3 (a b : H) (ha : a*a = 1) (hb : b*b*b = 1) :
    let x := b*b*a
    let y := a*(b*b)
    x*y = b ∧ b*x = a ∧ y*b = a := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc _ a a, ha, mul_one, ← mul_assoc, hb, one_mul]
  · rw [← mul_assoc, ← mul_assoc, hb, one_mul]
  · rw [mul_assoc, hb, mul_one]

lemma from3facts (o : Orb3Rep G) :
    let x := o.b*o.b*o.a
    let y := o.a*(o.b*o.b)
    x*y = o.b ∧ o.b*x = o.a ∧ y*o.b = o.a := by
  apply rev3
  · simpa only [gp, pow_succ, pow_zero, one_mul] using! o.ha2
  · simpa only [gp, pow_succ, pow_zero, one_mul] using! o.hb3

def from3 (o : Orb3Rep G) : B3CentralRep G :=
  ⟨⟨o.b*o.b*o.a, o.a*(o.b*o.b), by
    obtain ⟨p,q,s⟩ := from3facts o
    change o.b*o.b*o.a*(o.a*(o.b*o.b))*(o.b*o.b*o.a) =
      o.a*(o.b*o.b)*(o.b*o.b*o.a)*(o.a*(o.b*o.b))
    rw [mul_assoc (o.a*(o.b*o.b)), p,q,s]⟩, by
    exact (congrArg (fun t => gPow G t 3) (from3facts o).1).trans o.hb3⟩

lemma left3 (r : B3CentralRep G) : from3 (to3 r) = r := by
  have hb : r.s1*r.s2*(r.s1*r.s2)*(r.s1*r.s2) = 1 := by
    simpa only [gp, pow_succ, pow_zero, one_mul] using! r.twist_one
  have h : r.s1*r.s2*r.s1 = r.s2*r.s1*r.s2 := r.braid12
  suffices ∀ s : B3CentralRep G, s.s1 = r.s1 → s.s2 = r.s2 → s = r by
    apply this
    · change r.s1*r.s2*(r.s1*r.s2)*(r.s1*r.s2*r.s1) = _
      rw [← mul_assoc, hb, one_mul]
    · change r.s1*r.s2*r.s1*(r.s1*r.s2*(r.s1*r.s2)) = _
      rw [h, mul_assoc r.s2 r.s1, mul_assoc, ← mul_assoc (r.s1*r.s2), hb, mul_one]
  rintro ⟨⟨x,y,_⟩,_⟩ rflx rfly
  dsimp only at rflx rfly
  subst x y
  rfl

lemma facts4 (r : B4Rep G) :
        let Δ := b4HalfTwist r
        let a := G.mul (G.mul r.s1 r.s2) r.s3
        let b := G.mul a r.s1
        G.mul Δ r.s1 = G.mul r.s3 Δ ∧
        G.mul Δ r.s2 = G.mul r.s2 Δ ∧
        G.mul Δ r.s3 = G.mul r.s1 Δ ∧
        G.mul (b4FullTwist r) r.s1 = G.mul r.s1 (b4FullTwist r) ∧
        G.mul (b4FullTwist r) r.s2 = G.mul r.s2 (b4FullTwist r) ∧
        G.mul (b4FullTwist r) r.s3 = G.mul r.s3 (b4FullTwist r) ∧
        gPow G a 4 = b4FullTwist r ∧
        gPow G b 3 = b4FullTwist r ∧
        G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
          G.mul (G.mul (G.mul b a) b) (gPow G a 2) := by
  have h := w3 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
  have k := w4 r.s1 r.s2 r.s3 r.braid12 r.comm13
  have l := w5 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
  let d := r.s1*r.s2*r.s3*r.s1*r.s2*r.s1
  have h1 : d*r.s1 = r.s3*d := by simpa only [d,mul_assoc] using h
  have h2 : d*r.s2 = r.s2*d := by simpa only [d,mul_assoc] using k
  have h3 : d*r.s3 = r.s1*d := by simpa only [d,mul_assoc] using l
  refine ⟨h1,h2,h3,squareCentral _ _ _ h1 h3,squareCentral _ _ _ h2 h2,
    squareCentral _ _ _ h3 h1,?_,?_,?_⟩
  · change (r.s1*r.s2*r.s3)^4 = d*d
    simpa only [d,pow_succ,pow_zero,one_mul,mul_assoc] using
      w6 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
  · change (r.s1*r.s2*r.s3*r.s1)^3 = d*d
    simpa only [d,pow_succ,pow_zero,one_mul,mul_assoc] using
      w7 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
  · let a := r.s1*r.s2*r.s3
    let b := a*r.s1
    change a^2*(b*a*b) = b*a*b*a^2
    simpa only [b,a,pow_succ,pow_zero,one_mul,mul_assoc] using
      w8 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13

def to4 (r : B4CentralRep G) : Orb4Rep G :=
  let f := (facts4 r.toB4Rep).2.2.2.2.2.2
  ⟨r.s1*r.s2*r.s3, r.s1*r.s2*r.s3*r.s1,
    f.1.trans r.twist_one, f.2.1.trans r.twist_one, f.2.2⟩

def X (o : Orb4Rep G) := o.a*o.a*o.a*o.b
def Y (o : Orb4Rep G) := o.b*(o.a*o.a*o.a)
def Z (o : Orb4Rep G) := o.a*o.b*(o.a*o.a)

lemma backwards (o : Orb4Rep G) :
    X o*Y o*Z o = o.a ∧ o.a*X o = o.b ∧ Y o*o.a = o.b ∧
    o.a*Y o = Z o*o.a ∧ X o*Z o = Z o*X o := by
  apply reverseFour o.a o.b
  · simpa only [gp, pow_succ, pow_zero, one_mul] using! o.ha4
  · simpa only [gp, pow_succ, pow_zero, one_mul] using! o.hb3
  · simpa only [gp, pow_succ, pow_zero, one_mul] using! o.hcomm

def rep4 (o : Orb4Rep G) : B4Rep G :=
  let f := backwards o
  let h := recover _ _ _ _ f.1 (f.2.1.trans f.2.2.1.symm) f.2.2.2.1 f.2.2.2.2
  ⟨X o,Y o,Z o,h.1,h.2,f.2.2.2.2⟩

def from4 (o : Orb4Rep G) : B4CentralRep G :=
  ⟨rep4 o, ((facts4 (rep4 o)).2.2.2.2.2.2.1).symm.trans
    ((congrArg (fun t => gPow G t 4) (backwards o).1).trans o.ha4)⟩

lemma right4 (o : Orb4Rep G) : to4 (from4 o) = o := by
  suffices ∀ p : Orb4Rep G, p.a = o.a → p.b = o.b → p = o by
    apply this
    · exact (backwards o).1
    · change X o*Y o*Z o*X o = o.b
      rw [(backwards o).1, (backwards o).2.1]
  rintro ⟨a,b,_,_,_⟩ e f
  dsimp only at e f
  subst a b
  rfl

lemma shift4 (r : B4CentralRep G) : (to4 r).b = r.s2*(to4 r).a := by
  change r.s1*r.s2*r.s3*r.s1 = r.s2*(r.s1*r.s2*r.s3)
  simpa only [mul_assoc] using w9 r.s1 r.s2 r.s3 r.braid12 r.comm13

lemma inj4 (r s : B4CentralRep G) (h : to4 r = to4 s) : r = s := by
  have hp : r.s1*r.s2*r.s3 = s.s1*s.s2*s.s3 := congrArg Orb4Rep.a h
  have hx : r.s1 = s.s1 := by
    apply mul_left_cancel (a := (to4 r).a)
    change (to4 r).b = (to4 r).a*s.s1
    rw [h]; rfl
  have hy : r.s2 = s.s2 := by
    apply mul_right_cancel (b := (to4 r).a)
    rw [← shift4, h, shift4]
  rw [hx,hy] at hp
  have hz := mul_left_cancel hp
  obtain ⟨⟨x,y,z,_,_,_⟩,_⟩ := r
  dsimp only at hx hy hz
  subst x y z
  rfl

lemma right3 (o : Orb3Rep G) : to3 (from3 o) = o := by
  suffices ∀ p : Orb3Rep G, p.a = o.a → p.b = o.b → p = o by
    apply this
    · exact (congrArg (fun t => t*(o.b*o.b*o.a)) (from3facts o).1).trans (from3facts o).2.1
    · exact (from3facts o).1
  rintro ⟨a,b,_,_⟩ e f
  dsimp only at e f
  subst a b
  rfl

def swap4 (i j : Fin 4) : Perm4 :=
  let e := Equiv.swap i j
  ⟨e,e.symm,e.symm_apply_apply,e.apply_symm_apply⟩

lemma peq (p q : Perm4) (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  have k : p.invFun = q.invFun := by
    funext i
    rw [← p.left_inv (q.invFun i), h, q.right_inv]
  cases p
  cases q
  congr 1
  exact funext h

def witness : B4CentralRep sym4Group :=
  ⟨⟨swap4 0 1, swap4 1 2, swap4 2 3,
    by apply peq; intro i; fin_cases i <;> rfl,
    by apply peq; intro i; fin_cases i <;> rfl,
    by apply peq; intro i; fin_cases i <;> rfl⟩,
    by apply peq; intro i; fin_cases i <;> rfl⟩

end OMA.Aux_mo_404499

open OMA.Aux_mo_404499 OMA.S_mo_404499

theorem OMA.solution : type_of% @OMA.S_mo_404499.main := by
  refine ⟨?_, fun _ => ⟨facts3, to3, from3, left3, right3⟩,
    fun _ => ⟨facts4, to4, from4, fun r => inj4 _ _ (right4 (to4 r)), right4⟩,
    witness, ?_, ?_, ?_⟩
  · intro n p hn hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · generalize hn' : n - 2 = x
      generalize hp' : p - 2 = y
      rw [show n = x + 2 by omega, show p = y + 2 by omega]
      constructor <;> intro h <;> nlinarith
    · rintro rfl; omega
    · rintro rfl; omega
    · rintro rfl; omega
    · intro h
      constructor
      · intro k
        by_contra e
        have hp' : 3 ≤ p := by omega
        nlinarith
      · rintro rfl; omega
  · apply peq; intro i; fin_cases i <;> rfl
  · intro h
    have e : (1 : Fin 4) = 0 := congrArg (fun p : Perm4 => p.toFun 0) h
    exact absurd e (by decide)
  · intro h
    have e : (2 : Fin 4) = 0 := congrArg (fun p : Perm4 => p.toFun 0) h
    exact absurd e (by decide)
