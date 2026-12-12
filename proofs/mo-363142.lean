import OMAStatements.S_mo_363142
import Mathlib

-- Problem: mo-363142
-- Upstream: https://mathoverflow.net/questions/363142
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_363142
open Polynomial Filter Topology OMA.S_mo_363142
noncomputable section

abbrev f := Int.castRingHom ℂ
abbrev w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
lemma prim : IsPrimitiveRoot w 3 := by
  simpa [w] using Complex.isPrimitiveRoot_exp 3 (by decide)
lemma rel : w ^ 2 + w + 1 = 0 := by
  have h := prim.isRoot_cyclotomic (R := ℂ) (by decide)
  simpa [IsRoot, cyclotomic_three] using h

lemma wi : w.im ≠ 0 := by
  intro h
  have e := congrArg Complex.re rel
  simp [pow_two, h] at e
  nlinarith [sq_nonneg (w.re + 1/2)]

lemma independent {s : ℝ} (hs : Irrational s) (a b : ℤ)
    (h : (a : ℝ) + b * s = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h, hb⟩
  apply False.elim
  apply hs.ne_rational (-a) b
  rw [eq_div_iff (by exact_mod_cast hb : (b : ℝ) ≠ 0)]
  push_cast
  linarith

def form (a b c d : ℤ) (x : ℂ) := a + b*x + (c + d*x)*w

lemma vanish {s : ℝ} (hs : Irrational s) (a b c d : ℤ)
    (h : form a b c d s = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have i := congrArg Complex.im h
  simp [form, wi] at i
  obtain ⟨rfl,rfl⟩ := independent hs c d i
  have r := congrArg Complex.re h
  simp [form] at r
  exact ⟨(independent hs a b r).1, (independent hs a b r).2,rfl,rfl⟩

lemma reprP (q : ℕ) (u : ℂ) (hu : u = 1 ∨ u = w) (P : ℤ[X]) :
    ∃ a b c d : ℤ, ∀ x : ℂ, x^2 = q → (P.map f).eval (x*u) = form a b c d x := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨a,0,0,0, by simp [form,f]⟩
  | add p r hp hr =>
    obtain ⟨a,b,c,d,h⟩ := hp
    obtain ⟨i,j,k,l,t⟩ := hr
    refine ⟨a+i,b+j,c+k,d+l,fun x hx => ?_⟩
    rw [Polynomial.map_add, eval_add, h x hx, t x hx]
    unfold form
    push_cast
    ring
  | monomial n z ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    rw [pow_succ, ← mul_assoc]
    rcases hu with rfl | rfl
    · refine ⟨b*q,a,d*q,c, fun x hx => ?_⟩
      rw [Polynomial.map_mul,eval_mul,h x hx,map_X,eval_X]
      unfold form
      push_cast
      rw [← hx]
      ring
    · refine ⟨-d*q,-c,(b-d)*q,a-c,fun x hx => ?_⟩
      rw [Polynomial.map_mul,eval_mul,h x hx,map_X,eval_X]
      unfold form
      push_cast
      rw [← hx]
      linear_combination (c*x+d*x^2)*rel

lemma same (q : ℕ) (hq : ∀ m : ℕ, m ^ 2 ≠ q) (u : ℂ) (hu : u = 1 ∨ u = w)
    (P : ℤ[X]) :
    rootMultiplicity ((Real.sqrt q : ℂ)*u) (P.map f) =
    rootMultiplicity (-((Real.sqrt q : ℂ)*u)) (P.map f) := by
  have hs : Irrational (Real.sqrt q) := by
    rw [irrational_sqrt_natCast_iff]
    rintro ⟨m,hm⟩
    exact hq m (by rw [pow_two, ← hm])
  have sq : (Real.sqrt q : ℂ)^2 = q := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
  have he (R : ℤ[X]) : (R.map f).IsRoot ((Real.sqrt q : ℂ)*u) ↔
      (R.map f).IsRoot (-((Real.sqrt q : ℂ)*u)) := by
    obtain ⟨a,b,c,d,h⟩ := reprP q u hu R
    rw [IsRoot, IsRoot, ← neg_mul,h _ sq,h _ (by rw [neg_sq,sq])]
    constructor
    · intro H
      obtain ⟨rfl,rfl,rfl,rfl⟩ := vanish hs a b c d H
      simp [form]
    · intro H
      rw [← Complex.ofReal_neg] at H
      obtain ⟨rfl,rfl,rfl,rfl⟩ := vanish hs.neg a b c d H
      simp [form]
  by_cases hp : P.map f = 0
  · simp [hp]
  have hh (n : ℕ) : n < rootMultiplicity ((Real.sqrt q : ℂ)*u) (P.map f) ↔
      n < rootMultiplicity (-((Real.sqrt q : ℂ)*u)) (P.map f) := by
    simp only [lt_rootMultiplicity_iff_isRoot_iterate_derivative hp, iterate_derivative_map, he]
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((hh _).mp h))
    (le_of_not_gt fun h => (lt_irrefl _) ((hh _).mpr h))

lemma extendAt {a : ℂ} {F G : ℂ → ℂ} (hf : ContinuousAt F a) (hg : ContinuousAt G a)
    (h : ∀ z, z ≠ a → z ≠ 0 → F z = G z) : F a = G a := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s := {a}ᶜ)) (hg.continuousWithinAt (s := {a}ᶜ))
  by_cases ha : a = 0
  · subst a
    filter_upwards [eventually_mem_nhdsWithin] with z hz using h z hz hz
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (isOpen_ne.mem_nhds ha)] with z hz hn using h z hz hn

lemma parity {p : ℂ[X]} {a q : ℂ} {g : ℕ} (hp : p ≠ 0) (ha : a ≠ 0)
    (sq : a^2 = q)
    (h : ∀ z : ℂ, z ≠ 0 → z^(2*g)*p.eval (q/z) = q^g*p.eval z) :
    Even (rootMultiplicity a p) := by
  obtain ⟨r,hr,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  rw [dvd_iff_isRoot, IsRoot] at hn
  let k := rootMultiplicity a p
  have e := extendAt (a := a)
    (F := fun z => z^(2*g)*((-a/z)^k*r.eval (q/z)))
    (G := fun z => q^g*r.eval z)
    (by fun_prop (disch := assumption)) (by fun_prop) (by
      intro z hz h0
      have t := h z h0
      rw [hr] at t
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at t
      rw [show q/z-a = (-a/z)*(z-a) by rw [← sq]; field_simp; ring, mul_pow] at t
      apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr hz))
      dsimp [k]
      convert t using 1 <;> ring)
  rw [← sq, ← pow_mul, neg_div, div_self ha, show a^2/a = a by field_simp] at e
  have t := mul_left_cancel₀ (pow_ne_zero (2*g) ha) e
  rcases Nat.even_or_odd k with he | ho
  · exact he
  rw [ho.neg_one_pow, neg_one_mul] at t
  exact False.elim (hn (by linear_combination -t/2))

lemma constant {p : ℂ[X]} {q : ℂ} {g : ℕ} (hp : p.Monic) (hd : p.natDegree = 2*g)
    (hq : q ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → z^(2*g)*p.eval (q/z) = q^g*p.eval z) :
    p.eval 0 = q^g := by
  have e := extendAt (a := 0)
    (F := fun z => ∑ i ∈ Finset.range (2*g+1), p.coeff i * q^i * z^(2*g-i))
    (G := fun z => q^g*p.eval z)
    (by fun_prop) (by fun_prop) (by
      intro z _ hz
      rw [← h z hz, eval_eq_sum_range,hd,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ 2*g := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [div_pow, pow_sub₀ _ hz hi']
      ring)
  rw [Finset.sum_eq_single_of_mem (2*g) (by simp), Nat.sub_self,pow_zero,mul_one,
    show p.coeff (2*g) = 1 by rw [← hd,hp.coeff_natDegree],one_mul,pow_mul] at e
  · apply mul_left_cancel₀ (pow_ne_zero g hq)
    rw [← e, ← pow_mul, mul_comm 2, pow_mul,pow_two]
  · intro i hi hn
    rw [Finset.mem_range] at hi
    rw [zero_pow (by omega : 2*g-i ≠ 0),mul_zero]


def Good (q g : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = 2*g ∧
  (∀ a : ℂ, p.eval a = 0 → ‖a‖^2 = (q : ℝ)) ∧
  ∀ z : ℂ, z ≠ 0 → z^(2*g)*p.eval (q/z) = (q : ℂ)^g*p.eval z

lemma transfer {q g : ℕ} {P : ℤ[X]} : IsWeilQPoly q g P ↔ Good q g (P.map f) := by
  have inj : Function.Injective f := Int.cast_injective
  unfold Good IsWeilQPoly
  rw [natDegree_map_eq_of_injective inj]
  exact and_congr ⟨fun h => h.map f,monic_of_injective inj⟩ Iff.rfl

lemma Good.mul {q g j : ℕ} {p r : ℂ[X]} (hp : Good q g p) (hr : Good q j r) :
    Good q (g+j) (p*r) := by
  refine ⟨hp.1.mul hr.1, by rw [natDegree_mul hp.1.ne_zero hr.1.ne_zero,hp.2.1,hr.2.1,
    mul_add], ?_, ?_⟩
  · intro a ha
    rw [eval_mul,mul_eq_zero] at ha
    exact ha.elim (hp.2.2.1 a) (hr.2.2.1 a)
  intro z hz
  rw [eval_mul,eval_mul,mul_add,pow_add,mul_mul_mul_comm,hp.2.2.2 z hz,
    hr.2.2.2 z hz,pow_add,mul_mul_mul_comm]

lemma Good.power {q g : ℕ} {p : ℂ[X]} (h : Good q g p) (k : ℕ) :
    Good q (g*k) (p^k) := by
  induction k with
  | zero => simp [Good]
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

abbrev L (x : ℂ) : ℂ[X] := X - C x
lemma pair {q : ℕ} {x y : ℂ} (hx : ‖x‖^2 = (q : ℝ)) (hy : ‖y‖^2 = (q : ℝ))
    (h : x*y = q) : Good q 1 (L x * L y) := by
  refine ⟨(monic_X_sub_C x).mul (monic_X_sub_C y), ?_, ?_, ?_⟩
  · rw [natDegree_mul (monic_X_sub_C x).ne_zero (monic_X_sub_C y).ne_zero]
    simp
  · intro a ha
    simp [L,sub_eq_zero] at ha
    rcases ha with rfl | rfl <;> assumption
  intro z hz
  simp only [L,eval_mul,eval_sub,eval_X,eval_C,mul_one,pow_one,← h]
  field_simp
  ring

lemma multPow {p : ℂ[X]} (hp : p.Monic) (x : ℂ) (k : ℕ) :
    rootMultiplicity x (p^k) = rootMultiplicity x p * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul ((hp.pow k).mul hp).ne_zero,ih,Nat.mul_succ]


abbrev A (s : ℂ) := L s * L s
abbrev B (s : ℂ) := L (s*w) * L (s*w^2)

lemma gA {q : ℕ} {s : ℂ} (h : s^2 = q) : Good q 1 (A s) := by
  have hn := congrArg norm h
  rw [norm_pow,Complex.norm_natCast] at hn
  exact pair hn hn (by rw [← pow_two,h])

lemma gB {q : ℕ} {s : ℂ} (h : s^2 = q) : Good q 1 (B s) := by
  have hn := congrArg norm h
  rw [norm_pow,Complex.norm_natCast] at hn
  have hw : ‖w‖ = 1 := by
    rw [w, Complex.norm_exp]
    norm_num [Complex.div_ofNat_re]
  apply pair
  · rw [norm_mul,hw,mul_one,hn]
  · rw [norm_mul,norm_pow,hw,one_pow,mul_one,hn]
  · rw [mul_mul_mul_comm,← pow_two,h,show w*w^2 = w^3 by ring,prim.pow_eq_one,mul_one]

lemma expandB (s : ℂ) : B s = X^2 + C s * X + C s ^ 2 := by
  have h := congrArg (C : ℂ →+* ℂ[X]) rel
  simp only [map_add,map_pow,map_one,map_zero] at h
  unfold B L
  rw [map_mul,map_mul,map_pow]
  linear_combination (-C s*X+C s^2*(C w-1))*h

lemma counts {s : ℂ} (hs : s ≠ 0) :
    rootMultiplicity s (A s) = 2 ∧ rootMultiplicity (s*w) (A s) = 0 ∧
    rootMultiplicity (-s) (A s) = 0 ∧ rootMultiplicity s (B s) = 0 ∧
    rootMultiplicity (s*w) (B s) = 1 ∧ rootMultiplicity (-s) (B s) = 0 ∧
    rootMultiplicity (s*w) (A (-s)) = 0 ∧ rootMultiplicity (s*w) (B (-s)) = 0 := by
  have h1 := prim.ne_one (by decide)
  have h2 : w^2 ≠ 1 := by
    intro e
    apply h1
    calc
      w = w^2*w := by rw [e,one_mul]
      _ = 1 := prim.pow_eq_one
  have h3 : w ≠ -1 := by
    intro e
    apply h2
    rw [e]; norm_num
  have h4 : w^2 ≠ -1 := by
    intro e
    apply prim.ne_zero (by decide)
    linear_combination rel - e
  have h5 : w ≠ w^2 := by
    intro e
    apply h1
    apply mul_left_cancel₀ (prim.ne_zero (by decide))
    rw [mul_one,← pow_two,← e]
  have h6 : w ≠ -(w^2) := by
    intro e
    have : (1 : ℂ) = 0 := by linear_combination rel - e
    exact one_ne_zero this
  have n : -s ≠ s := fun h => hs (by linear_combination -h/2)
  have a : s*w ≠ s := fun h => h1 (mul_left_cancel₀ hs (h.trans (mul_one s).symm))
  have b : s*w^2 ≠ s := fun h => h2 (mul_left_cancel₀ hs (h.trans (mul_one s).symm))
  have c : s*w ≠ -s := fun h => h3 (mul_left_cancel₀ hs (by rw [h,mul_neg_one]))
  have d : s*w^2 ≠ -s := fun h => h4 (mul_left_cancel₀ hs (by rw [h,mul_neg_one]))
  have e : s*w ≠ s*w^2 := fun h => h5 (mul_left_cancel₀ hs h)
  have j : s*w ≠ -s*w := fun h => n (mul_right_cancel₀ (prim.ne_zero (by decide)) h.symm)
  have k : s*w ≠ -s*w^2 := fun h => h6 (mul_left_cancel₀ hs (by rw [h,mul_neg,neg_mul]))
  have lm (x y z : ℂ) : rootMultiplicity x (L y * L z) =
      (if x = y then 1 else 0) + (if x = z then 1 else 0) := by
    rw [rootMultiplicity_mul ((monic_X_sub_C y).mul (monic_X_sub_C z)).ne_zero]
    simp only [rootMultiplicity_X_sub_C]
  simp only [A,B,lm,if_neg a,if_neg n,if_neg a.symm,if_neg b.symm,
    if_neg e,if_neg c.symm,if_neg d.symm,if_neg c,if_neg j,if_neg k]
  decide


lemma combine {q g : ℕ} {p r : ℂ[X]} (hp : Good q g p) (hr : Good q g r)
    (i j : ℕ) (x : ℂ) :
    rootMultiplicity x (p^i*r^j) = rootMultiplicity x p * i + rootMultiplicity x r * j := by
  rw [rootMultiplicity_mul ((hp.1.pow i).mul (hr.1.pow j)).ne_zero,
    multPow hp.1,multPow hr.1]

lemma sqroot (q : ℕ) : (Real.sqrt q : ℂ)^2 = q := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)

lemma nonzero (q : ℕ) (hq : 1 ≤ q) : (Real.sqrt q : ℂ) ≠ 0 := by
  have : 0 < q := hq
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

end
end OMA.Aux_mo_363142

open OMA.Aux_mo_363142 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_363142.main := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro q i j p r hp hr
    rw [transfer, Polynomial.map_mul]
    exact (transfer.mp hp).mul (transfer.mp hr)
  · intro q g hq p hp
    have H := transfer.mp hp
    have h := constant H.1 H.2.1 (Nat.cast_ne_zero.mpr (by omega : q ≠ 0) : (q : ℂ) ≠ 0)
      H.2.2.2
    apply (Int.cast_injective (α := ℂ))
    simpa [f,eval_map,← coeff_zero_eq_eval_zero] using h
  · intro q g hq p hp
    have H := transfer.mp hp
    exact ⟨parity H.1.ne_zero (nonzero q hq) (sqroot q) H.2.2.2,
      parity H.1.ne_zero (neg_ne_zero.mpr (nonzero q hq)) ((neg_sq _).trans (sqroot q)) H.2.2.2⟩
  · intro q hq p
    simpa only [mul_one] using same q hq 1 (.inl rfl) p
  · intro m i j hm
    have hm' : 0 < m := hm
    have sq : (m : ℂ)^2 = ((m^2 : ℕ) : ℂ) := by push_cast; rfl
    have ha := gA sq
    have hb := gB sq
    obtain ⟨a,b,c,d,e,l,_,_⟩ := counts (Nat.cast_ne_zero.mpr hm'.ne' : (m : ℂ) ≠ 0)
    let p : ℤ[X] := (X - C (m : ℤ)) * (X - C (m : ℤ))
    let r : ℤ[X] := X^2 + C (m : ℤ)*X + C (m : ℤ)^2
    have hp : p.map f = A m := by simp [p,f,A,L]
    have hr : r.map f = B m := by simp [r,f,expandB]
    refine ⟨p^i*r^j,?_⟩
    rw [transfer]
    simp only [Polynomial.map_mul,Polynomial.map_pow,hp,hr,combine ha hb,a,b,c,d,e,l]
    exact ⟨by simpa only [one_mul] using (ha.power i).mul (hb.power j),
      by simp,by simp,by simp⟩
  · intro q i j hq
    let s : ℂ := Real.sqrt q
    have sq : s^2 = q := sqroot q
    have sn : (-s)^2 = q := by rw [neg_sq,sq]
    have ha := (gA sq).mul (gA sn)
    have hb := (gB sq).mul (gB sn)
    have hs : s ≠ 0 := nonzero q hq
    obtain ⟨a,b,_,d,e,_,j₁,j₂⟩ := counts hs
    obtain ⟨_,_,c,_,_,l,_,_⟩ := counts (neg_ne_zero.mpr hs)
    rw [neg_neg] at c l
    let p : ℤ[X] := (X^2 - C (q : ℤ))^2
    let r : ℤ[X] := X^4 + C (q : ℤ)*X^2 + C (q : ℤ)^2
    have hp : p.map f = A s * A (-s) := by
      simp only [p,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,
        Int.coe_castRingHom,Int.cast_natCast,← sq,map_pow,A,L,map_neg]
      ring
    have hr : r.map f = B s * B (-s) := by
      simp only [r,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
        Int.coe_castRingHom,Int.cast_natCast,← sq,map_pow,expandB,map_neg]
      ring
    refine ⟨p^i*r^j,?_⟩
    rw [transfer]
    simp only [Polynomial.map_mul,Polynomial.map_pow,hp,hr,combine ha hb,
      rootMultiplicity_mul ha.1.ne_zero,rootMultiplicity_mul hb.1.ne_zero,
      a,b,c,d,e,l,j₁,j₂,s]
    exact ⟨(ha.power i).mul (hb.power j),by simp,by simp⟩
  · intro q _ hq p
    exact same q hq w (.inr rfl) p


