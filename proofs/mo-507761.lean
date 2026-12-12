import OMAStatements.S_mo_507761
import Mathlib

-- Problem: mo-507761
-- Upstream: https://mathoverflow.net/questions/507761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_507761
open OMA.S_mo_507761 Polynomial Matrix
variable {k : Type*} [Field k] {R : Type*} [CommRing R]

lemma distinct (h : (2 : k) ≠ 0) :
    (1 : Matrix (Fin 2) (Fin 2) k) ≠ -1 ∧
    (1 : Matrix (Fin 2) (Fin 2) k) ≠ diagMix k ∧
    (-1 : Matrix (Fin 2) (Fin 2) k) ≠ diagMix k := by
  have hn : (1 : k) ≠ -1 := by
    intro e
    apply h
    linear_combination e
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact hn (by simpa using Matrix.ext_iff.mpr e 0 0)
  · intro e
    exact hn (by simpa [diagMix] using Matrix.ext_iff.mpr e 1 1)
  · intro e
    exact hn (by simpa [diagMix] using Matrix.ext_iff.mpr e.symm 0 0)

lemma classify (h : (2 : k) ≠ 0) (J : Matrix (Fin 2) (Fin 2) k) (hj : J * J = 1) :
    ∃ P P' : Matrix (Fin 2) (Fin 2) k,
      P * P' = 1 ∧ P' * P = 1 ∧
      (P' * J * P = 1 ∨ P' * J * P = -1 ∨ P' * J * P = diagMix k) := by
  have useP (P : Matrix (Fin 2) (Fin 2) k) (hp : P.det ≠ 0)
      (e : J * P = P * diagMix k) :
      ∃ P P' : Matrix (Fin 2) (Fin 2) k,
        P * P' = 1 ∧ P' * P = 1 ∧
        (P' * J * P = 1 ∨ P' * J * P = -1 ∨ P' * J * P = diagMix k) := by
    have hu := isUnit_iff_ne_zero.mpr hp
    refine ⟨P, P⁻¹, mul_nonsing_inv P hu, nonsing_inv_mul P hu, Or.inr (Or.inr ?_)⟩
    rw [mul_assoc, e, ← mul_assoc, nonsing_inv_mul P hu, one_mul]
  have a := Matrix.ext_iff.mpr hj 0 0
  have b := Matrix.ext_iff.mpr hj 0 1
  have c := Matrix.ext_iff.mpr hj 1 0
  have d := Matrix.ext_iff.mpr hj 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  by_cases hb : J 0 1 = 0
  · by_cases hc : J 1 0 = 0
    · simp [hb, hc] at a d
      have signs (x : k) (hx : x * x = 1) : x = 1 ∨ x = -1 := by
        exact sq_eq_one_iff.mp (by rw [sq, hx])
      rcases signs _ a with ha | ha <;> rcases signs _ d with hd | hd
      · refine ⟨1, 1, one_mul _, one_mul _, Or.inl ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      · refine ⟨1, 1, one_mul _, one_mul _, Or.inr (Or.inr ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd, diagMix]
      · apply useP !![0, 1; 1, 0]
        · simp [det_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, diagMix]
      · refine ⟨1, 1, one_mul _, one_mul _, Or.inr (Or.inl ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · apply useP !![J 0 0 + 1, J 0 0 - 1; J 1 0, J 1 0]
      · convert mul_ne_zero h hc using 1
        simp [det_fin_two]
        ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagMix]
      · linear_combination a
      · linear_combination a
      · linear_combination c
      · linear_combination c
  · apply useP !![J 0 1, J 0 1; J 1 1 + 1, J 1 1 - 1]
    · convert mul_ne_zero (neg_ne_zero.mpr h) hb using 1
      simp [det_fin_two]
      ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagMix]
    · linear_combination b
    · linear_combination b
    · linear_combination d
    · linear_combination d

lemma cmul (A B : Matrix (Fin 2) (Fin 2) R) :
    constMat (A * B) = constMat A * constMat B := Matrix.map_mul

lemma cone : constMat (1 : Matrix (Fin 2) (Fin 2) R) = 1 :=
  map_one (C.mapMatrix)

lemma cneg : constMat (-1 : Matrix (Fin 2) (Fin 2) R) = -1 :=
  by rw [show constMat (-1 : Matrix (Fin 2) (Fin 2) R) = -constMat 1 from map_neg C.mapMatrix _, cone]

lemma imul (A B : Matrix (Fin 2) (Fin 2) R[X]) :
    invMatrix (A * B) = invMatrix A * invMatrix B :=
  map_mul (eval₂RingHom (C : R →+* R[X]) (-X : R[X])).mapMatrix A B

lemma ione : invMatrix (1 : Matrix (Fin 2) (Fin 2) R[X]) = 1 :=
  map_one (eval₂RingHom (C : R →+* R[X]) (-X : R[X])).mapMatrix

lemma ic (A : Matrix (Fin 2) (Fin 2) R) : invMatrix (constMat A) = constMat A := by
  ext i j : 2
  simp [invMatrix, constMat, negSubst]

lemma zmul (A B : Matrix (Fin 2) (Fin 2) R[X]) :
    evalZero (A * B) = evalZero A * evalZero B :=
  map_mul (evalRingHom 0).mapMatrix A B

lemma zone : evalZero (1 : Matrix (Fin 2) (Fin 2) R[X]) = 1 :=
  map_one (evalRingHom 0).mapMatrix

lemma zi (A : Matrix (Fin 2) (Fin 2) R[X]) : evalZero (invMatrix A) = evalZero A := by
  ext i j
  change eval 0 ((A i j).comp (-X)) = _
  simp [eval_comp, evalZero]

lemma splitPoly (p : k[X]) : ∃ a b : k[X], p = sqSubst a + X * sqSubst b := by
  let f : k[X] →+* k[X] := eval₂RingHom C (X ^ 2)
  change ∃ a b, p = f a + X * f b
  have fc (x : k) : f (C x) = C x := by simp [f]
  have fx : f X = X ^ 2 := by simp [f]
  induction p using Polynomial.induction_on with
  | C x => exact ⟨C x, 0, by simp [fc]⟩
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [map_add, map_add]
    ring
  | monomial n x ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨X*b,a,?_⟩
    rw [pow_succ, ← mul_assoc, e, map_mul, fx]
    ring

lemma ns (a : k[X]) : negSubst (sqSubst a) = sqSubst a := by
  change (a.comp (X ^ 2)).comp (-X) = a.comp (X ^ 2)
  rw [comp_assoc, pow_comp, X_comp, neg_sq]

lemma noX (a : k[X]) : negSubst (X * sqSubst a) = -(X * sqSubst a) := by
  change eval₂RingHom C (-X) (X * sqSubst a) = _
  rw [map_mul]
  change negSubst X * negSubst (sqSubst a) = _
  rw [ns]
  simp [negSubst]

lemma parity (h : (2 : k) ≠ 0) (p : k[X]) :
    (negSubst p = p ↔ ∃ a, p = sqSubst a) ∧
    (negSubst p = -p ↔ ∃ b, p = X * sqSubst b) := by
  obtain ⟨a,b,rfl⟩ := splitPoly p
  have ht : (2 : k[X]) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h
  have e : negSubst (sqSubst a + X * sqSubst b) = sqSubst a - X * sqSubst b := by
    rw [show ∀ x y : k[X], negSubst (x+y) = negSubst x + negSubst y from
      fun x y => map_add (eval₂RingHom (C : k →+* k[X]) (-X : k[X])) x y, ns, noX, sub_eq_add_neg]
  constructor
  · constructor
    · rw [e]
      intro he
      refine ⟨a, ?_⟩
      apply mul_left_cancel₀ ht
      linear_combination -he
    · rintro ⟨q, eq⟩
      rw [eq, ns]
  · constructor
    · rw [e]
      intro he
      refine ⟨b, ?_⟩
      apply mul_left_cancel₀ ht
      linear_combination he
    · rintro ⟨q, eq⟩
      rw [eq, noX]

lemma allEntries (M : Matrix (Fin 2) (Fin 2) k[X]) (f : k[X] → k[X]) :
    (∀ i j, ∃ a, M i j = f a) ↔ ∃ N : Matrix (Fin 2) (Fin 2) k[X], M = N.map f := by
  constructor
  · intro hm
    choose N hn using hm
    exact ⟨Matrix.of N, Matrix.ext hn⟩
  · rintro ⟨N,rfl⟩ i j
    exact ⟨N i j,rfl⟩

lemma evenMat (h : (2 : k) ≠ 0) (M : Matrix (Fin 2) (Fin 2) k[X]) :
    invMatrix M = M ↔ ∃ N : Matrix (Fin 2) (Fin 2) k[X], M = N.map sqSubst := by
  rw [← allEntries, ← Matrix.ext_iff]
  simp only [invMatrix, Matrix.map_apply, fun p => (parity h p).1]

lemma oddMat (h : (2 : k) ≠ 0) (M : Matrix (Fin 2) (Fin 2) k[X]) :
    invMatrix M = -M ↔ ∃ N : Matrix (Fin 2) (Fin 2) k[X],
      M = N.map (fun p => X * sqSubst p) := by
  rw [← allEntries, ← Matrix.ext_iff]
  simp only [invMatrix, Matrix.map_apply, Matrix.neg_apply, fun p => (parity h p).2]

lemma mixM (h : (2 : k) ≠ 0) (M : Matrix (Fin 2) (Fin 2) k[X]) :
    IsEquivMap (diagMix k) M ↔
      ∃ N : Matrix (Fin 2) (Fin 2) k[X],
        (∀ j, M 0 j = sqSubst (N 0 j)) ∧
        (∀ j, M 1 j = X * sqSubst (N 1 j)) := by
  unfold IsEquivMap
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two,
    fun p => (parity h p).1, fun p => (parity h p).2]
  constructor
  · rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨⟨c,hc⟩,⟨d,hd⟩⟩⟩
    exact ⟨!![a,b;c,d],⟨ha,hb⟩,⟨hc,hd⟩⟩
  · rintro ⟨N,⟨ha,hb⟩,⟨hc,hd⟩⟩
    exact ⟨⟨⟨_,ha⟩,⟨_,hb⟩⟩,⟨⟨_,hc⟩,⟨_,hd⟩⟩⟩

lemma mixG (h : (2 : k) ≠ 0) (g : Matrix (Fin 2) (Fin 2) k[X]) :
    IsEquivGauge (diagMix k) g ↔
      ∃ N : Matrix (Fin 2) (Fin 2) k[X],
        g 0 0 = sqSubst (N 0 0) ∧ g 1 1 = sqSubst (N 1 1) ∧
        g 0 1 = X * sqSubst (N 0 1) ∧ g 1 0 = X * sqSubst (N 1 0) := by
  unfold IsEquivGauge
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_two, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two,
    fun p => (parity h p).1, fun p => (parity h p).2]
  constructor
  · rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨⟨c,hc⟩,⟨d,hd⟩⟩⟩
    exact ⟨!![a,b;c,d],ha,hd,hb,hc⟩
  · rintro ⟨N,ha,hd,hb,hc⟩
    exact ⟨⟨⟨_,ha⟩,⟨_,hb⟩⟩,⟨⟨_,hc⟩,⟨_,hd⟩⟩⟩

lemma gauge (J : Matrix (Fin 2) (Fin 2) R) (hj : J * J = 1) :
      IsEquivGauge J 1 ∧
      (∀ g1 g2, IsEquivGauge J g1 → IsEquivGauge J g2 → IsEquivGauge J (g1 * g2)) ∧
      (∀ g M, IsEquivGauge J g → IsEquivMap J M → IsEquivMap J (g * M)) ∧
      (∀ P P' : Matrix (Fin 2) (Fin 2) R, P * P' = 1 → P' * P = 1 →
        (∀ g, IsEquivGauge J g →
          IsEquivGauge (P' * J * P) (constMat P' * g * constMat P)) ∧
        (∀ M, IsEquivMap J M →
          IsEquivMap (P' * J * P) (constMat P' * M))) := by
  have cancel (A B : Matrix (Fin 2) (Fin 2) R) (e : A * B = 1)
      (x : Matrix (Fin 2) (Fin 2) R[X]) : constMat A * (constMat B * x) = x := by
    rw [← mul_assoc, ← cmul, e, cone, one_mul]
  unfold IsEquivGauge IsEquivMap
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ione, mul_one, ← cmul, hj, cone]
  · intro a b ha hb
    simp only [imul, ha, hb, mul_assoc, cancel J J hj]
  · intro g M hg hm
    simp only [imul, hg, hm, mul_assoc, cancel J J hj]
  · intro P Q e _
    constructor
    · intro g hg
      simp only [imul, ic, hg, cmul, mul_assoc, cancel P Q e]
    · intro M hm
      simp only [imul, ic, hm, cmul, mul_assoc, cancel P Q e]

lemma injBool {A : Type*} [One A] (x : A) :
    Function.Injective (fun b : Bool => if b then x else 1) ↔ x ≠ 1 := by
  constructor
  · intro hi e
    have := @hi true false (by simp [e])
    contradiction
  · intro hn a b he
    cases a <;> cases b <;> simp_all [Ne.symm hn]

lemma conjugate {A : Type*} [Monoid A] (g t c : A) (e : g*t = 1) (f : t*g = 1) :
    g*c*t ≠ 1 ↔ c ≠ 1 := by
  apply not_congr
  constructor
  · intro he
    have eq := congrArg (fun x => t*x*g) he
    rwa [← mul_assoc, ← mul_assoc, f, one_mul, mul_assoc, f, mul_one, mul_one, f] at eq
  · rintro rfl
    rwa [mul_one]

end OMA.Aux_mo_507761

open OMA.S_mo_507761 OMA.Aux_mo_507761

theorem OMA.solution : type_of% @OMA.S_mo_507761.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ h
    refine ⟨classify h, ?_⟩
    intro P Q _ e
    simpa only [mul_one, mul_neg, neg_mul, e] using distinct h
  · intro R _ J hj
    exact gauge J hj
  · intro k _ h
    refine ⟨?_, ?_, ?_, ?_, mixM h, mixG h⟩
    · intro M
      simpa only [IsEquivMap, cone, one_mul] using evenMat h M
    · intro g
      simpa only [IsEquivGauge, cone, one_mul, mul_one] using evenMat h g
    · intro M
      simpa only [IsEquivMap, cneg, neg_mul, one_mul] using oddMat h M
    · intro g
      simpa only [IsEquivGauge, cneg, neg_mul, one_mul, mul_neg, mul_one, neg_neg] using evenMat h g
  · intro k _ h
    refine ⟨?_, (distinct h).2.1.symm, (distinct h).1.symm⟩
    intro c M hc hm
    have ec := congrArg evalZero hc
    have em := congrArg evalZero hm
    rw [zmul, zi, zone] at ec
    rw [zi, zmul] at em
    refine ⟨ec, em.symm, injBool _, ?_⟩
    intro g t e f
    rw [zmul, zmul, zi]
    refine ⟨rfl, conjugate _ _ _ ?_ ?_⟩
    · rw [← zmul, e, zone]
    · rw [← zmul, f, zone]
