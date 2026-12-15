import OMAStatements.S_mo_322510
import Mathlib

-- Problem: mo-322510
-- Upstream: https://mathoverflow.net/questions/322510
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_322510
open OMA.S_mo_322510 TropZ Polynomial

lemma ta (x y : TropZ) : tropAdd x y = tropAdd y x := by
  cases x <;> cases y <;> simp [tropAdd, max_comm]
lemma taa (x y z : TropZ) : tropAdd (tropAdd x y) z = tropAdd x (tropAdd y z) := by
  cases x <;> cases y <;> cases z <;> simp [tropAdd, max_assoc]
lemma tm (x y : TropZ) : tropMul x y = tropMul y x := by
  cases x <;> cases y <;> simp [tropMul, add_comm]
lemma tmm (x y z : TropZ) : tropMul (tropMul x y) z = tropMul x (tropMul y z) := by
  cases x <;> cases y <;> cases z <;> simp [tropMul, add_assoc]
lemma td (x y z : TropZ) : tropMul x (tropAdd y z) =
    tropAdd (tropMul x y) (tropMul x z) := by
  cases x <;> cases y <;> cases z <;> simp [tropMul, tropAdd]
lemma dt (x y z : TropZ) : tropMul (tropAdd x y) z =
    tropAdd (tropMul x z) (tropMul y z) := by rw [tm, td, tm z x, tm z y]
lemma tal (x y z : TropZ) : tropAdd x (tropAdd y z) = tropAdd y (tropAdd x z) := by
  rw [← taa, ta x, taa]
lemma az (x : TropZ) : tropAdd x negInf = x := by cases x <;> rfl
lemma mz (x : TropZ) : tropMul x negInf = negInf := by cases x <;> rfl
lemma mo (x : TropZ) : tropMul (fin 0) x = x := by cases x <;> simp [tropMul]
lemma mc (x y : SymTropZ) : symTropMul x y = symTropMul y x := by
  simp [symTropMul, tm, ta]
lemma ld (x y z : SymTropZ) : symTropMul x (symTropAdd y z) =
    symTropAdd (symTropMul x y) (symTropMul x z) := by
  simp only [symTropMul, symTropAdd, td, taa, tal]

section
local instance : Zero SymTropZ := ⟨symTropZero⟩
local instance : One SymTropZ := ⟨symTropOne⟩
local instance : Add SymTropZ := ⟨symTropAdd⟩
local instance : Mul SymTropZ := ⟨symTropMul⟩
lemma om (x : SymTropZ) : symTropMul symTropOne x = x := by
  simp only [symTropMul, symTropOne, mo, show ∀ a, tropMul negInf a = negInf from fun _ => rfl, az]
abbrev sr : CommSemiring SymTropZ where
  add := symTropAdd
  mul := symTropMul
  zero := symTropZero
  one := symTropOne
  nsmul := nsmulRec
  add_assoc x y z := by change symTropAdd (symTropAdd x y) z = symTropAdd x (symTropAdd y z); simp only [symTropAdd, taa]
  add_comm x y := by change symTropAdd x y = symTropAdd y x; simp only [symTropAdd, ta]
  zero_add x := rfl
  add_zero x := by change symTropAdd x symTropZero = x; simp [symTropAdd, symTropZero, az]
  mul_comm := mc
  mul_assoc x y z := by change symTropMul (symTropMul x y) z = symTropMul x (symTropMul y z); simp only [symTropMul, dt, td, tmm, taa, tal, ta]
  one_mul := om
  mul_one x := by change symTropMul x symTropOne = x; rw [mc, om]
  zero_mul x := rfl
  mul_zero x := by change symTropMul x symTropZero = _; rw [mc]; rfl
  left_distrib := ld
  right_distrib x y z := by
    change symTropMul (symTropAdd x y) z = symTropAdd (symTropMul x z) (symTropMul y z)
    rw [mc, ld, mc z x, mc z y]

end
local instance : CommSemiring SymTropZ := sr
def sn : NegSemiring SymTropZ where
  negMap := symTropNeg
  negMap_zero := rfl
  negMap_add _ _ := rfl
  negMap_mul_left x y := by
    change symTropNeg (symTropMul x y) = symTropMul (symTropNeg x) y
    simp only [symTropNeg, symTropMul, ta]
  negMap_negMap _ := rfl

lemma bal (x : SymTropZ) : IsSurpassingZero sn x ↔ x.pos = x.neg := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ta c.pos c.neg
  · intro h
    refine ⟨⟨x.pos, negInf⟩, ?_⟩
    change x = symTropAdd ⟨x.pos, negInf⟩ ⟨negInf, x.pos⟩
    cases x
    simp_all [symTropAdd, az]
    rfl

section
variable {R : Type} [CommSemiring R] (N : NegSemiring R)
lemma nr (a b : R) : N.negMap (a * b) = a * N.negMap b := by
  rw [mul_comm, N.negMap_mul_left, mul_comm]
lemma reflS (a : R) : surpasses N a a := ⟨0, by simp [quasiZero, N.negMap_zero]⟩
lemma transS {a b c : R} (h : surpasses N a b) (g : surpasses N b c) :
    surpasses N a c := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := g
  exact ⟨u + v, by simp only [quasiZero, N.negMap_add]; ac_rfl⟩
lemma plusS {a b c d : R} (h : surpasses N a b) (g : surpasses N c d) :
    surpasses N (a+c) (b+d) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := g
  exact ⟨u + v, by simp only [quasiZero, N.negMap_add]; ac_rfl⟩
lemma timesS (r : R) {a b : R} (h : surpasses N a b) :
    surpasses N (r*a) (r*b) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨r*u, by simp only [quasiZero, mul_add, nr]⟩
lemma negS {a b : R} (h : surpasses N a b) :
    surpasses N (N.negMap a) (N.negMap b) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨N.negMap u, by simp only [quasiZero, N.negMap_add]⟩
end

section
variable {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
lemma scale (A : Mat n R) : matNeg N A = N.negMap 1 • A := by
  ext i j
  change N.negMap (A i j) = N.negMap 1 * A i j
  rw [← N.negMap_mul_left, one_mul]
lemma mla (A B : Mat n R) : matNeg N (A+B) = matNeg N A + matNeg N B :=
  (matNegModule N n).negM_add A B
lemma mll (A : Mat n R) : matNeg N (matNeg N A) = A :=
  (matNegModule N n).negM_negM A
lemma mlm (A B : Mat n R) : matNeg N A * B = matNeg N (A*B) := by
  rw [scale, scale, smul_mul_assoc]
lemma mrm (A B : Mat n R) : A * matNeg N B = matNeg N (A*B) := by
  rw [scale, scale, mul_smul_comm]
lemma arrange {T : Type} [AddCommMonoid T] (a b c d e f u v w x y z : T) :
    (d + u + (y + c)) + (e + v + (z + a)) + (f + w + (x + b)) =
      (a+b+c+d+e+f) + (u+v+w+x+y+z) := by ac_rfl
lemma jac (A B C : Mat n R) :
    surpassesM (matNegModule N n) 0
      (matBracket N A (matBracket N B C) + matBracket N B (matBracket N C A) +
        matBracket N C (matBracket N A B)) := by
  refine ⟨A*(C*B) + B*(A*C) + C*(B*A) + A*(B*C) + B*(C*A) + C*(A*B), ?_⟩
  simp only [quasiZeroM, matNegModule, matBracket, mul_add, add_mul, mrm, mlm, mla,
    mll, mul_assoc, zero_add]
  exact arrange _ _ _ _ _ _ _ _ _ _ _ _
end

def rel (x y : SymTropZ) := ∃ c, y = symTropAdd x (symTropAdd c (symTropNeg c))
lemma same (x : SymTropZ) : rel x x := reflS sn x
lemma small (p q : ℤ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (h : p.natDegree < q.natDegree) :
    rel (polyTropLift (p+q)) (symTropAdd (polyTropLift p) (polyTropLift q)) := by
  have lc := leadingCoeff_add_of_degree_lt (degree_lt_degree h)
  have hn : p+q ≠ 0 := by
    rw [← leadingCoeff_ne_zero, lc, leadingCoeff_ne_zero]
    exact hq
  have e : polyTropLift (p+q) = polyTropLift q := by
    simp [polyTropLift, hn, hq, lc, natDegree_add_eq_right_of_natDegree_lt h]
  rw [e]
  have le : (p.natDegree : ℤ) ≤ q.natDegree := by omega
  simp only [polyTropLift, if_neg hp, if_neg hq]
  by_cases a : 0 < p.leadingCoeff <;> by_cases b : 0 < q.leadingCoeff <;>
    simp only [a, b, ↓reduceIte] <;>
    first
    | simp [symTropAdd, tropAdd, max_eq_right le]; apply same
    | refine ⟨⟨fin p.natDegree, negInf⟩, ?_⟩; simp [symTropAdd, symTropNeg, tropAdd, max_eq_left le]

lemma equalD (p q : ℤ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (h : p.natDegree = q.natDegree) :
    rel (polyTropLift (p+q)) (symTropAdd (polyTropLift p) (polyTropLift q)) := by
  have a := leadingCoeff_ne_zero.mpr hp
  have b := leadingCoeff_ne_zero.mpr hq
  have ghost : rel (polyTropLift (p+q)) ⟨fin q.natDegree, fin q.natDegree⟩ := by
    have le : ((p+q).natDegree : ℤ) ≤ q.natDegree := by
      exact_mod_cast (show (p+q).natDegree ≤ q.natDegree by
        simpa [h] using natDegree_add_le p q)
    refine ⟨⟨fin q.natDegree, negInf⟩, ?_⟩
    unfold polyTropLift
    split_ifs <;> simp [symTropAdd, symTropZero, symTropNeg, tropAdd, max_eq_right le]
  have eqd : p.degree = q.degree := by rw [degree_eq_natDegree hp, degree_eq_natDegree hq, h]
  by_cases s : (0 < p.leadingCoeff ↔ 0 < q.leadingCoeff)
  · have nz : p.leadingCoeff + q.leadingCoeff ≠ 0 := by omega
    have lc := leadingCoeff_add_of_degree_eq eqd nz
    have nd : (p+q).natDegree = q.natDegree := natDegree_eq_of_degree_eq (by
      rw [degree_add_eq_of_leadingCoeff_add_ne_zero nz, eqd, max_self])
    have hn : p+q ≠ 0 := leadingCoeff_ne_zero.mp (lc.symm ▸ nz)
    have t : 0 < p.leadingCoeff + q.leadingCoeff ↔ 0 < q.leadingCoeff := by omega
    by_cases c : 0 < q.leadingCoeff <;>
      simp [polyTropLift, hn, hp, hq, lc, t, s, c, h, nd, symTropAdd, tropAdd] <;> apply same
  · have t : 0 < p.leadingCoeff ↔ ¬ 0 < q.leadingCoeff := by omega
    by_cases c : 0 < q.leadingCoeff <;>
      simpa [polyTropLift, hp, hq, t, c, h, symTropAdd, tropAdd] using ghost

lemma padd (p q : ℤ[X]) :
    rel (polyTropLift (p+q)) (symTropAdd (polyTropLift p) (polyTropLift q)) := by
  have comm (x y : SymTropZ) : symTropAdd x y = symTropAdd y x := add_comm x y
  by_cases hp : p = 0
  · rw [hp, zero_add, show polyTropLift 0 = symTropZero by simp [polyTropLift]]
    exact same _
  by_cases hq : q = 0
  · rw [hq, add_zero, comm, show polyTropLift 0 = symTropZero by simp [polyTropLift]]
    exact same _
  rcases lt_trichotomy p.natDegree q.natDegree with h|h|h
  · exact small p q hp hq h
  · exact equalD p q hp hq h
  · rw [add_comm, comm]
    exact small q p hq hp h

lemma pmul (p q : ℤ[X]) :
    polyTropLift (p*q) = symTropMul (polyTropLift p) (polyTropLift q) := by
  by_cases hp : p = 0
  · simp [hp, polyTropLift, symTropZero, symTropMul, tropMul, tropAdd]
  by_cases hq : q = 0
  · rw [mc]
    simp [hq, polyTropLift, symTropZero, symTropMul, tropMul, tropAdd]
  have a := leadingCoeff_ne_zero.mpr hp
  have b := leadingCoeff_ne_zero.mpr hq
  simp only [polyTropLift, if_neg hp, if_neg hq, if_neg (mul_ne_zero hp hq),
    leadingCoeff_mul, natDegree_mul hp hq, Nat.cast_add, mul_pos_iff]
  split_ifs <;> first | rfl | omega

lemma pneg (p : ℤ[X]) : polyTropLift (-p) = symTropNeg (polyTropLift p) := by
  by_cases hp : p = 0
  · simp [hp, polyTropLift, symTropNeg, symTropZero]
  have a := leadingCoeff_ne_zero.mpr hp
  simp only [polyTropLift, neg_eq_zero, if_neg hp, leadingCoeff_neg, natDegree_neg]
  split_ifs <;> first | rfl | omega

section
variable {K R : Type} [CommRing K] [CommSemiring R] {N : NegSemiring R}
  {ν : K → R} (h : IsNegLift K N ν)
include h
lemma liftList (L : List K) : surpasses N (ν L.sum) (L.map ν).sum := by
  induction L with
  | nil => simp only [List.sum_nil, List.map_nil, h.1]; exact reflS N _
  | cons x l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact transS N (h.2.2.2.2 _ _) (plusS N (reflS N _) ih)
lemma liftSum {ι : Type} (s : Finset ι) (f : ι → K) :
    surpasses N (ν (∑ i ∈ s, f i)) (∑ i ∈ s, ν (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, h.1]; exact reflS N _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact transS N (h.2.2.2.2 _ _) (plusS N (reflS N _) ih)
lemma entry {n : ℕ} (A B : Mat n K) (i j : Fin n) :
    surpasses N (ν ((A*B) i j)) ((mapMat ν A * mapMat ν B) i j) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simpa only [h.2.2.1, mapMat] using liftSum h Finset.univ (fun k => A i k * B k j)
omit h in
lemma assemble {n : ℕ} {A B : Mat n R} (g : ∀ i j, surpasses N (A i j) (B i j)) :
    surpassesM (matNegModule N n) A B := by
  unfold surpasses at g
  choose c hc using g
  exact ⟨Matrix.of c, Matrix.ext fun i j => hc i j⟩
end

end OMA.Aux_mo_322510
open OMA.S_mo_322510 OMA.Aux_mo_322510

theorem OMA.solution : type_of% @OMA.S_mo_322510.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ N
    refine ⟨nr N, ?_, reflS N, fun _ _ _ => transS N, fun _ _ _ _ => plusS N,
      fun r _ _ => timesS N r, fun _ _ => negS N, reflS N 0, ?_, ?_⟩
    · intro a b
      rw [← N.negMap_mul_left, ← nr, N.negMap_negMap]
    · intro a b ha hb
      simpa only [IsSurpassingZero, zero_add] using plusS N ha hb
    · intro r a ha
      simpa only [IsSurpassingZero, mul_zero] using timesS N r ha
  · intro K _ a b
    simp [IsSurpassingZero, surpasses, quasiZero, ringNegSemiring, eq_comm]
  · refine ⟨sr, sn, rfl, rfl, rfl, rfl, rfl, bal, ⟨symTropOne, rfl⟩, ?_⟩
    decide
  · intro R _ N M _ _ NM br h x y
    obtain ⟨l,r,_,_,_,_,alt,_⟩ := h
    obtain ⟨u, hu⟩ := alt x
    obtain ⟨v, hv⟩ := alt y
    refine ⟨br (x+y) (x+y), ⟨u+v, ?_⟩, alt _⟩
    rw [l, r, r, hu, hv]
    simp only [zero_add, quasiZeroM, NM.negM_add]
    ac_rfl
  · intro K _ M _ _ br
    simp only [IsLieSemialgebra, surpassesM, quasiZeroM, ringNegModule, add_neg_cancel,
      zero_add, exists_const_iff, and_iff_right (inferInstance : Nonempty M)]
    constructor
    · rintro ⟨a,b,c,d,_,_,e,f⟩
      exact ⟨a,b,c,d,e,f⟩
    · rintro ⟨a,b,c,d,e,f⟩
      refine ⟨a,b,c,d,?_,?_,e,f⟩
      · intro x y
        simpa using c (-1) x y
      · intro x y
        simpa using d (-1) x y
  · intro R _ N n
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,jac N⟩, ?_⟩
    · intros
      simp only [matBracket, add_mul, mul_add, mla, add_add_add_comm]
    · intros
      simp only [matBracket, add_mul, mul_add, mla, add_add_add_comm]
    · intros
      simp only [matBracket, smul_mul_assoc, mul_smul_comm, scale, smul_add]
      rw [smul_comm (N.negMap 1)]
    · intros
      simp only [matBracket, smul_mul_assoc, mul_smul_comm, scale, smul_add]
      rw [smul_comm (N.negMap 1)]
    · intros
      simp only [matNegModule, matBracket, mlm, mrm, mla]
    · intros
      simp only [matNegModule, matBracket, mlm, mrm, mla]
    · intro A
      exact ⟨A*A, (zero_add _).symm⟩
    · intro A B
      refine ⟨A*B+B*A, ?_⟩
      simp only [matNegModule, matBracket, quasiZeroM, zero_add, mla]
      ac_rfl
  · intro K _ R _ N ν h
    refine ⟨liftList h, ?_, ?_⟩
    · intro L hl
      simpa only [IsSurpassingZero, hl, h.1] using liftList h L
    · intro n A B
      refine ⟨assemble (entry h A B), assemble ?_⟩
      intro i j
      change surpasses N (ν ((A*B - B*A) i j)) _
      rw [Matrix.sub_apply, sub_eq_add_neg]
      apply transS N (h.2.2.2.2 _ _)
      rw [h.2.2.2.1]
      exact plusS N (entry h A B i j) (negS N (entry h B A i j))
  · intro inst N ha hm hz ho hn
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change polyTropLift 0 = inst.zero
      simp [hz, polyTropLift]
    · change polyTropLift 1 = inst.one
      simp [ho, polyTropLift, symTropOne]
    · intro p q
      change _ = inst.mul _ _
      rw [hm, pmul]
    · intro p
      rw [hn, pneg]
    · intro p q
      obtain ⟨c, hc⟩ := padd p q
      refine ⟨c, ?_⟩
      change inst.add _ _ = inst.add _ (inst.add c (N.negMap c))
      rw [ha, hn]
      exact hc
    · simp [polyTropLift]
    · rw [pneg]
      simp [polyTropLift, symTropAdd, symTropNeg, symTropZero, tropAdd]
