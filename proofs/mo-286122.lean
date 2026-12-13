import OMAStatements.S_mo_286122
import Mathlib

-- Problem: mo-286122
-- Upstream: https://mathoverflow.net/questions/286122
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_286122
namespace OMA.Aux_mo_286122
variable {n : Nat}

lemma addE (p q : Poly n) (x : Fin n → Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  unfold polyAdd
  induction p with
  | nil => simp [polyEval]
  | cons t p ih => cases t; simp [polyEval, ih, add_assoc]

lemma negE (p : Poly n) (x : Fin n → Int) :
    polyEval (polyNeg p) x = -polyEval p x := by
  unfold polyNeg
  induction p with
  | nil => simp [polyEval]
  | cons t p ih => cases t; simp [polyEval, ih]; ring

lemma subE (p q : Poly n) (x : Fin n → Int) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  rw [polySub, addE, negE, sub_eq_add_neg]

lemma monoE (p q : List (Fin n)) (x : Fin n → Int) :
    evalMono x (p ++ q) = evalMono x p * evalMono x q := by
  induction p <;> simp_all [evalMono, mul_assoc]

lemma termE (t : Int × List (Fin n)) (q : Poly n) (x : Fin n → Int) :
    polyEval (polyMulTerm t q) x = t.1 * evalMono x t.2 * polyEval q x := by
  unfold polyMulTerm
  induction q with
  | nil => simp [polyEval]
  | cons s q ih => cases s; simp [polyEval, ih, monoE]; ring

lemma mulE (p q : Poly n) (x : Fin n → Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons t p ih => cases t; rw [polyMul, addE, termE, ih, polyEval, add_mul]

lemma rootE (a b : Fin n) (x : Fin n → Int) :
    polyEval (polyRoot a b) x = x a - x b := by
  simp [polyRoot, polyEval, evalMono, sub_eq_add_neg]

lemma oneE (x : Fin n → Int) : polyEval polyOne x = 1 := by rfl
lemma zeroE (x : Fin n → Int) : polyEval polyZero x = 0 := by rfl

lemma enumerate (w : Perm 3) : ∃ k, w = s3Perm k := by
  have inj : Function.Injective w.toFun := Function.LeftInverse.injective w.left_inv
  have table : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ k, (s3Perm k).toFun 0 = a ∧ (s3Perm k).toFun 1 = b ∧ (s3Perm k).toFun 2 = c := by
    decide
  obtain ⟨k, ha, hb, hc⟩ := table (w.toFun 0) (w.toFun 1) (w.toFun 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have e : w.toFun = (s3Perm k).toFun := by
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  have d : w.invFun = (s3Perm k).invFun := by
    funext i
    apply inj
    rw [w.right_inv, e, (s3Perm k).right_inv]
  refine ⟨k, ?_⟩
  generalize s3Perm k = v at *
  cases w; cases v; congr

lemma same (a b : Fin n) (p : Poly n) : RootDivides a b (polySub p p) := by
  exact ⟨polyZero, fun x => by rw [subE, zeroE, sub_self, mul_zero]⟩

lemma edge0 (l : Fin 6) (i j : Fin 3) (a : i.val < j.val)
    (b : j.val ≤ (hPerm3.val i).val) :
    RootDivides ((s3Perm l).toFun i) ((s3Perm l).toFun j)
      (polySub (bbClass3 0 (s3Perm l)) (bbClass3 0 ((s3Perm l).mulSwap i j))) := by
  have pairs : ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases l
    · exact same 0 1 polyOne
    · exact same 1 0 polyOne
    · exact same 0 2 polyOne
    · exact same 1 2 polyOne
    · exact same 2 0 polyOne
    · exact same 2 1 polyOne
  · fin_cases l
    · exact same 1 2 polyOne
    · exact same 0 2 polyOne
    · exact same 2 1 polyOne
    · exact same 2 0 polyOne
    · exact same 0 1 polyOne
    · exact same 1 0 polyOne
lemma edge1 (l : Fin 6) (i j : Fin 3) (a : i.val < j.val)
    (b : j.val ≤ (hPerm3.val i).val) :
    RootDivides ((s3Perm l).toFun i) ((s3Perm l).toFun j)
      (polySub (bbClass3 1 (s3Perm l)) (bbClass3 1 ((s3Perm l).mulSwap i j))) := by
  have pairs : ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases l
    · change RootDivides (0 : Fin 3) 1 (polySub polyZero (polyRoot 1 0))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (1 : Fin 3) 0 (polySub (polyRoot 1 0) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · exact same 0 2 polyZero
    · change RootDivides (1 : Fin 3) 2 (polySub (polyRoot 1 2) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · exact same 2 0 polyZero
    · change RootDivides (2 : Fin 3) 1 (polySub polyZero (polyRoot 1 2))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
  · fin_cases l
    · exact same 1 2 polyZero
    · change RootDivides (0 : Fin 3) 2 (polySub (polyRoot 1 0) (polyRoot 1 2))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
    · exact same 2 1 polyZero
    · change RootDivides (2 : Fin 3) 0 (polySub (polyRoot 1 2) (polyRoot 1 0))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
    · exact same 0 1 polyZero
    · exact same 1 0 polyZero
lemma edge2 (l : Fin 6) (i j : Fin 3) (a : i.val < j.val)
    (b : j.val ≤ (hPerm3.val i).val) :
    RootDivides ((s3Perm l).toFun i) ((s3Perm l).toFun j)
      (polySub (bbClass3 2 (s3Perm l)) (bbClass3 2 ((s3Perm l).mulSwap i j))) := by
  have pairs : ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases l
    · exact same 0 1 polyZero
    · exact same 1 0 polyZero
    · change RootDivides (0 : Fin 3) 2 (polySub (polyRoot 2 1) (polyRoot 0 1))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
    · exact same 1 2 polyZero
    · change RootDivides (2 : Fin 3) 0 (polySub (polyRoot 0 1) (polyRoot 2 1))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
    · exact same 2 1 polyZero
  · fin_cases l
    · change RootDivides (1 : Fin 3) 2 (polySub polyZero (polyRoot 2 1))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · exact same 0 2 polyZero
    · change RootDivides (2 : Fin 3) 1 (polySub (polyRoot 2 1) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · exact same 2 0 polyZero
    · change RootDivides (0 : Fin 3) 1 (polySub (polyRoot 0 1) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (1 : Fin 3) 0 (polySub polyZero (polyRoot 0 1))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
lemma edge3 (l : Fin 6) (i j : Fin 3) (a : i.val < j.val)
    (b : j.val ≤ (hPerm3.val i).val) :
    RootDivides ((s3Perm l).toFun i) ((s3Perm l).toFun j)
      (polySub (bbClass3 3 (s3Perm l)) (bbClass3 3 ((s3Perm l).mulSwap i j))) := by
  have pairs : ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases l
    · exact same 0 1 polyZero
    · exact same 1 0 polyZero
    · exact same 0 2 polyZero
    · change RootDivides (1 : Fin 3) 2 (polySub (polyRoot 2 0) (polyRoot 1 0))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
    · exact same 2 0 polyZero
    · change RootDivides (2 : Fin 3) 1 (polySub (polyRoot 1 0) (polyRoot 2 0))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
  · fin_cases l
    · exact same 1 2 polyZero
    · change RootDivides (0 : Fin 3) 2 (polySub polyZero (polyRoot 2 0))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · exact same 2 1 polyZero
    · change RootDivides (2 : Fin 3) 0 (polySub (polyRoot 2 0) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (0 : Fin 3) 1 (polySub polyZero (polyRoot 1 0))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (1 : Fin 3) 0 (polySub (polyRoot 1 0) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
lemma edge4 (l : Fin 6) (i j : Fin 3) (a : i.val < j.val)
    (b : j.val ≤ (hPerm3.val i).val) :
    RootDivides ((s3Perm l).toFun i) ((s3Perm l).toFun j)
      (polySub (bbClass3 4 (s3Perm l)) (bbClass3 4 ((s3Perm l).mulSwap i j))) := by
  have pairs : ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases l
    · exact same 0 1 polyZero
    · exact same 1 0 polyZero
    · change RootDivides (0 : Fin 3) 2 (polySub polyZero (polyRoot 2 0))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (1 : Fin 3) 2 (polySub polyZero (polyRoot 2 1))
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (2 : Fin 3) 0 (polySub (polyRoot 2 0) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
    · change RootDivides (2 : Fin 3) 1 (polySub (polyRoot 2 1) polyZero)
      refine ⟨polyOne, fun x => ?_⟩
      simp only [subE, rootE, oneE, zeroE]; ring
  · fin_cases l
    · exact same 1 2 polyZero
    · exact same 0 2 polyZero
    · exact same 2 1 polyZero
    · exact same 2 0 polyZero
    · change RootDivides (0 : Fin 3) 1 (polySub (polyRoot 2 0) (polyRoot 2 1))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
    · change RootDivides (1 : Fin 3) 0 (polySub (polyRoot 2 1) (polyRoot 2 0))
      refine ⟨polyNeg polyOne, fun x => ?_⟩
      simp only [subE, rootE, negE, oneE]; ring
lemma edge5 (l : Fin 6) (i j : Fin 3) (a : i.val < j.val)
    (b : j.val ≤ (hPerm3.val i).val) :
    RootDivides ((s3Perm l).toFun i) ((s3Perm l).toFun j)
      (polySub (bbClass3 5 (s3Perm l)) (bbClass3 5 ((s3Perm l).mulSwap i j))) := by
  have pairs : ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases l
    · exact same 0 1 polyZero
    · exact same 1 0 polyZero
    · exact same 0 2 polyZero
    · change RootDivides (1 : Fin 3) 2 (polySub polyZero (polyMul (polyRoot 2 1) (polyRoot 1 0)))
      refine ⟨(polyRoot 1 0), fun x => ?_⟩
      simp only [subE, mulE, rootE, zeroE]; ring
    · exact same 2 0 polyZero
    · change RootDivides (2 : Fin 3) 1 (polySub (polyMul (polyRoot 2 1) (polyRoot 1 0)) polyZero)
      refine ⟨(polyRoot 1 0), fun x => ?_⟩
      simp only [subE, mulE, rootE, zeroE]; ring
  · fin_cases l
    · exact same 1 2 polyZero
    · exact same 0 2 polyZero
    · exact same 2 1 polyZero
    · exact same 2 0 polyZero
    · change RootDivides (0 : Fin 3) 1 (polySub polyZero (polyMul (polyRoot 2 1) (polyRoot 1 0)))
      refine ⟨(polyRoot 2 1), fun x => ?_⟩
      simp only [subE, mulE, rootE, zeroE]; ring
    · change RootDivides (1 : Fin 3) 0 (polySub (polyMul (polyRoot 2 1) (polyRoot 1 0)) polyZero)
      refine ⟨(polyRoot 2 1), fun x => ?_⟩
      simp only [subE, mulE, rootE, zeroE]; ring
lemma independent (c : Fin 6 → Poly 3) (x : Fin 3 → Int)
    (a : x 0 ≠ x 1) (b : x 1 ≠ x 2) (d : x 0 ≠ x 2)
    (h : ∀ l, PolyEq (bbLinComb3 c (s3Perm l)) polyZero) :
    ∀ k, polyEval (c k) x = 0 := by
  have e0 := h 0 x
  change polyEval (polyAdd (polyMul (c 0) polyOne) (polyAdd (polyMul (c 1) polyZero) (polyAdd (polyMul (c 2) polyZero) (polyAdd (polyMul (c 3) polyZero) (polyAdd (polyMul (c 4) polyZero) (polyAdd (polyMul (c 5) polyZero) polyZero)))))) x = 0 at e0
  simp [addE, mulE, zeroE, oneE] at e0
  have z0 : polyEval (c 0) x = 0 := e0
  have e1 := h 1 x
  change polyEval (polyAdd (polyMul (c 0) polyOne) (polyAdd (polyMul (c 1) (polyRoot 1 0)) (polyAdd (polyMul (c 2) polyZero) (polyAdd (polyMul (c 3) polyZero) (polyAdd (polyMul (c 4) polyZero) (polyAdd (polyMul (c 5) polyZero) polyZero)))))) x = 0 at e1
  simp [addE, mulE, zeroE, oneE, rootE, sub_eq_zero, a.symm, z0] at e1
  have z1 : polyEval (c 1) x = 0 := e1
  have e2 := h 2 x
  change polyEval (polyAdd (polyMul (c 0) polyOne) (polyAdd (polyMul (c 1) polyZero) (polyAdd (polyMul (c 2) (polyRoot 2 1)) (polyAdd (polyMul (c 3) polyZero) (polyAdd (polyMul (c 4) polyZero) (polyAdd (polyMul (c 5) polyZero) polyZero)))))) x = 0 at e2
  simp [addE, mulE, zeroE, oneE, rootE, sub_eq_zero, b.symm, z0, z1] at e2
  have z2 : polyEval (c 2) x = 0 := e2
  have e3 := h 3 x
  change polyEval (polyAdd (polyMul (c 0) polyOne) (polyAdd (polyMul (c 1) (polyRoot 1 2)) (polyAdd (polyMul (c 2) polyZero) (polyAdd (polyMul (c 3) (polyRoot 2 0)) (polyAdd (polyMul (c 4) polyZero) (polyAdd (polyMul (c 5) polyZero) polyZero)))))) x = 0 at e3
  simp [addE, mulE, zeroE, oneE, rootE, sub_eq_zero, d.symm, z0, z1, z2] at e3
  have z3 : polyEval (c 3) x = 0 := e3
  have e4 := h 4 x
  change polyEval (polyAdd (polyMul (c 0) polyOne) (polyAdd (polyMul (c 1) polyZero) (polyAdd (polyMul (c 2) (polyRoot 0 1)) (polyAdd (polyMul (c 3) polyZero) (polyAdd (polyMul (c 4) (polyRoot 2 0)) (polyAdd (polyMul (c 5) polyZero) polyZero)))))) x = 0 at e4
  simp [addE, mulE, zeroE, oneE, rootE, sub_eq_zero, d.symm, z0, z1, z2, z3] at e4
  have z4 : polyEval (c 4) x = 0 := e4
  have e5 := h 5 x
  change polyEval (polyAdd (polyMul (c 0) polyOne) (polyAdd (polyMul (c 1) polyZero) (polyAdd (polyMul (c 2) polyZero) (polyAdd (polyMul (c 3) (polyRoot 1 0)) (polyAdd (polyMul (c 4) (polyRoot 2 1)) (polyAdd (polyMul (c 5) (polyMul (polyRoot 2 1) (polyRoot 1 0))) polyZero)))))) x = 0 at e5
  simp [addE, mulE, zeroE, oneE, rootE, sub_eq_zero, a.symm, b.symm, z0, z1, z2, z3, z4] at e5
  have z5 : polyEval (c 5) x = 0 := e5
  intro k
  fin_cases k <;> assumption

end OMA.Aux_mo_286122
open OMA.Aux_mo_286122

theorem OMA.solution : type_of% @OMA.S_mo_286122.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, independent, by rfl⟩, by rfl, ?_⟩
  · intro n h p w i j _ _
    exact same _ _ _
  · intro n h f g hf hg
    refine ⟨?_, ?_, ?_⟩ <;> intro w i j a b <;>
      obtain ⟨p, hp⟩ := hf w i j a b <;>
      obtain ⟨q, hq⟩ := hg w i j a b
    · refine ⟨polyAdd p q, fun x => ?_⟩
      specialize hp x
      specialize hq x
      simp only [subE, addE] at hp hq ⊢
      linear_combination hp + hq
    · refine ⟨polySub p q, fun x => ?_⟩
      specialize hp x
      specialize hq x
      simp only [subE] at hp hq ⊢
      linear_combination hp - hq
    · refine ⟨polyAdd (polyMul p (g w)) (polyMul (f (w.mulSwap i j)) q), fun x => ?_⟩
      specialize hp x
      specialize hq x
      simp only [subE, addE, mulE] at hp hq ⊢
      linear_combination polyEval (g w) x * hp + polyEval (f (w.mulSwap i j)) x * hq
  · intro n h₁ h₂ f le hf w i j a b
    exact hf w i j a (b.trans (le i))
  · intro n h i j k a b
    exact b.trans (h.mono i j a)
  · intro n h
    have := h.ge_id ⟨n, by omega⟩
    dsimp at this
    omega
  · intro n h w f hf hz i j a b d
    obtain ⟨p, hp⟩ := hf w i j a b
    refine ⟨p, fun x => ?_⟩
    simpa only [subE, hz i j a b d x, zeroE, sub_zero] using hp x
  · intro k w i j a b
    obtain ⟨l, rfl⟩ := enumerate w
    fin_cases k
    · exact edge0 l i j a b
    · exact edge1 l i j a b
    · exact edge2 l i j a b
    · exact edge3 l i j a b
    · exact edge4 l i j a b
    · exact edge5 l i j a b
  · intro k x
    fin_cases k <;> rfl
  · have t : ∀ k l : Fin 6, l.val < k.val → bbClass3 k (s3Perm l) = polyZero := by decide
    intro k l a x
    rw [t k l a]
  · intro h
    obtain ⟨q, eq⟩ := h (s3Perm 3) 0 2 (by decide) (by decide)
    specialize eq (fun i => if i = 2 then 1 else 0)
    change (1 : Int) = (0 - 0) * _ at eq
    simp at eq
