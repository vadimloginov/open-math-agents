import OMAStatements.S_mo_75948
import Mathlib

-- Problem: mo-75948
-- Upstream: https://mathoverflow.net/questions/75948
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_75948
namespace OMA.Aux_mo_75948
variable (C : CRing)
local instance : CommRing C.R :=
  letI : Add C.R := ⟨C.add⟩
  letI : Mul C.R := ⟨C.mul⟩
  letI : Neg C.R := ⟨C.neg⟩
  letI : Zero C.R := ⟨C.zero⟩
  letI : One C.R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add C.add_left_neg C.mul_assoc
    C.mul_comm C.one_mul C.left_distrib

lemma ad (x y : C.R) : C.add x y = x + y := rfl
lemma mu (x y : C.R) : C.mul x y = x * y := rfl
lemma ng (x : C.R) : C.neg x = -x := rfl
lemma ze : C.zero = 0 := rfl
lemma onE : C.one = 1 := rfl

lemma uv (l : ℕ) (f : QExp C) (h : 1 ≤ l) : opU C l (opV C l f) = f := by
  funext n
  simp [opU, opV, Nat.mul_div_cancel_left _ h]

lemma vv (p l : ℕ) (f : QExp C) : opV C p (opV C l f) = opV C (p*l) f := by
  funext n
  by_cases h : p ∣ n
  · obtain ⟨k,rfl⟩ := h
    by_cases hp : p = 0
    · simp [opV,hp]
    simp [opV, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp),
      Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp), ← Nat.div_div_eq_div_mul]
  · have hh : ¬ p*l ∣ n := fun e => h (dvd_trans (dvd_mul_right _ _) e)
    simp [opV,h,hh]

lemma commute (p l : ℕ) (c : C.R) (f : QExp C)
    (_hp : 1 ≤ p) (_hl : 1 ≤ l) (h : Nat.gcd p l = 1) :
    opT C p c (opV C l f) = opV C l (opT C p c f) := by
  have hc : Nat.Coprime l p := Nat.Coprime.symm h
  have u : opU C p (opV C l f) = opV C l (opU C p f) := by
    funext n
    by_cases e : l ∣ n
    · simp [opU,opV,e,dvd_mul_of_dvd_right e p,Nat.mul_div_assoc p e]
    · have d : ¬ l ∣ p*n := fun a => e (hc.dvd_of_dvd_mul_left a)
      simp [opU,opV,e,d]
  unfold opT
  rw [u,vv,Nat.mul_comm p l,← vv]
  funext n
  by_cases e : l ∣ n <;> simp [opV,qAdd,qSmul,e,ad, mu, ze]

lemma eig (l : ℕ) (a c : C.R) (f : QExp C) (h : opT C l c f = qSmul C a f)
    (n : ℕ) : opU C l f n = a * f n - c * opV C l f n := by
  exact eq_sub_iff_add_eq.mpr (congrFun h n)

lemma action (l : ℕ) (a c : C.R) (f : QExp C) (hl : 1 ≤ l)
    (h : opT C l c f = qSmul C a f) (x y : C.R) :
    opU C l (oldformComb C l f x y) = oldformComb C l f (a*x+y) (-c*x) := by
  funext n
  change x * opU C l f n + y * opU C l (opV C l f) n =
    (a*x+y) * f n + (-c*x) * opV C l f n
  rw [uv C l f hl,eig C l a c f h]
  ring

theorem part1 : (∀ (l : Nat) (al cl : C.R) (f : QExp C),
      2 ≤ l → f 1 = C.one → opT C l cl f = qSmul C al f →
      (∀ c1 c2, oldformComb C l f c1 c2 = qZero C → c1 = C.zero ∧ c2 = C.zero) ∧
      (∀ (p : Nat) (ap cp : C.R),
        1 ≤ p → Nat.gcd p l = 1 → opT C p cp f = qSmul C ap f →
        ∀ c1 c2, opT C p cp (oldformComb C l f c1 c2) =
          qSmul C ap (oldformComb C l f c1 c2)) ∧
      (∀ c1 c2,
        let w := matVec C (heckeMat C al cl) (c1, c2)
        opU C l (oldformComb C l f c1 c2) = oldformComb C l f w.1 w.2) ∧
      (∀ c1 c2,
        let g := oldformComb C l f c1 c2
        qAdd C (qAdd C (opU C l (opU C l g)) (qSmul C (C.neg al) (opU C l g)))
               (qSmul C cl g) = qZero C)) := by
  intro l a c f hl hf h
  have hl' : 1 ≤ l := by omega
  have act := action C l a c f hl' h
  refine ⟨?_,?_,?_,?_⟩
  · intro x y e
    have d : ¬ l ∣ 1 := by simp; omega
    have ex := congrFun e 1
    simp [oldformComb,qAdd,qSmul,opV,d,hf,qZero,ad, mu, ze, onE] at ex
    subst x
    have ey := congrFun e l
    simp [oldformComb,qAdd,qSmul,opV,Nat.div_self hl',hf,qZero,ad, mu, ze, onE] at ey
    exact ⟨rfl,ey⟩
  · intro p b k hp hg he x y
    have hv := commute C p l k f hp hl' hg
    rw [he] at hv
    have ev : opT C p k (opV C l f) = qSmul C b (opV C l f) := by
      rw [hv]
      funext n
      by_cases d : l ∣ n <;> simp [opV,qSmul,d, mu, ze]
    funext n
    have e1 := congrFun he n
    have e2 := congrFun ev n
    simp only [opT,qAdd,qSmul,oldformComb,ad, mu] at e1 e2 ⊢
    have lin : opV C p (oldformComb C l f x y) n =
        x * opV C p f n + y * opV C p (opV C l f) n := by
      by_cases d : p ∣ n <;> simp [opV,d,oldformComb,qAdd,qSmul,ad, mu, ze]
    simp only [oldformComb] at lin
    rw [lin]
    unfold opU at *
    simp only [qAdd,qSmul,ad,mu]
    linear_combination x * e1 + y * e2
  · intro x y
    simpa [matVec,heckeMat,ad, mu, ng, ze, onE] using act x y
  · intro x y
    dsimp only
    rw [act,act]
    funext n
    simp only [qAdd,qSmul,oldformComb,qZero,ad, mu, ng, ze]
    ring

theorem part2 : (∀ (l : Nat) (al cl alpha beta : C.R) (f : QExp C),
      1 ≤ l → opT C l cl f = qSmul C al f →
      C.add alpha beta = al → C.mul alpha beta = cl →
      opU C l (oldformComb C l f C.one (C.neg beta)) =
        qSmul C alpha (oldformComb C l f C.one (C.neg beta)) ∧
      opU C l (oldformComb C l f C.one (C.neg alpha)) =
        qSmul C beta (oldformComb C l f C.one (C.neg alpha))) := by
  intro l a c x y f hl h ha hc
  subst a
  subst c
  constructor <;> rw [action C l _ _ f hl h] <;> funext n <;>
    simp only [oldformComb,qAdd,qSmul,ad, mu, ng, onE] <;> ring

lemma early (a c : C.R) (g : QExp C) (n k : ℕ) (h : k+3 ≤ n) :
    fpsMul.go C g (eulerFactor C a c) n k = 0 := by
  induction k with
  | zero =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
    simp [fpsMul.go,eulerFactor,mu,ze]
  | succ k ih =>
    have e : n - (k+1) = (n-(k+1)-3)+3 := by omega
    rw [fpsMul.go,ih (by omega),e]
    simp [eulerFactor,ad,mu,ze]

lemma middle (a c : C.R) (g : QExp C) (m : ℕ) :
    fpsMul.go C g (eulerFactor C a c) (m+2) m = g m * c := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [fpsMul.go,early C a c g _ m (by omega)]
    simp [eulerFactor,ad,mu]

theorem part3 : (∀ (l : Nat) (al cl : C.R) (f : QExp C),
      2 ≤ l → f 1 = C.one → opT C l cl f = qSmul C al f →
      f (l ^ 0) = C.one ∧
      f (l ^ 1) = al ∧
      (∀ m : Nat, f (l ^ (m + 2)) = crSub C (C.mul al (f (l ^ (m + 1)))) (C.mul cl (f (l ^ m)))) ∧
      fpsMul C (localLSeries C l f) (eulerFactor C al cl) = fpsOne C) := by
  intro l a c f hl hf h
  have hl' : 1 ≤ l := by omega
  have d : ¬ l ∣ 1 := by simp; omega
  have b := eig C l a c f h 1
  simp [opU,opV,d,hf,onE,ze] at b
  have recu (m : ℕ) : f (l^(m+2)) = a * f (l^(m+1)) - c * f (l^m) := by
    rw [pow_succ' l (m+1)]
    change opU C l f _ = _
    rw [eig C l a c f h]
    simp [opV,pow_succ' l m,Nat.mul_div_cancel_left _ hl']
  refine ⟨by simpa using hf,by simpa using b,recu,?_⟩
  funext n
  change fpsMul.go C (fun m => f (l^m)) (eulerFactor C a c) n n = fpsOne C n
  match n with
  | 0 => simp [fpsMul.go,eulerFactor,fpsOne,hf,mu,onE]
  | 1 =>
    simp [fpsMul.go,eulerFactor,fpsOne,hf,b,ad, mu, ng, ze, onE]
  | m+2 =>
    let g : QExp C := fun k => f (l^k)
    change fpsMul.go C g (eulerFactor C a c) (m+2) m +
      g (m+1) * eulerFactor C a c (m+2-(m+1)) +
      g (m+2) * eulerFactor C a c (m+2-(m+2)) = 0
    rw [middle, show m+2-(m+1) = 1 by omega, Nat.sub_self]
    simp only [g,eulerFactor,ng,onE,recu]
    ring

lemma assocM (A B D : Mat2 C) :
    matMul C (matMul C A B) D = matMul C A (matMul C B D) := by
  simp only [matMul,ad,mu]
  congr 1 <;> ring

lemma inverseM (A : Mat2 C) (i : C.R) (h : C.mul i (matDet C A) = C.one) :
    matMul C (matSmul C i (matAdj C A)) A = matOne C := by
  simp only [matDet,crSub,ad, mu, ng, onE] at h
  simp only [matMul,matSmul,matAdj,matOne,ad, mu, ng, ze, onE]
  congr 1
  · linear_combination h
  · ring
  · ring
  · linear_combination h

lemma quadratic (a c : C.R) (A B : Mat2 C)
    (h : matAdd C A B = matSmul C a (matOne C))
    (k : matMul C A B = matSmul C c (matOne C)) :
    matAdd C (matAdd C (matMul C A A) (matSmul C (C.neg a) A))
      (matSmul C c (matOne C)) = matZero C := by
  rw [← k]
  have e := congrArg (matMul C A) h
  simp only [matMul,matAdd,matSmul,matOne,Mat2.mk.injEq,ad, mu, ze, onE] at e
  obtain ⟨e1,e2,e3,e4⟩ := e
  simp only [matAdd,matMul,matSmul,matZero,ad, mu, ng, ze]
  congr 1
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3
  · linear_combination e4

lemma intertwine (A : Mat2 C) (v : C.R × C.R) :
    matMul C A (cyclicMat C A v) =
      matMul C (cyclicMat C A v) (heckeMat C (matTr C A) (matDet C A)) := by
  simp only [matMul,cyclicMat,matVec,heckeMat,matTr,matDet,crSub,ad, mu, ng, ze, onE]
  congr 1 <;> ring

theorem part4 : (∀ (al cl : C.R),
      let M := heckeMat C al cl
      matTr C M = al ∧
      matDet C M = cl ∧
      (∀ X : C.R, charPoly C M X = C.add (crSub C (C.mul X X) (C.mul al X)) cl) ∧
      (∀ T : C.R, recipCharPoly C M T = C.add (crSub C C.one (C.mul al T)) (C.mul cl (C.mul T T))) ∧
      (∀ Phi Psi : Mat2 C,
        matAdd C Phi Psi = matSmul C al (matOne C) →
        matMul C Phi Psi = matSmul C cl (matOne C) →
        matAdd C (matAdd C (matMul C Phi Phi) (matSmul C (C.neg al) Phi))
                 (matSmul C cl (matOne C)) = matZero C) ∧
      (∀ Phi : Mat2 C,
        matTr C Phi = al → matDet C Phi = cl →
        (∀ X : C.R, charPoly C Phi X = charPoly C M X) ∧
        (∀ T : C.R, recipCharPoly C Phi T = recipCharPoly C M T) ∧
        (∀ v : C.R × C.R,
          let P := cyclicMat C Phi v
          matMul C Phi P = matMul C P M ∧
          ∀ invDet : C.R, C.mul invDet (matDet C P) = C.one →
            matMul C (matMul C (matSmul C invDet (matAdj C P)) Phi) P = M))) := by
  intro a c
  dsimp only
  refine ⟨?_,?_,?_,?_,quadratic C a c,?_⟩
  · simp [matTr,heckeMat,ad,ze]
  · simp [matDet,heckeMat,crSub,ad, mu, ng, ze, onE]
  · intro X
    simp only [charPoly,matDet,matAdd,matSmul,matOne,heckeMat,crSub,ad, mu, ng, ze, onE]
    ring
  · intro T
    simp only [recipCharPoly,matDet,matAdd,matSmul,matOne,heckeMat,crSub,ad, mu, ng, ze, onE]
    ring
  · intro A ha hc
    subst a
    subst c
    refine ⟨?_,?_,?_⟩
    · intro X
      simp only [charPoly,matDet,matTr,matAdd,matSmul,matOne,heckeMat,crSub,ad, mu, ng, ze, onE]
      ring
    · intro T
      simp only [recipCharPoly,matDet,matTr,matAdd,matSmul,matOne,heckeMat,crSub,ad, mu, ng, ze, onE]
      ring
    · intro v
      refine ⟨intertwine C A v,?_⟩
      intro i hi
      rw [assocM,intertwine,← assocM,inverseM C _ i hi]
      simp [matMul,matOne,heckeMat,ad, mu, ng, ze, onE]

end OMA.Aux_mo_75948

open OMA.Aux_mo_75948

theorem OMA.solution : type_of% @OMA.S_mo_75948.main := by
  intro C
  exact ⟨uv C,commute C,part1 C,part2 C,part3 C,part4 C⟩
