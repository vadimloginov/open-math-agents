import OMAStatements.S_mo_273203
import Mathlib

-- Problem: mo-273203
-- Upstream: https://mathoverflow.net/questions/273203
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_273203
open OMA.S_mo_273203 Matrix
variable (R : CommRingData)
local instance cr : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

lemma ra (x y : R.carrier) : R.add x y = x + y := rfl
lemma rm (x y : R.carrier) : R.mul x y = x * y := rfl
lemma rn (x : R.carrier) : R.neg x = -x := rfl
lemma rz : R.zero = 0 := rfl
lemma ro : R.one = 1 := rfl
lemma rs (x y : R.carrier) : ringSub R x y = x - y := rfl

def rows (w x y z : Mat2 R) : Matrix (Fin 4) (Fin 4) R.carrier :=
  !![w.a,w.b,w.c,w.d; x.a,x.b,x.c,x.d; y.a,y.b,y.c,y.d; z.a,z.b,z.c,z.d]

lemma four (w x y z : Mat2 R) : det4 R w x y z = (rows R w x y z).det := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, rows, Matrix.submatrix, Fin.succAbove,
    det4, det3, rs, ra, rm]
  ring

lemma normal (g : SL2 R) : dfSL2 R g (normalVecSL2 R g) = 1 := by
  have h := g.det_eq_one
  simp only [matDet, rs, rm, ro] at h
  simp [dfSL2, normalVecSL2, ra, rs, rm, rz, mul_comm, ← h]

lemma expand (g : SL2 R) (n x y z : Mat2 R)
    (hx : IsTangentSL2 R g x) (hy : IsTangentSL2 R g y) (hz : IsTangentSL2 R g z) :
    det4 R n x y z = dfSL2 R g n * omegaSL2 R g x y z := by
  let A := rows R (normalVecSL2 R g) x y z
  let b := ![n.a,n.b,n.c,n.d]
  let v := ![g.mat.d,-g.mat.c,-g.mat.b,g.mat.a]
  have hv : A *ᵥ v = ![1,0,0,0] := by
    have hn := normal R g
    simp only [IsTangentSL2, dfSL2, normalVecSL2, ra, rm, rs, rz] at hn hx hy hz
    funext i
    fin_cases i <;> simp [A, rows, normalVecSL2, mulVec, dotProduct, v, Fin.sum_univ_succ, rz]
    · linear_combination hn
    · linear_combination hx
    · linear_combination hy
    · linear_combination hz
  have hu : A.updateRow 0 b = rows R n x y z := by
    ext i j
    fin_cases i <;> rfl
  have h := congrArg (fun u => u ⬝ᵥ v) (mulVec_cramer Aᵀ b)
  rw [mulVec_transpose, ← dotProduct_mulVec, hv, det_transpose, smul_dotProduct] at h
  simp only [dotProduct, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, mul_zero, mul_one, add_zero, cramer_transpose_apply, hu] at h
  rw [four, omegaSL2, four, h]
  change A.det * _ = _ * A.det
  simp [b, v, dfSL2, ra, rm, rs]
  ring

lemma fourExplicit (a b c d e f g h i j k l m n o p : R.carrier) :
    (!![a,b,c,d;e,f,g,h;i,j,k,l;m,n,o,p] : Matrix (Fin 4) (Fin 4) R.carrier).det =
    det4 R ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ⟨i,j,k,l⟩ ⟨m,n,o,p⟩ :=
  (four R ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ⟨i,j,k,l⟩ ⟨m,n,o,p⟩).symm

lemma leftDet (h : SL2 R) (w x y z : Mat2 R) :
    det4 R (matMul R h.mat w) (matMul R h.mat x) (matMul R h.mat y) (matMul R h.mat z) = det4 R w x y z := by
  let B : Matrix (Fin 4) (Fin 4) R.carrier := !![h.mat.a,0,h.mat.c,0;0,h.mat.a,0,h.mat.c;h.mat.b,0,h.mat.d,0;0,h.mat.b,0,h.mat.d]
  have hb : B.det = 1 := by
    have hh := h.det_eq_one
    simp only [matDet, rs, rm, ro] at hh
    unfold B
    rw [fourExplicit, ← one_pow 2, ← hh]
    simp only [det4, det3, ra, rs, rm]
    ring
  have he : rows R (matMul R h.mat w) (matMul R h.mat x) (matMul R h.mat y) (matMul R h.mat z) =
      rows R w x y z * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rows, B, Matrix.mul_apply, Fin.sum_univ_succ, matMul, ra, rm, mul_comm]
  rw [four, four, he, det_mul, hb, mul_one]

lemma leftDf (g h p : SL2 R) (hp : p.mat = (matMul R h.mat g.mat)) (v : Mat2 R) :
    dfSL2 R p (matMul R h.mat v) = dfSL2 R g v := by
  have hh := h.det_eq_one
  simp only [matDet, rs, rm, ro] at hh
  conv => rhs; rw [← one_mul (dfSL2 R g v), ← hh]
  simp only [dfSL2, hp, matMul, ra, rm, rs]
  ring

lemma rightDet (h : SL2 R) (w x y z : Mat2 R) :
    det4 R (matMul R w h.mat) (matMul R x h.mat) (matMul R y h.mat) (matMul R z h.mat) = det4 R w x y z := by
  let B : Matrix (Fin 4) (Fin 4) R.carrier := !![h.mat.a,h.mat.b,0,0;h.mat.c,h.mat.d,0,0;0,0,h.mat.a,h.mat.b;0,0,h.mat.c,h.mat.d]
  have hb : B.det = 1 := by
    have hh := h.det_eq_one
    simp only [matDet, rs, rm, ro] at hh
    unfold B
    rw [fourExplicit, ← one_pow 2, ← hh]
    simp only [det4, det3, ra, rs, rm]
    ring
  have he : rows R (matMul R w h.mat) (matMul R x h.mat) (matMul R y h.mat) (matMul R z h.mat) =
      rows R w x y z * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rows, B, Matrix.mul_apply, Fin.sum_univ_succ, matMul, ra, rm, mul_comm]
  rw [four, four, he, det_mul, hb, mul_one]

lemma rightDf (g h p : SL2 R) (hp : p.mat = (matMul R g.mat h.mat)) (v : Mat2 R) :
    dfSL2 R p (matMul R v h.mat) = dfSL2 R g v := by
  have hh := h.det_eq_one
  simp only [matDet, rs, rm, ro] at hh
  conv => rhs; rw [← one_mul (dfSL2 R g v), ← hh]
  simp only [dfSL2, hp, matMul, ra, rm, rs]
  ring

lemma inj {A B : AbGroup} (f : AbHom A B)
    (h : ∀ a, f.toFun a = B.zero → a = A.zero) (x y : A.carrier)
    (e : f.toFun x = f.toFun y) : x = y := by
  have hz : A.add (A.neg x) y = A.zero := h _ (by
    rw [f.map_add, ← e, ← f.map_add, A.add_left_neg, f.map_zero])
  calc
    x = A.add x (A.add (A.neg x) y) := by rw [hz, A.add_comm, A.zero_add]
    _ = y := by rw [← A.add_assoc, A.add_comm x, A.add_left_neg, A.zero_add]

lemma onto (L : LocalCohomologyLES) (s : IsSteinCohomology L) (q : ℕ)
    (y : (L.HF (q+1)).carrier) : ∃ x, (L.delta q).toFun x = y :=
  (L.exact_HF q y).mp (s _ (by omega) _)

lemma complex (i j k : ℤ) (c : Cech0 R i j k) :
    cechD1 R i j k (cechD0 R i j k c) = R.zero := by
  simp only [cechD1, cechD0, ra, rs, rz]
  ring

lemma same {i j k : ℤ} {u v : Cech1 R i j k}
    (a : u.g12 = v.g12) (b : u.g13 = v.g13) (c : u.g23 = v.g23) : u = v := by
  cases u
  cases v
  congr

lemma liftC (i j k : ℤ) (c : Cech1 R i j k) (h : cechD1 R i j k c = R.zero) :
    ∃ b : Cech0 R i j k, cechD0 R i j k b = c := by
  simp only [cechD1, ra, rs, rz] at h
  by_cases hi : 0 ≤ i
  · refine ⟨⟨0,c.g12,c.g13,fun _ => rfl,fun e => c.h12 (fun t => e ⟨hi,t⟩),
      fun e => c.h13 (fun t => e ⟨hi,t⟩)⟩, ?_⟩
    apply same <;> simp [cechD0, rs]
    linear_combination -h
  by_cases hj : 0 ≤ j
  · refine ⟨⟨-c.g12,0,c.g23,?_,fun _ => rfl,fun e => c.h23 (fun t => e ⟨t,hj⟩)⟩, ?_⟩
    · intro e
      rw [c.h12 (fun t => e ⟨hj,t⟩), rz, neg_zero]
    apply same <;> simp [cechD0, rs]
    linear_combination h
  have a := c.h13 hj
  have b := c.h23 hi
  simp [a,b,rz] at h
  refine ⟨⟨0,0,0,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩, ?_⟩
  apply same <;> simp [cechD0, rs, h, a, b, rz]

lemma vanish (i j k : ℤ) (hi : i < 0) (hj : j < 0) (hk : k < 0)
    (c : Cech1 R i j k) : cechD1 R i j k c = R.zero := by
  simp [cechD1, ra, rs, c.h12 (by omega), c.h13 (by omega), c.h23 (by omega), rz]

lemma basis (g : SL2 R) :
    omegaSL2 R g (matMul R g.mat (sl2E R)) (matMul R g.mat (sl2F R))
      (matMul R g.mat (sl2H R)) = R.neg R.one := by
  have h := g.det_eq_one
  simp only [matDet, rs, rm, ro] at h
  simp [omegaSL2, normalVecSL2, det4, det3, matMul, sl2E, sl2F, sl2H,
    ra, rs, rm, rn, rz, ro]
  linear_combination -(g.mat.a * g.mat.d - g.mat.b * g.mat.c + 1) * h

lemma lesPart :
    ∀ (L : LocalCohomologyLES), IsSteinCohomology L →
      IsZeroAb (L.HG 3) ∧
      ((∀ x y, (L.restr 0).toFun x = (L.restr 0).toFun y → x = y) → IsZeroAb (L.HF 0)) ∧
      (∀ y, ∃ x, (L.delta 0).toFun x = y) ∧
      (∀ q : Nat, 2 ≤ q → IsBijectiveHom (L.delta (q - 1))) ∧
      ((∀ q : Nat, 1 ≤ q → IsZeroAb (L.HU q)) → ∀ q : Nat, 2 ≤ q → IsZeroAb (L.HF q)) := by
  intro L s
  refine ⟨s 3 (by omega), ?_, onto L s 0, ?_, ?_⟩
  · intro h x
    apply L.iota0_inj
    apply h
    rw [(L.exact_HG 0 _).mpr ⟨x,rfl⟩, (L.iota 0).map_zero, (L.restr 0).map_zero]
  · intro q hq
    refine ⟨inj _ ?_, onto L s _⟩
    intro x hx
    obtain ⟨a,rfl⟩ := (L.exact_HU _ _).mp hx
    rw [s _ (by omega) a, (L.restr _).map_zero]
  · intro u q hq
    cases q with
    | zero => omega
    | succ q =>
      intro y
      obtain ⟨x,rfl⟩ := onto L s q y
      rw [u q (by omega) x, (L.delta q).map_zero]

lemma cechPart :
    ∀ (R : CommRingData) (i j k : Int),
      (∀ c : Cech0 R i j k, cechD1 R i j k (cechD0 R i j k c) = R.zero) ∧
      (∀ c : Cech0 R i j k, cechD0 R i j k c = cech1Zero R i j k →
        c.f1 = c.f2 ∧ c.f2 = c.f3 ∧ (¬ (0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k) → c.f1 = R.zero)) ∧
      (∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero ↔ ∃ b : Cech0 R i j k, cechD0 R i j k b = c) ∧
      ((∀ r : R.carrier, ∃ c : Cech1 R i j k, cechD1 R i j k c = r) ↔ (0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k)) ∧
      ((i < 0 ∧ j < 0 ∧ k < 0) →
        (∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero) ∧
        ¬ ∃ c : Cech1 R i j k, cechD1 R i j k c = R.one) := by
  intro S i j k
  refine ⟨complex S i j k, ?_, ?_, ?_, ?_⟩
  · intro c h
    have a := congrArg Cech1.g12 h
    have b := congrArg Cech1.g23 h
    simp only [cechD0, cech1Zero, rs, rz, sub_eq_zero] at a b
    refine ⟨a.symm,b.symm,?_⟩
    intro e
    by_cases t : 0 ≤ j ∧ 0 ≤ k
    · rw [← a, c.h2 (by omega)]
    exact c.h1 t
  · intro c
    refine ⟨liftC S i j k c, ?_⟩
    rintro ⟨b,rfl⟩
    exact complex S i j k b
  · constructor
    · intro sur
      obtain ⟨c,h⟩ := sur S.one
      by_contra e
      exact S.one_ne_zero (h.symm.trans (vanish S i j k (by omega) (by omega) (by omega) c))
    · rintro (hi|hj|hk) r
      · exact ⟨⟨0,0,r,fun _ => rfl,fun _ => rfl,fun h => (h hi).elim⟩,
          by simp [cechD1, ra, rs]⟩
      · exact ⟨⟨0,-r,0,fun _ => rfl,fun h => (h hj).elim,fun _ => rfl⟩,
          by simp [cechD1, ra, rs]⟩
      · exact ⟨⟨r,0,0,fun h => (h hk).elim,fun _ => rfl,fun _ => rfl⟩,
          by simp [cechD1, ra, rs]⟩
  · rintro ⟨a,b,c⟩
    refine ⟨vanish S i j k a b c, ?_⟩
    rintro ⟨x,h⟩
    exact S.one_ne_zero (h.symm.trans (vanish S i j k a b c x))

lemma prod (g h : SL2 R) : matDet R (matMul R g.mat h.mat) = R.one := by
  calc
    _ = matDet R g.mat * matDet R h.mat := by
      simp only [matDet, matMul, rm, ra, rs]
      ring
    _ = _ := by rw [g.det_eq_one, h.det_eq_one, ro, one_mul]

lemma charts (g : SL2 R) (x y z : Mat2 R)
    (hx : IsTangentSL2 R g x) (hy : IsTangentSL2 R g y) (hz : IsTangentSL2 R g z) :
    R.mul g.mat.a (omegaSL2 R g x y z) =
      R.neg (det3 R x.a x.b x.c y.a y.b y.c z.a z.b z.c) ∧
    R.mul g.mat.d (omegaSL2 R g x y z) =
      det3 R x.b x.c x.d y.b y.c y.d z.b z.c z.d := by
  constructor
  · simpa [dfSL2, det4, ra, rs, rm, rn] using
      (expand R g ⟨0,0,0,1⟩ x y z hx hy hz).symm
  · simpa [dfSL2, det4, ra, rs, rm] using
      (expand R g ⟨1,0,0,0⟩ x y z hx hy hz).symm

lemma groupPart :
    ∀ (R : CommRingData),
      (∀ (g h : SL2 R),
        matDet R (matMul R g.mat h.mat) = R.one ∧
        matDet R (matAdj R g.mat) = R.one ∧
        matMul R g.mat (matAdj R g.mat) = matOne R ∧
        matMul R (matAdj R g.mat) g.mat = matOne R) ∧
      (∀ (g : SL2 R) (N v1 v2 v3 : Mat2 R),
        dfSL2 R g N = R.one →
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        det4 R N v1 v2 v3 = omegaSL2 R g v1 v2 v3) ∧
      (∀ (g h : SL2 R) (v1 v2 v3 : Mat2 R),
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        ∀ (hg : SL2 R), hg.mat = matMul R h.mat g.mat →
        omegaSL2 R hg (matMul R h.mat v1) (matMul R h.mat v2) (matMul R h.mat v3) =
          omegaSL2 R g v1 v2 v3) ∧
      (∀ (g h : SL2 R) (v1 v2 v3 : Mat2 R),
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        ∀ (gh : SL2 R), gh.mat = matMul R g.mat h.mat →
        omegaSL2 R gh (matMul R v1 h.mat) (matMul R v2 h.mat) (matMul R v3 h.mat) =
          omegaSL2 R g v1 v2 v3) ∧
      (∀ (g : SL2 R),
        IsTangentSL2 R g (matMul R g.mat (sl2E R)) ∧
        IsTangentSL2 R g (matMul R g.mat (sl2F R)) ∧
        IsTangentSL2 R g (matMul R g.mat (sl2H R)) ∧
        omegaSL2 R g (matMul R g.mat (sl2E R)) (matMul R g.mat (sl2F R)) (matMul R g.mat (sl2H R)) =
          R.neg R.one ∧
        R.neg R.one ≠ R.zero) ∧
      (∀ (g : SL2 R) (v1 v2 v3 : Mat2 R),
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        R.mul g.mat.a (omegaSL2 R g v1 v2 v3) =
          R.neg (det3 R v1.a v1.b v1.c v2.a v2.b v2.c v3.a v3.b v3.c) ∧
        R.mul g.mat.d (omegaSL2 R g v1 v2 v3) =
          det3 R v1.b v1.c v1.d v2.b v2.c v2.d v3.b v3.c v3.d) := by
  intro S
  refine ⟨?_, ?_, ?_, ?_, ?_, charts S⟩
  · intro g h
    have e := g.det_eq_one
    simp only [matDet, rs, rm, ro] at e
    refine ⟨prod S g h, ?_, ?_, ?_⟩
    · simp only [matDet, matAdj, rm, rs, rn, ro]
      linear_combination e
    all_goals
      simp only [matMul, matAdj, matOne, Mat2.mk.injEq, ra, rm, rn, rz, ro]
      exact ⟨by linear_combination e, by ring, by ring, by linear_combination e⟩
  · intro g n x y z hn hx hy hz
    rw [expand S g n x y z hx hy hz, hn, ro, one_mul]
  · intro g h x y z hx hy hz p hp
    have d := leftDf S g h p hp
    have E := expand S p (matMul S h.mat (normalVecSL2 S g)) _ _ _
      ((d x).trans hx) ((d y).trans hy) ((d z).trans hz)
    rw [leftDet, d, normal, one_mul] at E
    exact E.symm
  · intro g h x y z hx hy hz p hp
    have d := rightDf S g h p hp
    have E := expand S p (matMul S (normalVecSL2 S g) h.mat) _ _ _
      ((d x).trans hx) ((d y).trans hy) ((d z).trans hz)
    rw [rightDet, d, normal, one_mul] at E
    exact E.symm
  · intro g
    refine ⟨?_, ?_, ?_, basis S g, ?_⟩
    · simp [IsTangentSL2, dfSL2, matMul, sl2E, ra, rs, rm, rz, ro, mul_comm]
    · simp [IsTangentSL2, dfSL2, matMul, sl2F, ra, rs, rm, rz, ro, mul_comm]
    · simp [IsTangentSL2, dfSL2, matMul, sl2H, ra, rs, rm, rz, ro, rn]
      ring
    · rw [rn, rz, neg_ne_zero]
      exact S.one_ne_zero

def integers : CommRingData :=
  ⟨ℤ,0,1,(· + ·),Neg.neg,(· * ·),add_assoc,zero_add,add_comm,neg_add_cancel,
    mul_assoc,one_mul,mul_comm,mul_add,one_ne_zero⟩

end OMA.Aux_mo_273203

open OMA.Aux_mo_273203 OMA.S_mo_273203

theorem OMA.solution : type_of% @OMA.S_mo_273203.main := by
  exact ⟨groupPart, lesPart, cechPart, integers, ⟨matOne integers, by rfl⟩, rfl⟩
