import OMAStatements.S_mo_373894
import Mathlib

-- Problem: mo-373894
-- Upstream: https://mathoverflow.net/questions/373894
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_373894
open OMA.S_mo_373894

theorem add_right {r s : Nat} (mu : SymBilin r s) (u v1 v2 : Fin r → Int) :
    mu.eval u (vecAdd v1 v2) = vecAdd (mu.eval u v1) (mu.eval u v2) := by
  rw [mu.symm, mu.add_left, mu.symm v1, mu.symm v2]

theorem smul_right {r s : Nat} (mu : SymBilin r s) (c : Int) (u v : Fin r → Int) :
    mu.eval u (vecSmul c v) = vecSmul c (mu.eval u v) := by
  rw [mu.symm, mu.smul_left, mu.symm v]

theorem zero_left {r s : Nat} (mu : SymBilin r s) (v : Fin r → Int) :
    mu.eval (vecZero r) v = vecZero s := by
  have e : vecZero r = vecSmul 0 (vecZero r) := by
    funext i
    simp [vecSmul, vecZero]
  rw [e, mu.smul_left]
  funext i
  simp [vecSmul, vecZero]

theorem mul_rad {r s : Nat} (mu : SymBilin r s) (X Y : LocalAlg r s) (hX : X.1 = 0) (hY : Y.1 = 0) :
    algMul mu X Y = (0, vecZero r, mu.eval X.2.1 Y.2.1) := by
  simp only [algMul, hX, hY]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    simp [vecAdd, vecSmul, vecZero]

theorem part1 {r s : Nat} (mu : SymBilin r s) :
    (∀ x y, algMul mu x y = algMul mu y x) ∧
    (∀ x y z, algMul mu (algMul mu x y) z = algMul mu x (algMul mu y z)) ∧
    (∀ x, algMul mu (algOne r s) x = x) ∧
    (∀ x, algMul mu (algMul mu x x) x = algZero r s ↔ x.1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [algMul]
    rw [mu.symm x.2.1 y.2.1]
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [vecAdd, vecSmul] <;> ring
  · intro x y z
    simp only [algMul, mu.add_left, mu.smul_left, add_right, smul_right]
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [vecAdd, vecSmul] <;> ring
  · intro x
    simp only [algMul, algOne, zero_left]
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp [vecAdd, vecSmul, vecZero]
  · intro x
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      simp only [algMul, algZero] at h1
      simpa using h1
    · intro h
      simp only [algMul, algZero, h, mu.add_left, mu.smul_left]
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        simp [vecAdd, vecSmul, vecZero]

theorem rad_pres {r s : Nat} {mu1 mu2 : SymBilin r s} (phi : LocalAlgIso mu1 mu2)
    (x : LocalAlg r s) (hx : x.1 = 0) : (phi.toFun x).1 = 0 := by
  have h1 := ((part1 mu1).2.2.2 x).mpr hx
  have h2 : algMul mu2 (algMul mu2 (phi.toFun x) (phi.toFun x)) (phi.toFun x) = algZero r s := by
    rw [← phi.map_mul, ← phi.map_mul, h1, phi.map_zero]
  exact ((part1 mu2).2.2.2 _).mp h2

def symmIso {r s : Nat} {mu1 mu2 : SymBilin r s} (phi : LocalAlgIso mu1 mu2) :
    LocalAlgIso mu2 mu1 where
  toFun := phi.invFun
  invFun := phi.toFun
  left_inv := phi.right_inv
  right_inv := phi.left_inv
  map_zero := by
    have h := phi.left_inv (algZero r s)
    rw [phi.map_zero] at h
    exact h
  map_one := by
    have h := phi.left_inv (algOne r s)
    rw [phi.map_one] at h
    exact h
  map_add := fun x y => by
    have h := phi.left_inv (algAdd (phi.invFun x) (phi.invFun y))
    rw [phi.map_add, phi.right_inv, phi.right_inv] at h
    exact h
  map_mul := fun x y => by
    have h := phi.left_inv (algMul mu1 (phi.invFun x) (phi.invFun y))
    rw [phi.map_mul, phi.right_inv, phi.right_inv] at h
    exact h

theorem m2 {r s : Nat} {mu1 mu2 : SymBilin r s} (phi : LocalAlgIso mu1 mu2)
    (hgen : IsGeneratedByBilin mu1) (w : Fin s → Int) :
    (phi.toFun (0, vecZero r, w)).1 = 0 ∧ (phi.toFun (0, vecZero r, w)).2.1 = vecZero r := by
  refine hgen (fun w => (phi.toFun ((0 : Int), vecZero r, w)).1 = 0 ∧
    (phi.toFun ((0 : Int), vecZero r, w)).2.1 = vecZero r) ?_ ?_ ?_ ?_ w
  · have h := phi.map_zero
    exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
  · intro a b ha hb
    have e : ((0 : Int), vecZero r, vecAdd a b) =
        algAdd ((0 : Int), vecZero r, a) ((0 : Int), vecZero r, b) := by
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl) <;> simp [algAdd, vecAdd, vecZero]
    have h := phi.map_add ((0 : Int), vecZero r, a) ((0 : Int), vecZero r, b)
    rw [← e] at h
    constructor
    · have h3 := congrArg Prod.fst h
      simp only [algAdd] at h3
      rw [h3, ha.1, hb.1]
      rfl
    · have h3 := congrArg (fun p => p.2.1) h
      simp only [algAdd] at h3
      rw [h3, ha.2, hb.2]
      funext i
      simp [vecAdd, vecZero]
  · intro a ha
    have e : algAdd ((0 : Int), vecZero r, a) ((0 : Int), vecZero r, vecSmul (-1) a) =
        algZero r s := by
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        simp [algAdd, algZero, vecAdd, vecSmul, vecZero]
    have h := phi.map_add ((0 : Int), vecZero r, a) ((0 : Int), vecZero r, vecSmul (-1) a)
    rw [e, phi.map_zero] at h
    constructor
    · have h3 := congrArg Prod.fst h
      simp only [algAdd, algZero] at h3
      rw [ha.1] at h3
      omega
    · have h3 := congrArg (fun p => p.2.1) h
      simp only [algAdd, algZero] at h3
      rw [ha.2] at h3
      funext i
      have h4 := congrFun h3 i
      simp only [vecAdd, vecZero] at h4 ⊢
      omega
  · intro u v
    have e : ((0 : Int), vecZero r, mu1.eval u v) =
        algMul mu1 ((0 : Int), u, vecZero s) ((0 : Int), v, vecZero s) := by
      rw [mul_rad mu1 _ _ rfl rfl]
    have h := phi.map_mul ((0 : Int), u, vecZero s) ((0 : Int), v, vecZero s)
    rw [← e, mul_rad mu2 _ _ (rad_pres phi _ rfl) (rad_pres phi _ rfl)] at h
    rw [h]
    exact ⟨rfl, rfl⟩

theorem part2 {r s : Nat} (mu1 mu2 : SymBilin r s)
    (h1 : IsGeneratedByBilin mu1) (h2 : IsGeneratedByBilin mu2) (phi : LocalAlgIso mu1 mu2) :
    (∀ x : LocalAlg r s, x.1 = 0 → (phi.toFun x).1 = 0) ∧
      (∃ (g : (Fin r → Int) → (Fin r → Int)) (h : (Fin s → Int) → (Fin s → Int)),
        g (vecZero r) = vecZero r ∧
        (∀ u1 u2, g u1 = g u2 → u1 = u2) ∧
        (∀ v, ∃ u, g u = v) ∧
        h (vecZero s) = vecZero s ∧
        (∀ w1 w2, h w1 = h w2 → w1 = w2) ∧
        (∀ u v, h (mu1.eval u v) = mu2.eval (g u) (g v))) := by
  refine ⟨rad_pres phi, fun u => (phi.toFun ((0 : Int), u, vecZero s)).2.1,
    fun w => (phi.toFun ((0 : Int), vecZero r, w)).2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun p => p.2.1) phi.map_zero
  · intro u1 u2 hu
    obtain ⟨X1, hX1⟩ : ∃ X, X = phi.toFun ((0 : Int), u1, vecZero s) := ⟨_, rfl⟩
    obtain ⟨X2, hX2⟩ : ∃ X, X = phi.toFun ((0 : Int), u2, vecZero s) := ⟨_, rfl⟩
    have hu' : X1.2.1 = X2.2.1 := by rw [hX1, hX2]; exact hu
    have a1 : X1.1 = 0 := by rw [hX1]; exact rad_pres phi _ rfl
    have a2 : X2.1 = 0 := by rw [hX2]; exact rad_pres phi _ rfl
    have e : X1 = algAdd X2 ((0 : Int), vecZero r, vecAdd X1.2.2 (vecSmul (-1) X2.2.2)) := by
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · simp [algAdd, a1, a2]
      · simp [algAdd, vecAdd, vecZero, hu']
      · simp [algAdd, vecAdd, vecSmul]
    have h := congrArg (symmIso phi).toFun e
    rw [(symmIso phi).map_add] at h
    have l1 : (symmIso phi).toFun X1 = ((0 : Int), u1, vecZero s) := by
      rw [hX1]; exact phi.left_inv _
    have l2 : (symmIso phi).toFun X2 = ((0 : Int), u2, vecZero s) := by
      rw [hX2]; exact phi.left_inv _
    rw [l1, l2] at h
    have h3 := congrArg (fun p => p.2.1) h
    simp only [algAdd] at h3
    rw [(m2 (symmIso phi) h2 _).2] at h3
    rw [h3]
    funext i
    simp [vecAdd, vecZero]
  · intro v
    obtain ⟨Y, hY⟩ : ∃ Y, Y = phi.invFun ((0 : Int), v, vecZero s) := ⟨_, rfl⟩
    have a1 : Y.1 = 0 := by rw [hY]; exact rad_pres (symmIso phi) _ rfl
    refine ⟨Y.2.1, ?_⟩
    have e : Y = algAdd ((0 : Int), Y.2.1, vecZero s) ((0 : Int), vecZero r, Y.2.2) := by
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        simp [algAdd, vecAdd, vecZero, a1]
    have h := congrArg phi.toFun e
    rw [phi.map_add] at h
    have l : phi.toFun Y = ((0 : Int), v, vecZero s) := by
      rw [hY]; exact phi.right_inv _
    rw [l] at h
    have h3 := congrArg (fun p => p.2.1) h
    simp only [algAdd] at h3
    rw [(m2 phi h1 _).2] at h3
    change (phi.toFun ((0 : Int), Y.2.1, vecZero s)).2.1 = v
    rw [h3]
    funext i
    simp [vecAdd, vecZero]
  · exact congrArg (fun p => p.2.2) phi.map_zero
  · intro w1 w2 hw
    have k1 := m2 phi h1 w1
    have k2 := m2 phi h1 w2
    have e : phi.toFun ((0 : Int), vecZero r, w1) = phi.toFun ((0 : Int), vecZero r, w2) :=
      Prod.ext (by rw [k1.1, k2.1]) (Prod.ext (by rw [k1.2, k2.2]) hw)
    have h := congrArg phi.invFun e
    rw [phi.left_inv, phi.left_inv] at h
    exact congrArg (fun p => p.2.2) h
  · intro u v
    have e : ((0 : Int), vecZero r, mu1.eval u v) =
        algMul mu1 ((0 : Int), u, vecZero s) ((0 : Int), v, vecZero s) := by
      rw [mul_rad mu1 _ _ rfl rfl]
    have h := phi.map_mul ((0 : Int), u, vecZero s) ((0 : Int), v, vecZero s)
    rw [← e, mul_rad mu2 _ _ (rad_pres phi _ rfl) (rad_pres phi _ rfl)] at h
    exact congrArg (fun p => p.2.2) h

theorem smul_closed {s : Nat} (P : (Fin s → Int) → Prop) (h0 : P (vecZero s))
    (hadd : ∀ a b, P a → P b → P (vecAdd a b)) (hneg : ∀ a, P a → P (vecSmul (-1) a))
    (c : Int) (a : Fin s → Int) (ha : P a) : P (vecSmul c a) := by
  induction c using Int.induction_on with
  | zero =>
    have e : vecSmul 0 a = vecZero s := by
      funext i
      simp [vecSmul, vecZero]
    rw [e]
    exact h0
  | succ k ih =>
    have e : vecSmul ((k : Int) + 1) a = vecAdd (vecSmul k a) a := by
      funext i
      simp only [vecSmul, vecAdd]
      ring
    rw [e]
    exact hadd _ _ ih ha
  | pred k ih =>
    have e : vecSmul (-(k : Int) - 1) a = vecAdd (vecSmul (-(k : Int)) a) (vecSmul (-1) a) := by
      funext i
      simp only [vecSmul, vecAdd]
      ring
    rw [e]
    exact hadd _ _ ih (hneg a ha)

theorem mu0_apply (u v : Fin 3 → Int) :
    mu0Eval u v = ![u 0 * v 0, u 0 * v 1 + u 1 * v 0, u 1 * v 1] := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem mu1_apply (u v : Fin 3 → Int) :
    mu1Eval u v = ![u 0 * v 0 + u 1 * v 1 + u 2 * v 2, u 0 * v 1 + u 1 * v 0,
      u 0 * v 2 + u 2 * v 0] := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

def mu0S : SymBilin 3 3 where
  eval := mu0Eval
  symm := by
    intro u v
    funext i
    fin_cases i <;> simp [mu0_apply] <;> ring
  add_left := by
    intro u1 u2 v
    funext i
    fin_cases i <;> simp [mu0_apply, vecAdd] <;> ring
  smul_left := by
    intro c u v
    funext i
    fin_cases i <;> simp [mu0_apply, vecSmul] <;> ring

def mu1S : SymBilin 3 3 where
  eval := mu1Eval
  symm := by
    intro u v
    funext i
    fin_cases i <;> simp [mu1_apply] <;> ring
  add_left := by
    intro u1 u2 v
    funext i
    fin_cases i <;> simp [mu1_apply, vecAdd] <;> ring
  smul_left := by
    intro c u v
    funext i
    fin_cases i <;> simp [mu1_apply, vecSmul] <;> ring

theorem gen0 : IsGeneratedByBilin mu0S := by
  intro P h0 hadd hneg hmu w
  have e : w = vecAdd (vecAdd (vecSmul (w 0) (mu0Eval ![1, 0, 0] ![1, 0, 0]))
      (vecSmul (w 1) (mu0Eval ![1, 0, 0] ![0, 1, 0])))
      (vecSmul (w 2) (mu0Eval ![0, 1, 0] ![0, 1, 0])) := by
    funext i
    fin_cases i <;> simp [mu0_apply, vecAdd, vecSmul]
  rw [e]
  exact hadd _ _ (hadd _ _ (smul_closed P h0 hadd hneg _ _ (hmu _ _))
    (smul_closed P h0 hadd hneg _ _ (hmu _ _))) (smul_closed P h0 hadd hneg _ _ (hmu _ _))

theorem gen1 : IsGeneratedByBilin mu1S := by
  intro P h0 hadd hneg hmu w
  have e : w = vecAdd (vecAdd (vecSmul (w 0) (mu1Eval ![1, 0, 0] ![1, 0, 0]))
      (vecSmul (w 1) (mu1Eval ![1, 0, 0] ![0, 1, 0])))
      (vecSmul (w 2) (mu1Eval ![1, 0, 0] ![0, 0, 1])) := by
    funext i
    fin_cases i <;> simp [mu1_apply, vecAdd, vecSmul]
  rw [e]
  exact hadd _ _ (hadd _ _ (smul_closed P h0 hadd hneg _ _ (hmu _ _))
    (smul_closed P h0 hadd hneg _ _ (hmu _ _))) (smul_closed P h0 hadd hneg _ _ (hmu _ _))

end OMA.Aux_mo_373894

open OMA.S_mo_373894 OMA.Aux_mo_373894 in
theorem OMA.solution : type_of% @OMA.S_mo_373894.main := by
  refine ⟨fun r s mu => part1 mu, fun r s mu1 mu2 h1 h2 phi => part2 mu1 mu2 h1 h2 phi,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r s hr hs hn hsd
    have hr4 : r ≤ 4 := by omega
    have hs4 : s ≤ 4 := by omega
    interval_cases r <;> interval_cases s <;> first | omega | decide
  · decide
  · intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
    have hr : 3 ≤ r := by omega
    have hev : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self r)
    obtain ⟨q, hq⟩ : ∃ q, q = r * (r + 1) / 2 := ⟨_, rfl⟩
    rw [← hq] at hev
    have hr2 : 12 ≤ r * (r + 1) := by nlinarith
    refine ⟨r, 3, by omega, by omega, by omega, ?_, ?_⟩
    · unfold sym2Dim
      rw [← hq]
      omega
    · unfold poonenBound sym2Dim
      rw [← hq]
      have hev' : (2 : Int) * (q : Int) = (r : Int) * ((r : Int) + 1) := by exact_mod_cast hev
      have hr' : (3 : Int) ≤ (r : Int) := by exact_mod_cast hr
      push_cast
      nlinarith
  · intro m hm
    have e : sym2Dim (2 * m) = m * (2 * m + 1) := by
      unfold sym2Dim
      rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    refine ⟨by omega, ?_, ?_⟩
    · rw [e]
      nlinarith
    · unfold poonenBound
      rw [e]
      push_cast
      ring
  · refine ⟨mu0S, mu1S, rfl, rfl, gen0, gen1, ?_⟩
    rintro ⟨phi⟩
    obtain ⟨-, g, h, g0, ginj, -, h0, -, hint⟩ := part2 mu0S mu1S gen0 gen1 phi
    have hz : mu0Eval ![0, 0, 1] ![0, 0, 1] = vecZero 3 := by
      funext i
      fin_cases i <;> simp [mu0_apply, vecZero]
    have hI := hint ![0, 0, 1] ![0, 0, 1]
    change h (mu0Eval ![0, 0, 1] ![0, 0, 1]) = mu1Eval (g ![0, 0, 1]) (g ![0, 0, 1]) at hI
    rw [hz, h0] at hI
    have c0 := congrFun hI 0
    simp [mu1_apply, vecZero] at c0
    have s0 := mul_self_nonneg (g ![0, 0, 1] 0)
    have s1 := mul_self_nonneg (g ![0, 0, 1] 1)
    have s2 := mul_self_nonneg (g ![0, 0, 1] 2)
    have ha : g ![0, 0, 1] 0 = 0 := mul_self_eq_zero.mp (by linarith)
    have hb : g ![0, 0, 1] 1 = 0 := mul_self_eq_zero.mp (by linarith)
    have hc : g ![0, 0, 1] 2 = 0 := mul_self_eq_zero.mp (by linarith)
    have hg : g ![0, 0, 1] = vecZero 3 := by
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have hk := ginj _ _ (hg.trans g0.symm)
    have c := congrFun hk 2
    simp [vecZero] at c
