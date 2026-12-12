import OMAStatements.S_mo_442916
import Mathlib

-- Problem: mo-442916
-- Upstream: https://mathoverflow.net/questions/442916
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.X_mo_442916

open OMA.S_mo_442916

theorem add_zero' {V : Type} (M : ZModData V) (x : V) : M.add x M.zero = x := by
  rw [M.add_comm]; exact M.zero_add x

theorem add_left_cancel' {V : Type} (M : ZModData V) (a x y : V)
    (h : M.add a x = M.add a y) : x = y := by
  have h2 : M.add (M.neg a) (M.add a x) = M.add (M.neg a) (M.add a y) := by rw [h]
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg a) a, M.add_neg, M.zero_add,
    M.zero_add] at h2
  exact h2

theorem smul_zero_left {V : Type} (M : ZModData V) (x : V) : M.smul 0 x = M.zero := by
  have h : M.add (M.smul 0 x) (M.smul 0 x) = M.add (M.smul 0 x) M.zero := by
    rw [← M.add_smul, add_zero', Int.add_zero]
  exact add_left_cancel' M _ _ _ h

theorem neg_eq_smul {V : Type} (M : ZModData V) (x : V) : M.neg x = M.smul (-1) x := by
  apply add_left_cancel' M x
  have h : M.add (M.smul 1 x) (M.smul (-1) x) = M.zero := by
    rw [← M.add_smul]
    have e : (1 : Int) + -1 = 0 := by decide
    rw [e]
    exact smul_zero_left M x
  rw [M.smul_one] at h
  rw [M.add_neg, h]

theorem cs_eq {V : Type} {M : ZModData V} (R : SL2Rep M) (lam : Int) (v : V) :
    cartanShift R lam v = M.add (R.H v) (M.smul (-lam) v) := by
  unfold cartanShift
  have e : -1 * lam = -lam := by omega
  rw [neg_eq_smul, ← M.smul_mul, e]

theorem eq_add_of_sub {V : Type} (M : ZModData V) (a b c : V)
    (h : M.add a (M.neg b) = c) : a = M.add b c := by
  rw [← h, M.add_comm a, ← M.add_assoc, M.add_neg, M.zero_add]

theorem map_zero_of {V : Type} (M : ZModData V) (f : V → V)
    (hf : ∀ c x, f (M.smul c x) = M.smul c (f x)) : f M.zero = M.zero := by
  have h := hf 0 M.zero
  rw [smul_zero_left M, smul_zero_left M] at h
  exact h

theorem shiftE {V : Type} {M : ZModData V} (R : SL2Rep M) (lam : Int) (v : V) :
    cartanShift R (lam + 2) (R.E v) = R.E (cartanShift R lam v) := by
  rw [cs_eq, cs_eq, R.E_add, R.E_smul, eq_add_of_sub M _ _ _ (R.bracket_HE v), M.add_assoc,
    ← M.add_smul]
  have e : (2 : Int) + -(lam + 2) = -lam := by omega
  rw [e]

theorem shiftF {V : Type} {M : ZModData V} (R : SL2Rep M) (lam : Int) (v : V) :
    cartanShift R (lam - 2) (R.F v) = R.F (cartanShift R lam v) := by
  rw [cs_eq, cs_eq, R.F_add, R.F_smul, eq_add_of_sub M _ _ _ (R.bracket_HF v), M.add_assoc,
    ← M.add_smul]
  have e : (-2 : Int) + -(lam - 2) = -lam := by omega
  rw [e]

end OMA.X_mo_442916

theorem OMA.solution : type_of% @OMA.S_mo_442916.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V M R lam v
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · rw [OMA.X_mo_442916.shiftE, h]
      exact OMA.X_mo_442916.map_zero_of M R.E R.E_smul
    · rw [OMA.X_mo_442916.shiftF, h]
      exact OMA.X_mo_442916.map_zero_of M R.F R.F_smul
    · rw [OMA.X_mo_442916.shiftE, OMA.X_mo_442916.shiftE, h]
      exact OMA.X_mo_442916.map_zero_of M R.E R.E_smul
    · rw [OMA.X_mo_442916.shiftF, OMA.X_mo_442916.shiftF, h]
      exact OMA.X_mo_442916.map_zero_of M R.F R.F_smul
  · intro lam
    have hk : ∀ k : Nat,
        OMA.S_mo_442916.cartanShift (OMA.S_mo_442916.thickVerma lam) (lam - 2 * Int.ofNat k)
            (fun _ => 0, OMA.S_mo_442916.basisVec k) =
          (OMA.S_mo_442916.basisVec k, fun _ => 0) ∧
        (OMA.S_mo_442916.basisVec k, fun _ => 0) ≠ OMA.S_mo_442916.thickSeqMod.zero ∧
        OMA.S_mo_442916.cartanShift (OMA.S_mo_442916.thickVerma lam) (lam - 2 * Int.ofNat k)
            (OMA.S_mo_442916.basisVec k, fun _ => 0) =
          OMA.S_mo_442916.thickSeqMod.zero := by
      intro k
      have hb0 : ∀ j, j ≠ k → OMA.S_mo_442916.basisVec k j = 0 := fun j hj => if_neg hj
      have hb1 : OMA.S_mo_442916.basisVec k k = 1 := if_pos rfl
      refine ⟨?_, ?_, ?_⟩
      · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · show (lam - 2 * Int.ofNat j) * 0 + OMA.S_mo_442916.basisVec k j +
            -((lam - 2 * Int.ofNat k) * 0) = OMA.S_mo_442916.basisVec k j
          rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.neg_zero, Int.add_zero]
        · show (lam - 2 * Int.ofNat j) * OMA.S_mo_442916.basisVec k j +
            -((lam - 2 * Int.ofNat k) * OMA.S_mo_442916.basisVec k j) = 0
          by_cases hj : j = k
          · subst hj
            exact Int.add_right_neg _
          · rw [hb0 j hj, Int.mul_zero, Int.mul_zero, Int.neg_zero, Int.add_zero]
      · intro h
        have h0 : OMA.S_mo_442916.basisVec k k = 0 := congrFun (congrArg Prod.fst h) k
        rw [hb1] at h0
        exact absurd h0 (by decide)
      · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · show (lam - 2 * Int.ofNat j) * OMA.S_mo_442916.basisVec k j + 0 +
            -((lam - 2 * Int.ofNat k) * OMA.S_mo_442916.basisVec k j) = 0
          rw [Int.add_zero]
          by_cases hj : j = k
          · subst hj
            exact Int.add_right_neg _
          · rw [hb0 j hj, Int.mul_zero, Int.mul_zero, Int.neg_zero, Int.add_zero]
        · show (lam - 2 * Int.ofNat j) * 0 + -((lam - 2 * Int.ofNat k) * 0) = 0
          rw [Int.mul_zero, Int.mul_zero, Int.neg_zero, Int.add_zero]
    refine ⟨hk, ?_, ?_⟩
    · intro hs
      obtain ⟨h1, h2, h3⟩ := hk 0
      have h4 := hs (lam - 2 * Int.ofNat 0) (fun _ => 0, OMA.S_mo_442916.basisVec 0)
        (by rw [h1]; exact h3)
      rw [h1] at h4
      exact h2 h4
    · rintro ⟨s, hs⟩
      have hH : (OMA.S_mo_442916.stdVerma lam).H (OMA.S_mo_442916.basisVec 0) =
          OMA.S_mo_442916.natSeqMod.smul lam (OMA.S_mo_442916.basisVec 0) := by
        funext k
        show (lam - 2 * Int.ofNat k) * OMA.S_mo_442916.basisVec 0 k =
          lam * OMA.S_mo_442916.basisVec 0 k
        by_cases hk0 : k = 0
        · subst hk0
          show (lam - 2 * 0) * OMA.S_mo_442916.basisVec 0 0 = lam * OMA.S_mo_442916.basisVec 0 0
          rw [Int.mul_zero, Int.sub_zero]
        · have hz : OMA.S_mo_442916.basisVec 0 k = 0 := if_neg hk0
          rw [hz, Int.mul_zero, Int.mul_zero]
      have e := s.map_H (OMA.S_mo_442916.basisVec 0)
      rw [hH, s.map_smul] at e
      have e2 := hs (OMA.S_mo_442916.basisVec 0)
      have e3 : (s.toFun (OMA.S_mo_442916.basisVec 0)).2 0 = 1 := by
        have h0 : (s.toFun (OMA.S_mo_442916.basisVec 0)).2 0 = OMA.S_mo_442916.basisVec 0 0 :=
          congrFun e2 0
        rw [h0]; exact if_pos rfl
      have e4 : lam * (s.toFun (OMA.S_mo_442916.basisVec 0)).1 0 =
          (lam - 2 * Int.ofNat 0) * (s.toFun (OMA.S_mo_442916.basisVec 0)).1 0 +
            (s.toFun (OMA.S_mo_442916.basisVec 0)).2 0 :=
        congrFun (congrArg Prod.fst e) 0
      have e5 : (lam - 2 * Int.ofNat 0) = lam := by
        show lam - 2 * 0 = lam
        omega
      rw [e5, e3] at e4
      generalize lam * (s.toFun (OMA.S_mo_442916.basisVec 0)).1 0 = z at e4
      omega
  · refine ⟨?_, ?_⟩
    · intro p lam t₁ t₂ hne h1 h2 heq
      have a1 : 2 * t₁ * p t₁ = lam * p t₁ := congrFun heq t₁
      have a2 : 2 * t₂ * p t₂ = lam * p t₂ := congrFun heq t₂
      have b1 := Int.eq_of_mul_eq_mul_right h1 a1
      have b2 := Int.eq_of_mul_eq_mul_right h2 a2
      omega
    · intro lam heq
      have a1 : (2 : Int) * 0 * 1 = lam * 1 := congrFun heq 0
      have a2 : (2 : Int) * 1 * 1 = lam * 1 := congrFun heq 1
      omega
  · intro lam
    unfold OMA.S_mo_442916.IsCartanSemisimple
    intro lam' u h
    funext k
    have hk : (lam - 2 * Int.ofNat k) * ((lam - 2 * Int.ofNat k) * u k + -(lam' * u k)) +
        -(lam' * ((lam - 2 * Int.ofNat k) * u k + -(lam' * u k))) = 0 := congrFun h k
    show (lam - 2 * Int.ofNat k) * u k + -(lam' * u k) = 0
    generalize lam - 2 * Int.ofNat k = A at hk ⊢
    generalize u k = x at hk ⊢
    generalize hY : A * x + -(lam' * x) = Y at hk ⊢
    have e : (A - lam') * Y = 0 := by
      rw [Int.sub_mul, Int.sub_eq_add_neg]
      exact hk
    rcases Int.mul_eq_zero.mp e with h0 | h0
    · have hAl : A = lam' := by omega
      rw [← hY, hAl]
      exact Int.add_right_neg _
    · exact h0
