import OMAStatements.S_mo_196006
import Mathlib

-- Problem: mo-196006
-- Upstream: https://mathoverflow.net/questions/196006
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_196006
open OMA.S_mo_196006 Matrix
variable {n : ℕ} {R : Type} [CommRing R]

def block (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => Fin.lastCases (eLast n R j) (fun k => Fin.lastCases (v k) (A k) j) i

variable (A B : Matrix (Fin n) (Fin n) R) (v w : Fin n → R)

lemma bm : block A v * block B w = block (A * B) (A *ᵥ w + v) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, block, eLast, mulVec, dotProduct]

lemma bo : block (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [block, eLast, one_apply]
  intro h
  exact (Fin.castSucc_ne_last _ h.symm).elim

lemma bu : unipotentEmbed v = block 1 v := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [block, unipotentEmbed, one_apply]

lemma bl : leviEmbed A = block A 0 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [block, leviEmbed]

lemma bi (h : block A v = block B w) : v = w ∧ A = B := by
  constructor
  · funext i
    simpa [block] using congrArg (fun M => M (Fin.castSucc i) (Fin.last n)) h
  · ext i j
    simpa [block] using congrArg (fun M => M (Fin.castSucc i) (Fin.castSucc j)) h

variable (M N : Matrix (Fin (n+1)) (Fin (n+1)) R)

lemma rowE : eLast n R ᵥ* M = M (Fin.last n) := by
  funext j
  simp [vecMul, dotProduct, eLast]

lemma rowI (h : IsMirabolic M) (e : M * N = 1) (f : N * M = 1) :
    IsMirabolic N := by
  refine ⟨?_, ⟨⟨N,M,f,e⟩, rfl⟩⟩
  have t : eLast n R ᵥ* M = eLast n R := (rowE M).trans (funext h.1)
  have s := vecMul_vecMul (eLast n R) M N
  rw [t, e, vecMul_one, rowE] at s
  exact congrFun s

lemma decomp (h : IsMirabolic M) :
    ∃ (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R), M = block A v := by
  refine ⟨Matrix.of fun i j => M i.castSucc j.castSucc, fun i => M i.castSucc (Fin.last n), ?_⟩
  ext i j
  cases i using Fin.lastCases
  · simpa [block] using h.1 j
  · cases j using Fin.lastCases <;> simp [block]

lemma good (h : IsUnit A) : IsMirabolic (block A v) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨by simp [block], ⟨⟨block ↑u v, block ↑u⁻¹ (-(↑u⁻¹ *ᵥ v)), ?_, ?_⟩, rfl⟩⟩ <;>
    simp [bm, mulVec_neg, mulVec_mulVec, bo]

lemma reach {K : Type} [Field K] (x : Fin n → K) (hx : x ≠ 0) :
    ∃ U : (Matrix (Fin n) (Fin n) K)ˣ, (1 : Fin n → K) ᵥ* U.val = x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let D := Matrix.of fun (k j : Fin n) => if k = i then x j - 1 else 0
  have act (y : Fin n → K) (j : Fin n) :
      (y ᵥ* (1 + D)) j = y j + y i * (x j - 1) := by
    rw [vecMul_add, vecMul_one, Pi.add_apply]
    simp [vecMul, dotProduct, D, mul_ite]
  have hu : IsUnit (1 + D) := by
    apply vecMul_injective_iff_isUnit.mp
    intro y z h
    change y ᵥ* (1 + D) = z ᵥ* (1 + D) at h
    have e := congrFun h i
    rw [act, act] at e
    have t : y i = z i := mul_right_cancel₀ hi (by linear_combination e)
    funext j
    have a := congrFun h j
    rw [act, act, t] at a
    exact add_right_cancel a
  obtain ⟨U,hU⟩ := hu
  refine ⟨U, ?_⟩
  rw [hU]
  funext j
  simp [act]

end OMA.Aux_mo_196006

open OMA.Aux_mo_196006 OMA.S_mo_196006 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_196006.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R inst
    refine ⟨?_, ?_, rowI⟩
    · rw [← bo]
      exact good _ _ isUnit_one
    · intro M N h k
      refine ⟨?_, h.2.mul k.2⟩
      have s := vecMul_vecMul (eLast n R) M N
      rw [rowE, funext h.1, rowE, funext k.1, rowE] at s
      exact congrFun s.symm
  · intro n R inst
    simp only [bu, bl]
    refine ⟨bo, ?_, fun v => good _ v isUnit_one, fun v w h => (bi _ _ v w h).1,
      bo, ?_, fun A h => good A _ h, fun A B h => (bi A B _ _ h).2, ?_, ?_⟩
    · intro v w
      simp [bm, add_comm]
    · intro A B
      simp [bm]
    · intro A B v h
      simp [bm, h]
    · intro M
      simp only [bm, one_mul, one_mulVec, zero_add]
      constructor
      · intro h
        obtain ⟨u, rfl⟩ := h.2
        obtain ⟨A,v,e⟩ := decomp _ h
        obtain ⟨B,w,f⟩ := decomp _ (rowI _ _ h u.val_inv u.inv_val)
        have p := u.val_inv
        have q := u.inv_val
        rw [e, f, bm, ← bo] at p q
        refine ⟨v,A,⟨⟨A,B,(bi _ _ _ _ p).2,(bi _ _ _ _ q).2⟩,rfl⟩,e,?_⟩
        intro w' B' g
        exact bi _ _ _ _ (g.symm.trans e)
      · rintro ⟨v,A,h,rfl,_⟩
        exact good A v h
  · intro n K inst
    constructor
    · intro A x h hx e
      exact hx (vecMul_injective_of_isUnit h (e.trans (zero_vecMul A).symm))
    · intro x y hx hy
      obtain ⟨U,hu⟩ := reach x hx
      obtain ⟨V,hv⟩ := reach y hy
      refine ⟨(U⁻¹).val * V.val, (U⁻¹).isUnit.mul V.isUnit, ?_⟩
      rw [← hu, vecMul_vecMul, ← mul_assoc, Units.mul_inv, one_mul, hv]
  · intro n R inst A h
    rw [rowE]
    exact ⟨fun e => ⟨congrFun e, h⟩, fun k => funext k.1⟩
