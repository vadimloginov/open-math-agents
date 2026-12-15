import OMAStatements.S_mo_173556
import Mathlib

-- Problem: mo-173556
-- Upstream: https://mathoverflow.net/questions/173556
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_173556
namespace OMA.Aux_mo_173556

def G (z : ℤ × ℤ) : GaussianInt := ⟨z.1, z.2⟩

lemma gm (z w : ℤ × ℤ) : G (gaussMul z w) = G z * G w := by
  apply Zsqrtd.ext <;> simp [G, gaussMul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

lemma gp (z : ℤ × ℤ) (n : ℕ) : G (gaussPow z n) = G z ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [gaussPow, gm, ih, pow_succ']

lemma sep {p q : ℕ} (lt : p < q)
    (h : G (2,1) ^ p * G (2,-1) ^ q = G (2,1) ^ q * G (2,-1) ^ p) : False := by
  have a : G (2,1) ≠ 0 := by decide
  have b : G (2,-1) ≠ 0 := by decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [add_assoc, pow_add _ p, pow_add _ p, ← mul_assoc, mul_right_comm (G (2,1) ^ p) (_ ^ (n + 1))] at h
  have e := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero p a) (pow_ne_zero p b)) h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨2, by decide⟩
  have fa : f (G (2,1)) ≠ 0 := by unfold f; decide
  have fb : f (G (2,-1)) = 0 := by unfold f; decide
  have t := congrArg f e
  rw [map_pow, map_pow, fb, zero_pow (Nat.succ_ne_zero n)] at t
  exact pow_ne_zero _ fa t.symm

end OMA.Aux_mo_173556

open OMA.Aux_mo_173556

theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F _ _ σ χ
    have hz : σ.conj 0 = 0 := by
      simpa using (σ.map_add 0 0).symm
    have hn (x : E) : σ.conj (-x) = -σ.conj x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← σ.map_add, neg_add_cancel, hz]
    have ho : conjUnit σ ⟨1, one_ne_zero⟩ = ⟨1, one_ne_zero⟩ := Subtype.ext σ.map_one
    refine ⟨?_, by simp [indWeilParam, ho, χ.map_one], ?_⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
      cases i <;> cases j <;> cases k <;>
        refine Prod.ext rfl ?_ <;> apply Subtype.ext <;>
        simp [weilMul, σ.map_mul, σ.invol, hn, mul_assoc]
    · have cm (x y : {z : E // z ≠ 0}) :
          conjUnit σ ⟨x.val * y.val, mul_ne_zero x.property y.property⟩ =
          ⟨(conjUnit σ x).val * (conjUnit σ y).val, mul_ne_zero (conjUnit σ x).property (conjUnit σ y).property⟩ :=
        Subtype.ext (σ.map_mul _ _)
      have cc (x : {z : E // z ≠ 0}) : conjUnit σ (conjUnit σ x) = x :=
        Subtype.ext (σ.invol _)
      have cn : conjUnit σ ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ = ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ :=
        Subtype.ext (by simp [conjUnit, hn, σ.map_one])
      let m (x y : {z : E // z ≠ 0}) : {z : E // z ≠ 0} :=
        ⟨x.val * y.val, mul_ne_zero x.property y.property⟩
      rintro ⟨i,x⟩ ⟨j,y⟩
      cases i <;> cases j
      · change indWeilParam σ χ (false, m x y) = _
        simp [indWeilParam, mat2Mul, m, cm, χ.map_mul]
      · change indWeilParam σ χ (true, m (conjUnit σ x) y) = _
        simp [indWeilParam, mat2Mul, m, cm, cc, χ.map_mul, mul_left_comm]
      · change indWeilParam σ χ (true, m x y) = _
        simp [indWeilParam, mat2Mul, m, cm, χ.map_mul, mul_assoc]
      · have he : weilMul σ (true,x) (true,y) =
            (false, m ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ (m (conjUnit σ x) y)) := by
          refine Prod.ext rfl ?_
          apply Subtype.ext
          simp [weilMul, m, conjUnit]
        rw [he]
        have mm (u v) : χ.toFun (m u v) = χ.toFun u * χ.toFun v := χ.map_mul u v
        have mc (u v) : conjUnit σ (m u v) = m (conjUnit σ u) (conjUnit σ v) := cm u v
        simp only [indWeilParam, mat2Mul, mc, cc, cn, mm]
        congr 1 <;> ring
  · intro E F _ _ σ χ
    constructor
    · rintro ⟨z,hz⟩ ⟨x,y⟩ hv h
      have d := h (false,z)
      have j := h (true,z)
      simp [indWeilParam, mat2Apply] at d j
      have e : x * y * (χ.toFun z - χ.toFun (conjUnit σ z)) = 0 := by
        linear_combination -d
      have xy := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hz)
      rcases mul_eq_zero.mp xy with rfl | rfl
      · simp [χ.ne_zero] at j
        simp [j] at hv
      · simp [χ.ne_zero] at j
        simp [j] at hv
    · rintro h ⟨s,hs⟩ hi
      apply hi (s,1) (by simp)
      rintro ⟨i,z⟩
      cases i <;> simp [indWeilParam, mat2Apply, ← h z, ← hs] <;> ring
  · intro E F _ _ σ χ
    refine ⟨?_, ?_, ?_⟩
    · intro z
      simp [indWeilParam, mat2Apply]
    · intro z
      have cc : conjUnit σ (conjUnit σ z) = z := Subtype.ext (σ.invol _)
      simp [indWeilParam, mat2Mul, cc, mul_comm]
    · rintro ⟨i,z⟩
      cases i <;> simp [indWeilParam, mat2Mul, mat2Scale, weilSgn]
  · intro p q
    constructor
    · intro h
      have e := congrArg G (h (2,1) (by decide))
      simp only [gm, gp, gaussConj] at e
      rcases lt_trichotomy p q with l | l | l
      · exact (sep l e).elim
      · exact l
      · exact (sep l e.symm).elim
    · rintro rfl z _
      rfl
