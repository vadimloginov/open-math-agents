import OMAStatements.S_mo_302628
import Mathlib

-- Problem: mo-302628
-- Upstream: https://mathoverflow.net/questions/302628
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_302628

namespace OMA.Aux_mo_302628

variable {G : Type} (c : ConjAbGrp G)

lemma rightOne (a : G) : c.mul a c.one = a := by
  rw [c.mul_comm, c.one_mul]

lemma co : c.conj c.one = c.one := by
  rw [← c.negOne_sq, c.conj_mul, c.conj_negOne]

lemma io1 : c.inv c.one = c.one := by
  simpa only [rightOne] using c.inv_mul c.one

lemma swap (a b d : G) : c.mul a (c.mul b d) = c.mul b (c.mul a d) := by
  rw [← c.mul_assoc, c.mul_comm a b, c.mul_assoc]

lemma twice (a : G) : c.mul c.negOne (c.mul c.negOne a) = a := by
  rw [← c.mul_assoc, c.negOne_sq, c.one_mul]

lemma cj (z : G) :
    weilMul c (weilMul c (weilJ c) (weilIncl z)) (weilInv c (weilJ c)) =
      weilIncl (c.conj z) := by
  simp only [weilMul, weilJ, weilIncl, weilInv, io1, co, rightOne, c.one_mul]
  rw [c.mul_comm (c.conj z), twice]

noncomputable def val (a : GaussInt) : ℂ := ⟨a.1, a.2⟩

lemma eqv {a b : GaussInt} : a = b ↔ val a = val b := by
  simp [val, Complex.ext_iff, Prod.ext_iff]

lemma vm (a b : GaussInt) : val (gMul a b) = val a * val b := by
  apply Complex.ext <;> simp [val, gMul]

lemma va (a b : GaussInt) : val (gAdd a b) = val a + val b := by
  apply Complex.ext <;> simp [val, gAdd]

lemma vz : val gZero = 0 := by apply Complex.ext <;> simp [val, gZero]
lemma vo : val gOne = 1 := by apply Complex.ext <;> simp [val, gOne]
lemma vn : val (gNeg gOne) = -1 := by apply Complex.ext <;> simp [val, gNeg, gOne]

lemma me (A B : Mat2G) :
    A = B ↔ val A.a = val B.a ∧ val A.b = val B.b ∧
      val A.c = val B.c ∧ val A.d = val B.d := by
  cases A
  cases B
  simp only [Mat2G.mk.injEq, ← eqv]

end OMA.Aux_mo_302628

open OMA.Aux_mo_302628

theorem OMA.solution : type_of% @OMA.S_mo_302628.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G c u v w z
    refine ⟨?_, ?_, ?_, ?_, cj c z⟩
    · obtain ⟨_ | _, a⟩ := u <;> obtain ⟨_ | _, b⟩ := v <;> obtain ⟨_ | _, d⟩ := w <;>
        simp only [weilMul, c.conj_mul, c.conj_invol, c.conj_negOne, c.mul_assoc,
          c.mul_comm, swap]
    · rcases u with ⟨_ | _, a⟩ <;> simp only [weilOne, weilMul, co, c.one_mul]
    · rcases u with ⟨_ | _, a⟩ <;>
        simp only [weilOne, weilMul, weilInv, c.conj_mul, c.conj_invol, c.conj_negOne,
          c.mul_assoc, c.inv_mul, twice]
    · simp only [weilJ, weilMul, co, c.one_mul, rightOne, weilIncl]
  · intro G c ψ h
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro z
      have e : weilMul c (weilJ c) (weilInv c (weilJ c)) = weilOne c := by
        simp only [weilJ, weilMul, weilInv, io1, co, rightOne, c.one_mul, c.negOne_sq, weilOne]
      have t := congrArg ψ e
      rw [h.2, h.1] at t
      rw [← cj, h.2, h.2]
      apply eqv.mpr
      simp only [vm]
      rw [mul_right_comm, ← vm, t, vo, one_mul]
    · dsimp only
      rw [h.1]
      rfl
    · rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ <;> dsimp only <;> rw [h.2] <;> apply eqv.mpr <;>
        simp only [weilMul, weilSgn, vm, vo, vn] <;> ring
    · intro z
      apply eqv.mpr
      simp [weilIncl, weilSgn, vm, vo]
  · intro G c χ h
    have sq : val (χ c.negOne) * val (χ c.negOne) = 1 := by
      rw [← vm, ← h.2, c.negOne_sq, h.1, vo]
    refine ⟨⟨?_, ?_⟩, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [weilOne, indRep, co, h.1, matId]
    · rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ <;>
        simp [me, weilMul, indRep, matMul, c.conj_mul, c.conj_invol, c.conj_negOne,
          h.2, va, vm, vz] <;> (try constructor) <;> ring
    · dsimp only
      rintro ⟨_ | _, a⟩ <;>
        simp [me, indRep, matMul, matScale, weilSgn, va, vm, vz, vo, vn]
    · dsimp only
      constructor
      · simp [me, matMul, matId, va, vm, vz, vo, sq]
      · rintro ⟨_ | _, a⟩ <;>
          simp [me, indRep, matMul, conjChar, c.conj_invol, c.conj_negOne,
            va, vm, vz, vo, ← mul_assoc, sq, mul_right_comm]
    · rintro ⟨z, hz⟩ ⟨a,b⟩ hab he
      obtain ⟨l, hl⟩ := he (weilJ c)
      obtain ⟨k, hk⟩ := he (weilIncl z)
      simp only [weilJ, weilIncl, indRep, matApply, co, h.1, Prod.mk.injEq] at hl hk
      have ha := eqv.mp hl.1
      have hb := eqv.mp hl.2
      have hka := eqv.mp hk.1
      have hkb := eqv.mp hk.2
      simp [va, vm, vz, vo] at ha hb hka hkb
      have bn : val b ≠ 0 := by
        intro e
        rw [e, mul_zero] at hb
        exact hab (Prod.ext (eqv.mpr (hb.trans vz.symm)) (eqv.mpr (e.trans vz.symm)))
      have an : val a ≠ 0 := by
        intro e
        rw [e, mul_zero] at ha
        rcases mul_eq_zero.mp ha with hn | hn
        · rw [hn, zero_mul] at sq
          exact zero_ne_one sq
        · exact bn hn
      exact hz (eqv.mpr ((hka.resolve_right an).trans (hkb.resolve_right bn).symm))
  · exact ⟨⟨rfl, by decide⟩, 1, by decide⟩
