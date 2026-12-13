import OMAStatements.S_mo_337929
import Mathlib

-- Problem: mo-337929
-- Upstream: https://mathoverflow.net/questions/337929
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_337929.main := by
  intro n hn
  have act (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) :
      OMA.S_mo_337929.glAct A (Projectivization.mk ℂ v hv) =
        Projectivization.mk ℂ (A.val.mulVec v) (by
          intro h
          apply hv
          simpa [Matrix.mulVec_mulVec, A.inv_val] using congrArg (Matrix.mulVec A.inv) h) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p
    induction p with
    | h v hv =>
      simp [OMA.S_mo_337929.glAct, Projectivization.map_mk]
  · intro A B p
    induction p with
    | h v hv =>
      rw [act, act B, act A]
      simp [Matrix.mulVec_mulVec]
  · intro A
    constructor
    · intro h
      have eigen (v : Fin n → ℂ) (hv : v ≠ 0) :
          ∃ c : ℂˣ, (c : ℂ) • v = A.val.mulVec v := by
        have e := h (Projectivization.mk ℂ v hv)
        rw [act, Projectivization.mk_eq_mk_iff] at e
        exact e
      have off (i j : Fin n) (hij : i ≠ j) : A.val i j = 0 := by
        obtain ⟨d, hd⟩ := eigen (Pi.single j 1) (by
          intro he
          simpa using congrFun he j)
        rw [Matrix.mulVec_single_one] at hd
        simpa [Pi.single_eq_of_ne hij] using (congrFun hd i).symm
      obtain ⟨c, hc⟩ := eigen 1 (by
        intro he
        simpa using congrFun he ⟨0, hn⟩)
      refine ⟨c, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst j
        have hi := congrFun hc i
        simp [Matrix.mulVec, dotProduct] at hi
        rw [Finset.sum_eq_single i (fun k _ hk => off i k hk.symm)
          (by simp)] at hi
        simpa using hi.symm
      · simp [off i j hij, hij]
    · rintro ⟨c, hc⟩ p
      induction p with
      | h v hv =>
        rw [act, Projectivization.mk_eq_mk_iff]
        refine ⟨c, ?_⟩
        change (c : ℂ) • v = A.val.mulVec v
        rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
