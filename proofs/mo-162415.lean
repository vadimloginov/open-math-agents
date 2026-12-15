import OMAStatements.S_mo_162415
import Mathlib

-- Problem: mo-162415
-- Upstream: https://mathoverflow.net/questions/162415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_162415

theorem OMA.solution : type_of% @OMA.S_mo_162415.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    refine ⟨?_, ?_, ⟨fun x => ⟨R.pi0Map x.val, x.property⟩, fun _ => rfl⟩,
      fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
    · rw [R.pi0Map_one]
      exact ⟨R.Pi0.one, R.Pi0.one_mul _⟩
    · intro x y
      obtain ⟨a, ha⟩ := x.property
      obtain ⟨b, hb⟩ := y.property
      rw [R.pi0Map_mul]
      refine ⟨R.Pi0.mul b a, ?_⟩
      rw [R.Pi0.mul_assoc, ← R.Pi0.mul_assoc (R.pi0Map y.val), hb,
        R.Pi0.one_mul, ha]
  · intro A R k hk
    have h : IsTrivialHom (A.CAlgHom (A.F (A.sphere k)) R) := by
      rw [A.F_neg_initial k hk]
      exact A.S0_initial R
    obtain ⟨⟨f, _⟩, uniq⟩ := h
    refine ⟨⟨A.adjFwd _ _ f, trivial⟩, ?_⟩
    intro x y
    exact (A.adj_right _ _ x).symm.trans
      ((congrArg (A.adjFwd (A.sphere k) R) (uniq (A.adjBwd _ _ x) (A.adjBwd _ _ y))).trans
        (A.adj_right _ _ y))
  · let M : OMA.S_mo_162415.CommMonoid :=
      ⟨Int, 1, Int.mul, Int.mul_assoc, Int.mul_comm, Int.one_mul⟩
    let R : RingSpectrumData := ⟨M, M, id, rfl, fun _ _ => rfl, fun _ => Int⟩
    refine ⟨R, ⟨(0 : Int), (1 : Int), by exact Int.zero_ne_one⟩, ?_, ?_⟩
    · refine ⟨⟨(1 : Int), (1 : Int), rfl⟩, ⟨(-1 : Int), (-1 : Int), rfl⟩, ?_⟩
      intro h
      have e : (1 : Int) = -1 := congrArg Subtype.val h
      exact absurd e (by decide)
    · refine ⟨(0 : Int), ?_⟩
      rintro ⟨y, hy⟩
      change (0 : Int) * y = 1 at hy
      exact Int.zero_ne_one ((Int.zero_mul y).symm.trans hy)
