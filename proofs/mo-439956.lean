import OMAStatements.S_mo_439956
import Mathlib

-- Problem: mo-439956
-- Upstream: https://mathoverflow.net/questions/439956
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_439956.main := by
  intro cross conjVec dot cliff
  constructor
  · rintro v ⟨⟨a, b⟩, c, d⟩
    apply Prod.ext <;> apply Prod.ext
    · dsimp [cliff, dot, cross, conjVec, smul_eq_mul]
      ring
    · funext i
      fin_cases i <;> dsimp [cliff, dot, cross, conjVec, smul_eq_mul] <;> ring
    · funext i
      fin_cases i <;> dsimp [cliff, dot, cross, conjVec, smul_eq_mul] <;> ring
    · dsimp [cliff, dot, cross, conjVec, smul_eq_mul]
      ring
  constructor
  · rintro v ⟨a,b⟩ ⟨c,d⟩
    constructor <;> apply Prod.ext
    · simp [cliff, dot]
    · funext i
      fin_cases i <;> simp [cliff, cross]
    · funext i
      fin_cases i <;> simp [cliff, cross]
    · simp [cliff, dot]
  refine ⟨fun A => A.property.2, ?_⟩
  rintro D l ⟨p,m⟩ hl hn hp hm he
  change p ≠ 0 ∧ m ≠ 0
  constructor
  · intro h
    subst p
    have H := fun v => hm v m
    simp only [he, Prod.smul_fst, smul_eq_zero, hl, false_or] at H
    obtain ⟨c,d⟩ := m
    apply hn
    congr 1
    apply Prod.ext
    · funext i
      fin_cases i
      · simpa [cliff, dot, conjVec] using congrArg Prod.fst (H ![1,0,0])
      · simpa [cliff, dot, conjVec] using congrArg Prod.fst (H ![0,1,0])
      · simpa [cliff, dot, conjVec] using congrArg Prod.fst (H ![0,0,1])
    · simpa [cliff, cross, conjVec] using congrArg (fun x => x.2 0) (H ![1,0,0])
  · intro h
    subst m
    have H := fun v => hp v p
    simp only [he, Prod.smul_snd, smul_eq_zero, hl, false_or] at H
    obtain ⟨a,b⟩ := p
    apply hn
    congr 1
    apply Prod.ext
    · simpa [cliff, cross, conjVec] using congrArg (fun x => x.1 0) (H ![1,0,0])
    · funext i
      fin_cases i
      · simpa [cliff, dot] using congrArg Prod.snd (H ![1,0,0])
      · simpa [cliff, dot] using congrArg Prod.snd (H ![0,1,0])
      · simpa [cliff, dot] using congrArg Prod.snd (H ![0,0,1])
