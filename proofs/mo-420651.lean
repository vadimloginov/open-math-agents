import OMAStatements.S_mo_420651
import Mathlib

-- Problem: mo-420651
-- Upstream: https://mathoverflow.net/questions/420651
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_420651

theorem OMA.solution : type_of% @OMA.S_mo_420651.main := by
  constructor
  · have one : cornerEmbed 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cornerEmbed]
    have mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
        cornerEmbed (A * B) = cornerEmbed A * cornerEmbed B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_succ]
    have adj (A : Matrix (Fin 2) (Fin 2) ℂ) :
        star (cornerEmbed A) = cornerEmbed (star A) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cornerEmbed, Matrix.star_apply]
    let f : Matrix.unitaryGroup (Fin 2) ℂ → Matrix.unitaryGroup (Fin 3) ℂ :=
      fun U => ⟨cornerEmbed U.val, by
        constructor
        · rw [adj, ← mul, U.property.1, one]
        · rw [adj, ← mul, U.property.2, one]⟩
    refine ⟨{ toFun := f, map_one' := Subtype.ext one,
              map_mul' := fun A B => Subtype.ext (mul A.val B.val) }, fun _ => rfl, ?_⟩
    intro A B h
    have e : cornerEmbed A.val = cornerEmbed B.val := congrArg Subtype.val h
    apply Subtype.ext
    ext i j
    let k : Fin 2 → Fin 3 := ![0, 2]
    have eq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (k i) (k j)) e
    fin_cases i <;> fin_cases j <;> exact eq
  · intro H V W _ _ _ _ _ ρV ρW irr T ne equiv
    apply LinearMap.range_eq_top.mp
    refine (irr (LinearMap.range T) ?_).resolve_left (fun h => ne (LinearMap.range_eq_bot.mp h))
    rintro h _ ⟨v, rfl⟩
    exact ⟨ρV h v, equiv h v⟩
