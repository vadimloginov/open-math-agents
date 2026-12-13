import OMAStatements.S_mo_443018
import Mathlib

-- Problem: mo-443018
-- Upstream: https://mathoverflow.net/questions/443018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨fun M _ => (multiplesHom M).symm.bijective, ?_, ?_, ?_, ?_⟩
  · intro G _
    constructor
    · intro f g h
      apply AddMonoidHom.ext_int
      simpa using DFunLike.congr_fun h 1
    · intro f
      refine ⟨zmultiplesHom G (f 1), AddMonoidHom.ext_nat ?_⟩
      simp
  · intro K _ f hf
    let : CharZero K := by
      constructor
      intro m n h
      have e : f (m : ℤ) = f (n : ℤ) := by simpa using h
      exact_mod_cast hf e
    exact ⟨Rat.castHom K, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  · intro n hn q
    refine ⟨q / n, ?_⟩
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  · rintro H ⟨q, hq, hn⟩
    refine ⟨q.num, Rat.num_ne_zero.mpr hn, ?_⟩
    rw [← Rat.den_mul_eq_num, ← nsmul_eq_mul]
    exact H.nsmul_mem hq _
