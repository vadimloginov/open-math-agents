import OMAReductions.R_oeis_a046052_R1
import Mathlib

-- Step oeis-a046052.R1.H2: hypothesis H2 of reduction oeis-a046052.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : OMA.R_oeis_a046052_R1.H2 := by
  unfold OMA.R_oeis_a046052_R1.H2 OMA.S_oeis_a046052.a
  apply OMA.R_oeis_a046052_R1.len_ge_two_of_not_prime
  · norm_num [OMA.S_oeis_a046052.fermat]
  · intro hp
    have hd : 641 ∣ OMA.S_oeis_a046052.fermat 5 := by
      norm_num [OMA.S_oeis_a046052.fermat]
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · norm_num at h
    · norm_num [OMA.S_oeis_a046052.fermat] at h
