import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1
import Mathlib

-- Step PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R1.H2: hypothesis H2 of reduction PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1.H2 := by
  unfold OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1.H2
  intro m d h1 h2 h3
  unfold Nat.Composite
  exact ⟨by omega, fun hp => by
    have := (Nat.prime_def.mp hp).2 d h3
    omega⟩
