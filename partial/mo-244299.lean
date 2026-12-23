import OMAStatements.S_mo_244299
import Mathlib

-- ID: mo-244299
-- UTC: 2026-12-23T01:59:20Z
-- SHA: 8aad8b654c9a10edaebd40482d31e39301932375
-- Model: GPT-6

open Polynomial AdjoinRoot

-- On the cyclic cubic cover a coefficient action moving the cube root of
-- unity fails to commute with the deck transformation. Take R = K[x].
-- Still needed are the passage to the smooth proper curve and the theorem
-- that good reduction in genus at least two forces trivial inertia action
-- on geometric automorphisms, with K containing a primitive cube root.
theorem OMA.partial_1 {R : Type} [CommRing R] [IsDomain R]
    (f z : R) (hf : f ≠ 0) (hz : z ^ 3 = 1)
    (σ : R →+* R) (hs : σ f = f) (hm : σ z ≠ z) :
    let p : R[X] := X ^ 3 - C f
    ∃ T S : AdjoinRoot p →+* AdjoinRoot p,
      T.comp (of p) = of p ∧ T (root p) = of p z * root p ∧
      S.comp (of p) = (of p).comp σ ∧ S (root p) = root p ∧
      T.comp (T.comp T) = RingHom.id _ ∧ S.comp T ≠ T.comp S := by
  intro p
  have hy : root p ^ 3 = of p f := by
    have h := AdjoinRoot.eval₂_root p
    change eval₂ (of p) (root p) (X ^ 3 - C f) = 0 at h
    simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h
  have ha : p.eval₂ (of p) (of p z * root p) = 0 := by
    change eval₂ _ _ (X ^ 3 - C f) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, mul_pow, hy, ← map_pow, hz, map_one, one_mul, sub_self]
  have hb : p.eval₂ ((of p).comp σ) (root p) = 0 := by
    change eval₂ _ _ (X ^ 3 - C f) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hy, RingHom.comp_apply, hs, sub_self]
  let T := AdjoinRoot.lift (of p) (of p z * root p) ha
  let S := AdjoinRoot.lift ((of p).comp σ) (root p) hb
  refine ⟨T, S, lift_comp_of ha, lift_root ha, lift_comp_of hb, lift_root hb, ?_, ?_⟩
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      simp only [T, RingHom.comp_apply, lift_of, RingHom.id_apply]
    · simp only [T, RingHom.comp_apply, lift_root, map_mul, lift_of, RingHom.id_apply]
      rw [← mul_assoc, ← sq, ← mul_assoc, ← pow_succ, ← map_pow, hz, map_one, one_mul]
  · intro h
    have e := DFunLike.congr_fun h (root p)
    simp only [S, T, RingHom.comp_apply, lift_root, map_mul, lift_of] at e
    have d := congrArg (fun a => a * root p ^ 2) e
    simp only [mul_assoc, ← pow_succ', hy, ← map_mul] at d
    have inj : Function.Injective (of p) :=
      AdjoinRoot.of.injective_of_degree_ne_zero (by
        change degree (X ^ 3 - C f) ≠ 0
        rw [degree_X_pow_sub_C (by decide)]
        simp)
    exact hm (mul_right_cancel₀ hf (inj d))
