import OMAStatements.S_mo_260814
import Mathlib

-- Problem: mo-260814
-- Upstream: https://mathoverflow.net/questions/260814
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p hp k hk hchar hperf halg hn
  constructor
  · have : NeZero ((5 : ℕ) : k) := ⟨by norm_num; exact hn.out⟩
    obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 5
    refine ⟨ζ, hz, ?_⟩
    rintro x ⟨hx, hs⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    refine ⟨⟨i, mul_ne_zero hn.out (pow_ne_zero _ hi)⟩, ?_⟩
    intro a ha hb
    have hz' := hz.pow_of_coprime a (by interval_cases a <;> decide)
    constructor
    · convert hs using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, pow_right_comm, hz'.pow_eq_one, one_pow, one_mul]
    · rintro ⟨c, hc⟩
      have hzero : ∀ j, j ≠ i → x j = 0 := by
        intro j hj
        by_contra h
        exact hj (Fin.ext (hz'.pow_inj j.isLt i.isLt
          ((mul_right_cancel₀ h (hc j)).trans (mul_right_cancel₀ hi (hc i)).symm)))
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hzero j hj]) (by simp)] at hs
      exact pow_ne_zero 5 hi hs
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β ht hd hr he
    constructor
    · have hkill (y : C) (hy : (p : WittVector p k) • y = 0) : y = 0 := by
        obtain ⟨u, rfl⟩ := (hd y).mp hy
        have hu := ht u
        rw [Subsingleton.elim (pull u) 0, map_zero] at hu
        rw [(smul_eq_zero.mp hu.symm).resolve_left hn.out, map_zero]
      intro r hr' x hx
      obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' r hr'
      rw [mul_smul] at hx
      clear hr'
      induction m with
      | zero =>
        rw [pow_zero, one_smul] at hx
        simpa [← mul_smul] using congrArg (fun y : C => (↑(b⁻¹) : WittVector p k) • y) hx
      | succ m ih =>
        rw [pow_succ', mul_smul] at hx
        exact ih (hkill _ hx)
    · let f := AddMonoidHom.id (ZMod 5)
      refine ⟨β f, ?_, (he _).mpr ⟨f, rfl⟩⟩
      intro h
      obtain ⟨g, hg⟩ := (hr f).mp h
      have gz : g = 0 := by
        ext t
        have ht' : (5 : ℕ) • t = 0 := by
          rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        have hgt := congrArg g ht'
        rw [map_nsmul, map_zero, nsmul_eq_mul] at hgt
        exact (mul_eq_zero.mp hgt).resolve_left (by norm_num)
      rw [gz, map_zero] at hg
      exact (by decide : (0 : ZMod 5) ≠ 1) (congrArg (fun q : ZMod 5 →+ ZMod 5 => q 1) hg : (0 : ZMod 5) = 1)
