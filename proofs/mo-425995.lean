import OMAStatements.S_mo_425995
import Mathlib

-- Problem: mo-425995
-- Upstream: https://mathoverflow.net/questions/425995
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_425995 in
theorem OMA.solution : type_of% @OMA.S_mo_425995.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ u v huv
    have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hvu' : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p
      cases p with
      | none => exact one_ne_zero
      | some a => exact div_ne_zero (sub_ne_zero.mpr a.2.1) (sub_ne_zero.mpr a.2.2)
    · intro p q h
      cases p with
      | none =>
        cases q with
        | none => rfl
        | some b =>
          exfalso
          have hbv : b.1 - v ≠ 0 := sub_ne_zero.mpr b.2.2
          change (1 : K) = (b.1 - u) / (b.1 - v) at h
          rw [eq_div_iff hbv] at h
          exact huv (by linear_combination h)
      | some a =>
        have hav : a.1 - v ≠ 0 := sub_ne_zero.mpr a.2.2
        cases q with
        | none =>
          exfalso
          change (a.1 - u) / (a.1 - v) = (1 : K) at h
          rw [div_eq_iff hav] at h
          exact huv (by linear_combination -h)
        | some b =>
          have hbv : b.1 - v ≠ 0 := sub_ne_zero.mpr b.2.2
          change (a.1 - u) / (a.1 - v) = (b.1 - u) / (b.1 - v) at h
          rw [div_eq_div_iff hav hbv] at h
          have h2 : (a.1 - b.1) * (u - v) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h2 with h3 | h3
          · congr 1
            exact Subtype.ext (sub_eq_zero.mp h3)
          · exact absurd h3 huv'
    · intro z hz
      refine ⟨fun h => h.symm, fun hz1 => ?_⟩
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have e1 : nodalAbelInvVal u v z - u = z * (v - u) / (z - 1) := by
        unfold nodalAbelInvVal
        field_simp
        ring
      have e2 : nodalAbelInvVal u v z - v = (v - u) / (z - 1) := by
        unfold nodalAbelInvVal
        field_simp
        ring
      refine ⟨?_, ?_, ?_⟩
      · intro h
        rw [h, sub_self] at e1
        exact div_ne_zero (mul_ne_zero hz hvu') hz1' e1.symm
      · intro h
        rw [h, sub_self] at e2
        exact div_ne_zero hvu' hz1' e2.symm
      · rw [e1, e2]
        field_simp
    · intro a b c hau hav hbu hbv hc
      have hub : u - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbu)
      have hvb : v - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbv)
      constructor
      · intro h
        have h' := mul_left_cancel₀ hc h
        rw [div_eq_div_iff hub hvb] at h'
        have h2 : (a - b) * (u - v) = 0 := by linear_combination h'
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact sub_eq_zero.mp h3
        · exact absurd h3 huv'
      · intro h
        rw [h, div_self hub, div_self hvb]
    · intro t1 t2 h1 h2 h12
      have h1' : t1 - v ≠ 0 := sub_ne_zero.mpr h1
      have h2' : t2 - v ≠ 0 := sub_ne_zero.mpr h2
      have h12' : t1 - t2 ≠ 0 := sub_ne_zero.mpr h12
      constructor
      · field_simp
        ring
      · exact div_ne_zero huv' (mul_ne_zero h1' h2')
  · intro K _ h2
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 * 4 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h4
    have hA : ∀ t : K, OnNodalCubic (nodalCubicNorm t) := by
      intro t
      unfold OnNodalCubic nodalCubicNorm
      ring
    have hB : ∀ t : K, nodalCubicNorm t = (0, 0) ↔ t = 1 ∨ t = -1 := by
      intro t
      unfold nodalCubicNorm
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨h, _⟩
        have h3 : (t - 1) * (t + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h3 with h5 | h5
        · left; exact sub_eq_zero.mp h5
        · right; exact eq_neg_of_add_eq_zero_left h5
      · rintro (h | h) <;> subst h <;> constructor <;> ring
    have hC : ∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.1 ≠ 0 ∧ nodalCubicNorm (p.2 / p.1) = p := by
      rintro ⟨x, y⟩ hp hne
      unfold OnNodalCubic at hp
      simp only at hp ⊢
      have hx : x ≠ 0 := by
        intro hx
        rw [hx] at hp
        have hy : y = 0 := by
          have : y ^ 2 = 0 := by rw [hp]; ring
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        exact hne (by rw [hx, hy])
      refine ⟨hx, ?_⟩
      have e : (y / x) ^ 2 = x + 1 := by
        rw [div_pow, hp]
        field_simp
      unfold nodalCubicNorm
      rw [e, Prod.mk.injEq]
      constructor
      · ring
      · field_simp
        ring
    refine ⟨hA, hB, hC, ?_, ?_⟩
    · intro p hp hne
      obtain ⟨hx, hpt⟩ := hC p hp hne
      generalize p.2 / p.1 = t at hpt
      subst hpt
      have ht1 : t - 1 ≠ 0 := by
        intro h
        exact hne ((hB t).mpr (Or.inl (sub_eq_zero.mp h)))
      have ht2 : t + 1 ≠ 0 := by
        intro h
        exact hne ((hB t).mpr (Or.inr (eq_neg_of_add_eq_zero_left h)))
      have hsum : (nodalCubicNorm t).2 + (nodalCubicNorm t).1 = (t - 1) * (t + 1) * (t + 1) := by
        unfold nodalCubicNorm
        ring
      have hz : nodalCubicAbel (nodalCubicNorm t) = (t - 1) / (t + 1) := by
        unfold nodalCubicAbel
        rw [hsum]
        unfold nodalCubicNorm
        field_simp
        ring
      have h1z : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by
        field_simp
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsum]
        exact mul_ne_zero (mul_ne_zero ht1 ht2) ht2
      · rw [hz]
        exact div_ne_zero ht1 ht2
      · rw [hz]
        intro h
        rw [div_eq_iff ht2] at h
        exact h2 (by linear_combination -h)
      · rw [hz]
        unfold nodalCubicAbelInv
        rw [h1z]
        unfold nodalCubicNorm
        rw [Prod.mk.injEq]
        constructor
        · field_simp
          ring
        · field_simp
          ring
    · intro z hz hz1
      have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      have hsum : (nodalCubicAbelInv z).2 + (nodalCubicAbelInv z).1 = 8 * z / (1 - z) ^ 3 := by
        unfold nodalCubicAbelInv
        field_simp
        ring
      have hdiff : (nodalCubicAbelInv z).2 - (nodalCubicAbelInv z).1 = 8 * z ^ 2 / (1 - z) ^ 3 := by
        unfold nodalCubicAbelInv
        field_simp
        ring
      refine ⟨?_, ?_, ?_⟩
      · unfold OnNodalCubic nodalCubicAbelInv
        field_simp
        ring
      · intro h
        have h3 : (nodalCubicAbelInv z).1 = 0 := by rw [h]
        unfold nodalCubicAbelInv at h3
        exact div_ne_zero (mul_ne_zero h4 hz) (pow_ne_zero 2 hz1') h3
      · unfold nodalCubicAbel
        rw [hsum, hdiff]
        field_simp
  · intro S J Jtilde alpha alphaTilde proj h1 h2 s1 s2 h
    apply h2
    rw [← h1, ← h1, h]
  · intro K _ h2 x y z h
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have key : ∀ w : K, 4 * w ^ 3 = 0 → w = 0 := by
      intro w hw
      rcases mul_eq_zero.mp hw with h5 | h5
      · exact absurd h5 h4
      · exact pow_eq_zero_iff (by norm_num) |>.mp h5
    exact ⟨key x h.1, key y h.2.1, key z h.2.2⟩
  · intro x y z h
    unfold OnFermatQuartic at h
    have hx : 0 ≤ x ^ 4 := Even.pow_nonneg (by decide) x
    have hy : 0 ≤ y ^ 4 := Even.pow_nonneg (by decide) y
    have hz : 0 ≤ z ^ 4 := Even.pow_nonneg (by decide) z
    have key : ∀ w : Int, w ^ 4 = 0 → w = 0 := fun w hw => pow_eq_zero_iff (by norm_num) |>.mp hw
    exact ⟨key x (by linarith), key y (by linarith), key z (by linarith)⟩
