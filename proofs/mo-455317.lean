import OMAStatements.S_mo_455317
import Mathlib

-- Problem: mo-455317
-- Upstream: https://mathoverflow.net/questions/455317
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_455317

theorem OMA.solution : type_of% @OMA.S_mo_455317.main := by
  have cube {K : Type} [Field K] (w : K) (h : w^2 + w + 1 = 0) : w^3 = 1 := by
    linear_combination (w - 1) * h
  have power {K : Type} [Field K] (w : K) (h : w^3 = 1) (n : ℕ) (hn : 3 ∣ n) :
      w^n = 1 := by
    obtain ⟨k, rfl⟩ := hn
    rw [pow_mul, h, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ I w hI hw
    have hi : I ≠ 0 := by
      intro e
      simp [e] at hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      have h := cube w hw
      have h6 : w^6 = 1 := power w h 6 (by decide)
      simp [FermatCurve, DiagConic, mul_pow, h, h6, ← pow_mul] at hp ⊢
      exact hp
    · intro p hp
      simp [FermatCurve, DiagConic, ← pow_mul] at hp ⊢
      simpa only [show ∀ x : K, (-x)^4 = x^4 by intro x; ring] using And.intro hp (And.intro hp hp)
    · intro t ht
      have e : I - I * (t^2 - 1) / (t^2 + 1) = 2 * I / (t^2 + 1) := by
        field_simp
        ring
      have ne : 2 * I / (t^2 + 1) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hi) ht
      simp only [conicParam, DiagConic, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        linear_combination (t^2 + 1)^2 * hI
      · intro he
        apply ne
        rw [← e, show I * (t^2 - 1) / (t^2 + 1) = I from congrArg Prod.fst he, sub_self]
      · rw [e]
        field_simp
    · rintro ⟨x,y⟩ hp hne
      change x^2 + y^2 + 1 = 0 at hp
      have hx : I - x ≠ 0 := by
        intro he
        have hy : y^2 = 0 := by
          rw [← sub_eq_zero.mp he] at hp
          linear_combination hp - hI
        exact hne (Prod.ext (sub_eq_zero.mp he).symm (sq_eq_zero_iff.mp hy))
      have e : (y / (I-x))^2 + 1 = 2 * I / (I-x) := by
        field_simp
        linear_combination hp - hI
      simp only [conicParam, e]
      refine ⟨by exact div_ne_zero (mul_ne_zero two_ne_zero hi) hx, Prod.ext ?_ ?_⟩
      · dsimp
        field_simp
        linear_combination hp - hI
      · dsimp
        field_simp
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
    · intro K _ _ w hw a b p q act h1 h2
      have h (n : ℕ) : (w^n)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, cube w hw, one_pow]
      have h3 : act (act (act p)) = p := by
        dsimp [act]
        simp only [← mul_assoc, ← pow_two, ← pow_succ', h, one_mul]
      rwa [h1, h2, h1, eq_comm] at h3
    · intro K _ w hw i j hij
      rw [ZMod.natCast_eq_zero_iff] at hij
      refine ⟨by omega, by omega, ?_⟩
      intro x y
      calc
        _ = w^(i+j+2) * (x^i * y^j) := by simp only [mul_pow, pow_add]; ring
        _ = _ := by rw [power w hw _ hij, one_mul]
    · intro K _ w hw i j hij x y
      rw [ZMod.natCast_eq_zero_iff] at hij
      calc
        _ = w^(i+2*j) * w^3 * (x^i * y^j) := by rw [pow_add, pow_mul, mul_pow, mul_pow]; ring
        _ = _ := by rw [power w hw _ hij, hw, one_mul, one_mul]
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro K _ _ a b c h g k
      change (c-a)^2 + b^2 = 0 at h
      change (c+a)^2 - b^2 = 0 at g
      change c*a = 0 at k
      rcases mul_eq_zero.mp k with rfl | rfl
      · have ha : a^2 = 0 := by linear_combination (h + g) / 2
        have hb : b^2 = 0 := by linear_combination (h - g) / 2
        exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb, rfl⟩
      · have hc : c^2 = 0 := by linear_combination (h + g) / 2
        have hb : b^2 = 0 := by linear_combination (h - g) / 2
        exact ⟨rfl, sq_eq_zero_iff.mp hb, sq_eq_zero_iff.mp hc⟩
    · intro K _ _ I hI p q hp hq
      simp only [FermatCurve, Set.mem_ofPred_eq] at hp hq
      simp only [enriquesFactor, neg_sq]
      refine ⟨trivial, trivial, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination hp + hq
      all_goals try linear_combination hp
      intro t u ht hu e f
      simp only [conicParam, Prod.mk.injEq] at e f
      have B : quarticBranch 0 1 (t+u) (t*u) = (t^2+1)*(u^2+1) := by
        change (t*u-1)^2 + (t+u)^2 = _
        ring
      simp only [B, mul_pow, e.1, e.2, f.1, f.2]
      refine ⟨?_, ?_, ?_⟩
      · change _ = -((t*u+1)^2 - (t+u)^2)
        field_simp
        linear_combination (t^2-1)*(u^2-1)*hI
      · change _ = -4 * (t*u*1)
        field_simp
        linear_combination 4*t*u*hI
      · field_simp
        linear_combination ((t^2-1)*(u^2-1)+4*t*u)*hI
