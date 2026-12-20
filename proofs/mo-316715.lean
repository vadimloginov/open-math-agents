import OMAStatements.S_mo_316715
import Mathlib

-- Problem: mo-316715
-- Upstream: https://mathoverflow.net/questions/316715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_316715 in
theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  classical
  have hmemL : ∀ (i : ℕ) (x y : ℂ), (Sum.inl (x, y) : Plane) ∈ fixedLine i ↔ y = i * x + (i : ℂ)^2 :=
    fun _ _ _ => Iff.rfl
  have hmemR : ∀ (i : ℕ) (d : Option ℂ), (Sum.inr d : Plane) ∈ fixedLine i ↔ d = some (i : ℂ) :=
    fun _ _ => Iff.rfl
  have hmvL : ∀ (t x y : ℂ), (Sum.inl (x, y) : Plane) ∈ moving t ↔ x = 2*t-1 := fun _ _ _ => Iff.rfl
  have hmvR : ∀ (t : ℂ) (d : Option ℂ), (Sum.inr d : Plane) ∈ moving t ↔ d = none := fun _ _ => Iff.rfl
  have S0 : fixed ∩ moving 0 = ((({Sum.inl (-1, 0), Sum.inl (-1, 2), Sum.inl (-1, 6), Sum.inl (-1, 12),
      Sum.inl (-1, 20), Sum.inl (-1, 30)} : Finset Plane)) : Set Plane) := by
    ext p
    rcases p with ⟨x, y⟩ | d
    · simp only [Set.mem_inter_iff, fixed, Set.mem_setOf_eq, hmemL, hmvL, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, hi, hy⟩, hx⟩
        have hx' : x = -1 := by rw [hx]; norm_num
        subst hx'
        subst hy
        rcases i with _ | _ | _ | _ | _ | _ | _ | i
        all_goals first | omega | norm_num
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨2, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨3, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨4, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨5, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨6, by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [Set.mem_inter_iff, fixed, Set.mem_setOf_eq, hmemR, hmvR, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self,
        iff_false, not_and]
      rintro ⟨i, _, h⟩ h2
      rw [h2] at h
      exact absurd h (by simp)
  have S1 : fixed ∩ moving (1/2) = ((({Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 4), Sum.inl (0, 9),
      Sum.inl (0, 16), Sum.inl (0, 25), Sum.inl (0, 36)} : Finset Plane)) : Set Plane) := by
    ext p
    rcases p with ⟨x, y⟩ | d
    · simp only [Set.mem_inter_iff, fixed, Set.mem_setOf_eq, hmemL, hmvL, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, hi, hy⟩, hx⟩
        have hx' : x = 0 := by rw [hx]; norm_num
        subst hx'
        subst hy
        rcases i with _ | _ | _ | _ | _ | _ | _ | i
        all_goals first | omega | norm_num
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨1, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨2, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨3, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨4, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨5, by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨6, by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [Set.mem_inter_iff, fixed, Set.mem_setOf_eq, hmemR, hmvR, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self,
        iff_false, not_and]
      rintro ⟨i, _, h⟩ h2
      rw [h2] at h
      exact absurd h (by simp)
  refine ⟨?_, by simp, by norm_num, ?_⟩
  · intro p i j k hi hj hk
    rcases p with ⟨x, y⟩ | d
    · rw [hmemL] at hi hj hk
      by_cases hij : i = j
      · exact Or.inl hij
      by_cases hik : i = k
      · exact Or.inr (Or.inl hik)
      right; right
      have hij' : (i : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
      have hik' : (i : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
      have e1 : ((i : ℂ) - j) * (x + i + j) = 0 := by linear_combination hj - hi
      have e2 : ((i : ℂ) - k) * (x + i + k) = 0 := by linear_combination hk - hi
      have f1 := (mul_eq_zero.mp e1).resolve_left hij'
      have f2 := (mul_eq_zero.mp e2).resolve_left hik'
      have : (j : ℂ) = k := by linear_combination f1 - f2
      exact_mod_cast this
    · rw [hmemR] at hi hj hk
      left
      rw [hi] at hj
      exact_mod_cast (Option.some_inj.mp hj)
  · intro χ b hfin hmv hadd hcomp heu
    have e : ∀ t, euler b t = 6 - χ (branch t) := by
      intro t; rw [heu t]; have := hcomp t; linarith
    have c0 : χ (fixed ∩ moving 0) = 6 := by
      rw [S0, hfin]; simp [Finset.card_insert_of_notMem]
    have c1 : χ (fixed ∩ moving (1/2)) = 7 := by
      rw [S1, hfin]; simp [Finset.card_insert_of_notMem]
    have a0 := hadd 0
    have a1 := hadd (1/2)
    have m0 := hmv 0
    have m1 := hmv (1/2)
    have key : euler b (1/2) = euler b 0 + 1 := by rw [e, e]; linarith
    refine ⟨key, fun h => ?_⟩
    have : euler b (1/2) = euler b 0 := by simp only [euler, h]
    omega
