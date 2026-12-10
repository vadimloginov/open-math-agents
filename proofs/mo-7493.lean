import OMAStatements.S_mo_7493
import Mathlib

-- Problem: mo-7493
-- Upstream: https://mathoverflow.net/questions/7493
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_7493.main := by
  intro n A hA
  classical
  let toInt : (Fin n → Bool) → (Fin n → ℤ) := fun u i => if u i then 1 else 0
  let r : (Fin n → Bool) → (Fin n → Bool) := fun u i => !u i
  let next : (Fin n → Bool) → (Fin n → Bool) := fun u i => decide (toInt u i + A (r u) i = 1)
  have hnext : ∀ u, toInt (next u) = toInt u + A (r u) := by
    intro u; funext i
    show (if decide ((if u i then (1:ℤ) else 0) + A (r u) i = 1) = true then (1:ℤ) else 0)
      = (if u i then 1 else 0) + A (r u) i
    have h : A (r u) i = 0 ∨ A (r u) i = if (!u i) = true then 1 else -1 := hA (r u) i
    generalize A (r u) i = z at h ⊢
    cases hu : u i <;> rw [hu] at h <;> rcases h with rfl | rfl <;> simp
  have hper : ∃ w p, 0 < p ∧ next^[p] w = w := by
    obtain ⟨a, b, hab, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => next^[j] (fun _ => false))
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨next^[a] (fun _ => false), b - a, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact heq.symm
    · refine ⟨next^[b] (fun _ => false), a - b, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact heq
  obtain ⟨w, p0, hp0, hw⟩ := hper
  set p := Function.minimalPeriod next w with hpdef
  have hp : 0 < p := Function.IsPeriodicPt.minimalPeriod_pos hp0 hw
  have hpw : next^[p] w = w := Function.isPeriodicPt_minimalPeriod next w
  have hinj : Set.InjOn (fun j => r (next^[j] w)) (Finset.range p) := by
    intro i hi j hj hij
    have hr : next^[i] w = next^[j] w := by
      funext t
      have := congrFun hij t
      simpa [r] using this
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hr
  refine ⟨(Finset.range p).image (fun j => r (next^[j] w)),
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hp)⟩, ?_⟩
  rw [Finset.sum_image hinj]
  have key : ∀ j, A (r (next^[j] w)) = toInt (next^[j+1] w) - toInt (next^[j] w) := by
    intro j; rw [Function.iterate_succ_apply', hnext]; abel
  rw [Finset.sum_congr rfl (fun j _ => key j),
    Finset.sum_range_sub (fun j => toInt (next^[j] w)), hpw]
  simp
