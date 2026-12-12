import OMAStatements.S_mo_221660
import Mathlib

-- Problem: mo-221660
-- Upstream: https://mathoverflow.net/questions/221660
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_221660
open OMA.S_mo_221660

lemma witness {A : Type*} [Ring A] {M N : ℕ → ℕ → A} {i j : ℕ}
    (h : coneMul M N i j ≠ 0) : ∃ k, M i k ≠ 0 ∧ N k j ≠ 0 := by
  by_contra! hn
  apply h
  have hz : (fun k => M i k * N k j) = fun _ => 0 := by
    funext k
    by_cases e : M i k = 0
    · simp [e]
    · simp [hn k e]
  unfold coneMul
  rw [hz]
  simp

end OMA.Aux_mo_221660

open OMA.S_mo_221660 OMA.Aux_mo_221660 in
theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A inst
  refine ⟨?_, ?_, ?_⟩
  · intro M N hm hn
    constructor
    · intro i
      apply ((hm.1 i).biUnion fun k _ => hn.1 k).subset
      intro j hj
      obtain ⟨k, hk, hl⟩ := witness hj
      exact Set.mem_iUnion₂.mpr ⟨k, hk, hl⟩
    · intro j
      apply ((hn.2 j).biUnion fun k _ => hm.2 k).subset
      intro i hi
      obtain ⟨k, hk, hl⟩ := witness hi
      exact Set.mem_iUnion₂.mpr ⟨k, hl, hk⟩
  · intro M N hm hn
    unfold IsFinSupp at *
    constructor
    · apply (hn.biUnion fun p _ => (hm.2 p.1).image fun i => (i, p.2)).subset
      rintro ⟨i, j⟩ h
      obtain ⟨k, hk, hl⟩ := witness h
      exact Set.mem_iUnion₂.mpr ⟨(k, j), hl, i, hk, rfl⟩
    · apply (hn.biUnion fun p _ => (hm.1 p.2).image fun j => (p.1, j)).subset
      rintro ⟨i, j⟩ h
      obtain ⟨k, hk, hl⟩ := witness h
      exact Set.mem_iUnion₂.mpr ⟨(i, k), hk, j, hl, rfl⟩
  have hs : IsConeMatrix (shift A) := by
    constructor
    · intro i
      apply (Set.finite_singleton (i + 1)).subset
      intro j h
      exact of_not_not fun e : j ≠ i + 1 => h (if_neg e)
    · intro j
      apply (Set.finite_singleton (j - 1)).subset
      intro i h
      have e : j = i + 1 := of_not_not fun e => h (if_neg e)
      exact Set.mem_singleton_iff.mpr (by omega)
  have f : coneMul (shift A) (shiftT A) = coneOne A := by
    funext i j
    unfold coneMul
    rw [finsum_eq_single _ (i + 1)]
    · simp [shift, shiftT, coneOne]
    · intro k hk
      simp [shift, hk]
  have z : ∀ j, coneMul (shiftT A) (shift A) 0 j = 0 := by
    intro j
    simp [coneMul, shiftT]
  refine ⟨hs, ⟨hs.2, hs.1⟩, f, ?_, ?_⟩
  · apply (Set.finite_singleton (0, 0)).subset
    rintro ⟨i, j⟩ h
    change coneOne A i j - coneMul (shiftT A) (shift A) i j ≠ 0 at h
    cases i with
    | zero =>
      cases j with
      | zero => exact rfl
      | succ j => simp [z, coneOne] at h
    | succ i =>
      exfalso
      apply h
      unfold coneMul
      rw [finsum_eq_single _ i]
      · simp [coneOne, shiftT, shift, eq_comm]
      · intro k hk
        simp [shiftT, Ne.symm hk]
  · intro nt e
    rw [f] at e
    have h := congrFun (congrFun e 0) 0
    simp [coneOne, z] at h
