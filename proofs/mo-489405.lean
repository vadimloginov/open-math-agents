import OMAStatements.S_mo_489405
import Mathlib

-- Problem: mo-489405
-- Upstream: https://mathoverflow.net/questions/489405
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  intro P inst
  constructor
  · intro closed D hn hc hd
    obtain ⟨f, hf⟩ := hc.exists_eq_range hn
    have mem (n : ℕ) : f n ∈ D := hf.symm ▸ Set.mem_range_self n
    have step (n : ℕ) (x : D) : ∃ y : D, y.val ≤ x.val ∧ y.val ≤ f n := by
      obtain ⟨y, hy, hx, hfn⟩ := hd x.val x.property (f n) (mem n)
      exact ⟨⟨y, hy⟩, hx, hfn⟩
    choose nextD hnext using step
    let g : ℕ → D := Nat.rec ⟨f 0, mem 0⟩ nextD
    have anti : Antitone (fun n => (g n).val) :=
      antitone_nat_of_succ_le fun n => (hnext n (g n)).1
    obtain ⟨q, hq⟩ := closed _ anti
    refine ⟨q, ?_⟩
    intro d hd'
    rw [hf] at hd'
    obtain ⟨n, rfl⟩ := hd'
    exact le_trans (hq (n + 1)) (hnext n (g n)).2
  · intro closed f hf
    have hd : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨f (max i j), Set.mem_range_self _, hf (le_max_left _ _), hf (le_max_right _ _)⟩
    obtain ⟨q, hq⟩ := closed _ (Set.range_nonempty f) (Set.countable_range f) hd
    exact ⟨q, fun n => hq _ (Set.mem_range_self n)⟩
