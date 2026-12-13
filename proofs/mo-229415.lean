import OMAStatements.S_mo_229415
import Mathlib

-- Problem: mo-229415
-- Upstream: https://mathoverflow.net/questions/229415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  intro c M hM
  let f := fun (i : ℕ) (x : ℝ) => ‖OMA.S_mo_229415.fourierPartialSum c i x‖
  have hf (i : ℕ) : Measurable (f i) := by
    apply Continuous.measurable
    unfold f OMA.S_mo_229415.fourierPartialSum
    fun_prop
  suffices ∃ n : ℝ → ℕ, Measurable n ∧ Measurable (fun x => f (n x) x) ∧
      ∀ x, 1 ≤ n x ∧ n x ≤ M ∧ ∀ i, 1 ≤ i → i ≤ M → f i x ≤ f (n x) x by
    obtain ⟨n, hn, _, h⟩ := this
    exact ⟨n, hn, h⟩
  induction M, hM using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 1, measurable_const, hf 1, fun x => ⟨le_rfl, le_rfl, ?_⟩⟩
    intro i hi hi'
    rw [le_antisymm hi' hi]
  | succ m hm ih =>
    obtain ⟨n, hn, hv, h⟩ := ih
    let p := fun x => f (m + 1) x ≤ f (n x) x
    have hp : MeasurableSet {x | p x} := measurableSet_le (hf (m + 1)) hv
    refine ⟨fun x => if p x then n x else m + 1, Measurable.ite hp hn measurable_const, ?_, ?_⟩
    · have hmeas : Measurable (fun x => if p x then f (n x) x else f (m + 1) x) :=
        Measurable.ite hp hv (hf (m + 1))
      convert hmeas using 1
      funext x
      by_cases hx : p x <;> simp only [hx, if_true, if_false]
    · intro x
      obtain ⟨hl, hu, hb⟩ := h x
      dsimp only
      split
      · next hx =>
          refine ⟨hl, by omega, fun i hi hi' => ?_⟩
          by_cases he : i = m + 1
          · subst i
            exact hx
          exact hb i hi (by omega)
      · next hx =>
          refine ⟨by omega, le_rfl, fun i hi hi' => ?_⟩
          by_cases he : i = m + 1
          · subst i
            exact le_rfl
          exact (hb i hi (by omega)).trans (le_of_not_ge hx)
