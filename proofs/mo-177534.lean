import OMAStatements.S_mo_177534
import Mathlib

-- Problem: mo-177534
-- Upstream: https://mathoverflow.net/questions/177534
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N hN _ _ _ ρ irreducible fixed
  obtain ⟨v, hv, hf⟩ := fixed
  let W : Submodule k V :=
    { carrier := {w | ∀ n ∈ N, ρ n w = w}
      zero_mem' := fun n _ => map_zero (ρ n)
      add_mem' := by
        intro x y hx hy n hn
        rw [map_add, hx n hn, hy n hn]
      smul_mem' := by
        intro a x hx n hn
        rw [map_smul, hx n hn] }
  have stable : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw n hn
    have hc : g⁻¹ * n * g ∈ N := by
      simpa using hN.conj_mem n hn g⁻¹
    calc
      ρ n (ρ g w) = ρ (n * g) w := by rw [map_mul]; rfl
      _ = ρ (g * (g⁻¹ * n * g)) w := by simp [mul_assoc]
      _ = ρ g (ρ (g⁻¹ * n * g) w) := by rw [map_mul]; rfl
      _ = ρ g w := congrArg (ρ g) (hw _ hc)
  have full : W = ⊤ := by
    rcases irreducible W stable with h | h
    · have hm : v ∈ W := hf
      rw [h] at hm
      exact (hv hm).elim
    · exact h
  have trivialAction : ∀ n ∈ N, ∀ x : V, ρ n x = x := by
    intro n hn x
    have hx : x ∈ W := by rw [full]; exact Submodule.mem_top
    exact hx n hn
  have kernel : N ≤ ρ.ker := by
    intro n hn
    change ρ n = 1
    exact LinearMap.ext (trivialAction n hn)
  exact ⟨trivialAction, QuotientGroup.lift N ρ kernel, fun _ => rfl⟩
