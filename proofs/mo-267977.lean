import OMAStatements.S_mo_267977
import Mathlib

-- Problem: mo-267977
-- Upstream: https://mathoverflow.net/questions/267977
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux267977
open OMA.S_mo_267977

theorem pow_not_mem {H : Type} [CommMonoid H] (P : Set H) (hP : IsPrimeIdeal H P) (x : H)
    (hx : x ∉ P) : ∀ n : ℕ, x ^ (n + 1) ∉ P := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ]
    exact hP.2.2 _ _ ih hx

end OMA.Aux267977

open OMA.S_mo_267977 in
theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H _ k hk P Q hP hQ hMP hPQ
  obtain ⟨x, hxQ, hxP⟩ := Set.exists_of_ssubset hPQ
  have hxM : x ∈ OMA.S_mo_267977.nonunits H := by
    intro hu
    apply hQ.2.1
    apply Set.eq_univ_of_forall
    intro h
    have := hQ.1 x hxQ (hu.unit⁻¹ * h)
    rwa [← mul_assoc, IsUnit.mul_val_inv, one_mul] at this
  have hxk : x ^ k ∈ powSet H (OMA.S_mo_267977.nonunits H) k :=
    ⟨fun _ => x, fun _ => hxM, by simp⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact OMA.Aux267977.pow_not_mem P hP x hxP n (hMP.1 hxk)
