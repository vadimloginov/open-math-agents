import OMAStatements.S_mo_376700
import Mathlib

-- Problem: mo-376700
-- Upstream: https://mathoverflow.net/questions/376700
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Hmo376700
open OMA.S_mo_376700

lemma ntF {α : Type} : Nontrivial (α → ℂ) ↔ Nonempty α := by
  constructor
  · intro h
    by_contra hn
    rw [not_nonempty_iff] at hn
    obtain ⟨f, g, hfg⟩ := h
    exact hfg (funext fun x => (IsEmpty.false x).elim)
  · intro h; infer_instance

lemma ntD {α : Type} : Nontrivial (Module.Dual ℂ (α → ℂ)) ↔ Nonempty α := by
  constructor
  · intro h
    by_contra hn
    rw [not_nonempty_iff] at hn
    obtain ⟨f, g, hfg⟩ := h
    apply hfg
    ext x
    exact (IsEmpty.false x).elim
  · rintro ⟨x⟩
    refine ⟨⟨LinearMap.proj x, 0, fun h => ?_⟩⟩
    have := LinearMap.congr_fun h (fun _ => (1:ℂ))
    simp at this

lemma st (r s : ℕ) (j : ℤ) : Nontrivial (stalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
  rw [ntF]
  constructor
  · rintro ⟨⟨i, hi⟩⟩
    exact ⟨i.val, by omega, by omega⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨⟨⟨i, by omega⟩, by simp; omega⟩⟩

lemma co (r s : ℕ) (j : ℤ) : Nontrivial (costalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
  unfold costalk
  rw [ntD, ← ntF]
  change Nontrivial (stalk r s (-j)) ↔ _
  rw [st]
  constructor
  · rintro ⟨i, hi, hj⟩; exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, hj⟩; exact ⟨i, hi, by omega⟩

end OMA.Hmo376700

theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hrs
  refine ⟨?_, ?_, by omega, OMA.Hmo376700.st r s, OMA.Hmo376700.co r s, ?_⟩
  · ext L
    simp [OMA.S_mo_376700.fibre]
  · intro A hA hne
    obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
      by_contra h
      exact hA (funext fun i => by_contra fun hh => h ⟨i, hh⟩)
    have key : ∀ L, L ∈ OMA.S_mo_376700.fibre A → L = Submodule.span ℂ {A i} := by
      rintro L ⟨⟨v, hv, rfl⟩, hall⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hall i)
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hi ha.symm
      rw [← ha, Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha0)]
    obtain ⟨L, hL⟩ := hne
    exact ⟨L, hL, fun L' hL' => (key L' hL').trans (key L hL).symm⟩
  · intro k
    have h0 := (OMA.Hmo376700.st r s (2*((0:ℕ):ℤ) - ((r:ℤ)+s+1))).mpr ⟨0, by omega, rfl⟩
    have h1 := (OMA.Hmo376700.st r s (2*(r:ℤ) - ((r:ℤ)+s+1))).mpr ⟨r, le_rfl, rfl⟩
    have c0 := (OMA.Hmo376700.co r s ((r:ℤ)+s+1 - 2*((0:ℕ):ℤ))).mpr ⟨0, by omega, rfl⟩
    have c1 := (OMA.Hmo376700.co r s ((r:ℤ)+s+1 - 2*(r:ℤ))).mpr ⟨r, le_rfl, rfl⟩
    constructor
    · by_cases hk : (2*((0:ℕ):ℤ) - ((r:ℤ)+s+1)) = k
      · exact ⟨_, by omega, h1⟩
      · exact ⟨_, hk, h0⟩
    · by_cases hk : ((r:ℤ)+s+1 - 2*((0:ℕ):ℤ)) = k
      · exact ⟨_, by omega, c1⟩
      · exact ⟨_, hk, c0⟩
