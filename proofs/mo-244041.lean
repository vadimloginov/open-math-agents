import OMAStatements.S_mo_244041
import Mathlib

-- Problem: mo-244041
-- Upstream: https://mathoverflow.net/questions/244041
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  open OMA.S_mo_244041 in
  have inter_iff : ∀ (k : ℤ) (J : Fin 4 → ℤ), intersects k J ↔ J = ![1,-k,1,0] := by
    intro k J
    constructor
    · rintro ⟨h0, h2, h3, hm⟩
      have a := hm (1,0)
      have b := hm (0,1)
      simp [Fin.sum_univ_four, pair, ray] at a b
      rw [h2, h3] at b
      funext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro m
      simp [Fin.sum_univ_four, pair, ray]
      ring
  open OMA.S_mo_244041 in
  have wd : ∀ k : ℤ, weakData k = ({(0,0)},1) := by
    intro k
    unfold weakData
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have h0 := h 0 (by decide)
      have h3 := h 3 (by decide)
      simp [pair, ray] at h0 h3
      exact ⟨h0, h3⟩
    · rintro ⟨rfl, rfl⟩ i _
      simp [pair]
  open OMA.S_mo_244041 in
  refine ⟨fun k => ⟨?_, ?_, wd k, inter_iff k, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [OMA.S_mo_244041.det2, OMA.S_mo_244041.ray]
  · intro x y
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · exact ⟨0, x, y, hx, hy, by simp [OMA.S_mo_244041.ray], by simp [OMA.S_mo_244041.ray]⟩
      · exact ⟨3, -y, x, by linarith, hx, by simp [OMA.S_mo_244041.ray], by simp [OMA.S_mo_244041.ray]⟩
    · by_cases h : 0 ≤ y + x * k
      · exact ⟨1, y + x * k, -x, h, by linarith, by simp [OMA.S_mo_244041.ray], by simp [OMA.S_mo_244041.ray]⟩
      · exact ⟨2, -x, -x * k - y, by linarith, by linarith, by simp [OMA.S_mo_244041.ray], by simp [OMA.S_mo_244041.ray]⟩
  · intro J hJ hk n m h
    rw [(inter_iff k J).1 hJ] at h
    simp at h
    have : (0:ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  · rintro ⟨rule, h⟩
    have h1 := h 1 one_pos _ ((inter_iff 1 _).2 rfl)
    have h2 := h 2 two_pos _ ((inter_iff 2 _).2 rfl)
    rw [wd] at h1 h2
    simp at h1 h2
    linarith
