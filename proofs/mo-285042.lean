import OMAStatements.S_mo_285042
import Mathlib

-- Problem: mo-285042
-- Upstream: https://mathoverflow.net/questions/285042
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _ j δ edge ev E W d q P Q hev hPQ hF hB hL hq hE0 hE hEi hδ
  obtain ⟨a, b, hab⟩ := hPQ
  have hV : ∀ v : V, P • v = 0 := by
    intro v; apply hev; rw [map_smul, hF, map_zero]
  have hd : ∀ n < i, d n = 0 := by
    intro n hn
    ext x
    have h1 : P • d n x = 0 := by
      rw [← map_smul]
      have : P • x = 0 := Subtype.ext (by simp [hV])
      rw [this, map_zero]
    have h2 : Q • d n x = 0 := by
      obtain ⟨w, hw⟩ := hq n hn (d n x)
      rw [← hw, ← map_smul]
      have : Q • w = 0 := Subtype.ext (by simp [hL n hn])
      rw [this, map_zero]
    have : d n x = (a * P + b * Q) • d n x := by rw [hab, one_smul]
    simp only [LinearMap.zero_apply]
    rw [this, add_smul, mul_smul, mul_smul, h1, h2, smul_zero, smul_zero, add_zero]
  have hall : ∀ n ≤ i, E n = ⊤ := by
    intro n
    induction n with
    | zero => intro _; exact hE0
    | succ n ih =>
      intro hn
      rw [eq_top_iff]
      intro v _
      have hEn := ih (by omega)
      rw [hE n (by omega)]
      refine ⟨by rw [hEn]; trivial, ?_⟩
      rw [hd n (by omega)]; rfl
  have hsurj : Function.Surjective edge := by
    intro v
    exact (hEi v).1 (by rw [hall i le_rfl]; trivial)
  refine ⟨hd, hsurj, ?_⟩
  intro v
  obtain ⟨y, rfl⟩ := hsurj v
  obtain ⟨x, hx⟩ := (hδ ((b * Q) • y)).1 (by rw [map_smul, mul_smul, hB, smul_zero])
  refine ⟨x, ?_⟩
  simp only [LinearMap.comp_apply, hx, map_smul]
  have : edge y = (a * P + b * Q) • edge y := by rw [hab, one_smul]
  conv_rhs => rw [this]
  rw [add_smul, mul_smul a, hV, smul_zero, zero_add]
