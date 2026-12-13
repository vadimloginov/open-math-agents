import OMAStatements.S_mo_509933
import Mathlib

-- Problem: mo-509933
-- Upstream: https://mathoverflow.net/questions/509933
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_509933

theorem OMA.solution : type_of% @OMA.S_mo_509933.main := by
  intro k G A _ _ _ _ _ _ _ _ c hc e Corner Inv Φ Ψ
  have total (a : A) : Ψ (Φ a) = a := by
    change (∑ _ : G, c • a) = a
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, mul_comm, hc, one_smul]
  have right (x : G → A) : skewMul x e = Φ (Ψ x) := by
    funext t
    change (∑ g : G, x g * (g • (c • (1 : A)))) = c • ∑ g : G, x g
    simp only [smul_comm _ c, smul_one, mul_smul_comm, mul_one, Finset.smul_sum]
  have prod (a b : A) (hb : b ∈ Inv) : skewMul (Φ a) (Φ b) = Φ (a * b) := by
    funext t
    change (∑ g : G, (c • a) * (g • (c • b))) = c • (a * b)
    change ∀ g : G, g • b = b at hb
    simp only [smul_comm _ c, hb, mul_smul_comm, smul_mul_assoc]
    exact total (c • (a * b))
  have fixed (x : G → A) (hx : x ∈ Corner) : Φ (Ψ x) = x :=
    (right x).symm.trans hx.2
  refine ⟨(right e).trans (congrArg Φ (total 1)), ?_, ?_, ?_, fun a _ => total a,
    fixed, ?_, rfl, ?_, ?_, fun a _ b hb => prod a b hb⟩
  · intro a ha
    constructor
    · rw [right]
      suffices Ψ (skewEmbed a : G → A) = a by rw [this]
      simp [Ψ, skewEmbed]
    · funext t
      change ∀ g : G, g • a = a at ha
      simp [skewMul, e, reynoldsElem, skewEmbed, inv_mul_eq_one, ha, Φ,
        apply_ite]
  · intro a ha
    exact ⟨(prod 1 a ha).trans (congrArg Φ (one_mul a)),
      (right (Φ a)).trans (congrArg Φ (total a))⟩
  · intro x hx h
    have equiv (t : G) : h • x t = x (h * t) := by
      have left : skewMul e x = x := hx.1
      conv_lhs => arg 2; rw [← left]
      conv_rhs => rw [← left]
      unfold skewMul
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)
        (fun g : G => e g * (g • x (g⁻¹ * (h * t))))]
      apply Finset.sum_congr rfl
      intro g _
      simp [e, reynoldsElem, smul_comm h c, mul_smul, mul_assoc]
    unfold Ψ
    rw [Finset.smul_sum]
    simp_rw [equiv]
    exact Equiv.sum_comp (Equiv.mulLeft h) x
  · funext t
    exact smul_zero c
  · intro a b
    funext t
    exact smul_add c a b
  · intro r a
    funext t
    exact smul_comm c r a
