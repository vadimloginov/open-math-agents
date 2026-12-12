import OMAStatements.S_mo_89001
import Mathlib

-- Problem: mo-89001
-- Upstream: https://mathoverflow.net/questions/89001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_89001

theorem OMA.solution : type_of% @OMA.S_mo_89001.main := by
  intro k W _ _ _ _ _ h
  let G := Equiv.Perm (Fin 3)
  let c : G → k := fun s => ((Equiv.Perm.sign s : ℤ) : k)
  have cm (s t : G) : c (s * t) = c s * c t := by
    simp [c, map_mul]
  have cs (s : G) : c s * c s = 1 := by
    rw [← cm]
    simp [c, map_mul, Int.units_mul_self]
  have cz : ∑ s : G, c s = 0 := by
    let t : G := Equiv.swap 0 1
    have ct : c t = -1 := by
      simp [c, t, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]
    have e := Equiv.sum_comp (Equiv.mulLeft t) c
    change ∑ s : G, c (t * s) = ∑ s : G, c s at e
    simp only [cm, ct, neg_one_mul, Finset.sum_neg_distrib] at e
    have ht : (2 : k) ≠ 0 := by
      intro hz
      apply h
      calc
        (6 : k) = 2 * 3 := by ring
        _ = 0 := by rw [hz, zero_mul]
    apply (mul_eq_zero.mp (show (2 : k) * (∑ s : G, c s) = 0 by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact e)).resolve_left ht
  have sl (s : G) (w : W) : s • symProj k W w = symProj k W w := by
    unfold symProj
    rw [← smul_comm (6 : k)⁻¹ s, Finset.smul_sum]
    simp_rw [← mul_smul]
    exact congrArg ((6 : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft s) (fun t => t • w))
  have sr (s : G) (w : W) : symProj k W (s • w) = symProj k W w := by
    unfold symProj
    simp_rw [← mul_smul]
    exact congrArg ((6 : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight s) (fun t => t • w))
  have al (s : G) (w : W) : s • altProj k W w = c s • altProj k W w := by
    change s • ((6 : k)⁻¹ • ∑ t : G, c t • (t • w)) =
      c s • ((6 : k)⁻¹ • ∑ t : G, c t • (t • w))
    rw [← smul_comm (6 : k)⁻¹ s, smul_comm (c s) (6 : k)⁻¹, Finset.smul_sum]
    congr 1
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft s) (fun t => c t • (t • w)), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change s • (c t • (t • w)) = c s • (c (s * t) • ((s * t) • w))
    rw [← smul_comm (c t) s, ← mul_smul, smul_smul, cm, ← mul_assoc, cs, one_mul]
  have ar (s : G) (w : W) : altProj k W (s • w) = c s • altProj k W w := by
    change (6 : k)⁻¹ • (∑ t : G, c t • (t • s • w)) =
      c s • ((6 : k)⁻¹ • ∑ t : G, c t • (t • w))
    rw [smul_comm (c s) (6 : k)⁻¹]
    congr 1
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight s) (fun t => c t • (t • w)), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change c t • (t • s • w) = c s • (c (t * s) • ((t * s) • w))
    rw [← mul_smul, smul_smul, cm, mul_comm (c t), ← mul_assoc, cs, one_mul]
  have avg (w : W) : (6 : k)⁻¹ • (∑ _ : G, w) = w := by
    have card : Fintype.card G = 6 := by
      simp [G, Fintype.card_perm, Nat.factorial]
    rw [Finset.sum_const, Finset.card_univ, card, ← Nat.cast_smul_eq_nsmul k,
      smul_smul]
    norm_num [h]
  have ss (w : W) : symProj k W (symProj k W w) = symProj k W w := by
    change (6 : k)⁻¹ • (∑ t : G, t • symProj k W w) = _
    simp only [sl, avg]
  have aa (w : W) : altProj k W (altProj k W w) = altProj k W w := by
    change (6 : k)⁻¹ • (∑ t : G, c t • (t • altProj k W w)) = _
    simp only [al, smul_smul, cs, one_smul, avg]
  have sa (w : W) : symProj k W (altProj k W w) = 0 := by
    change (6 : k)⁻¹ • (∑ t : G, t • altProj k W w) = 0
    simp only [al, ← Finset.sum_smul, cz, zero_smul, smul_zero]
  have asym (w : W) : altProj k W (symProj k W w) = 0 := by
    change (6 : k)⁻¹ • (∑ t : G, c t • (t • symProj k W w)) = 0
    simp only [sl, ← Finset.sum_smul, cz, zero_smul, smul_zero]
  have sd (x y : W) : symProj k W (x - y) = symProj k W x - symProj k W y := by
    simp only [symProj, smul_sub, Finset.sum_sub_distrib]
  have ad (x y : W) : altProj k W (x - y) = altProj k W x - altProj k W y := by
    simp only [altProj, smul_sub, Finset.sum_sub_distrib]
  refine ⟨?_, ss, aa, ?_, fun w => ⟨sa w, asym w⟩, ?_, ?_, ?_⟩
  · intro w
    unfold compProj
    abel
  · intro w
    simp only [compProj, sd, ad, ss, aa, sa, asym, sub_self, sub_zero]
  · intro w
    simp [compProj, sd, ss, sa, asym]
  · intro w
    simp [compProj, ad, aa, sa, asym]
  · intro s w
    refine ⟨sl s w, al s w, ?_⟩
    simp only [compProj, smul_sub, sl, al, sr, ar]
