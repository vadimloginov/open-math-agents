import OMAStatements.S_mo_282761
import Mathlib

-- Problem: mo-282761
-- Upstream: https://mathoverflow.net/questions/282761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_282761
open PowerSeries OMA.S_mo_282761
variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]

lemma uv (f : PowerSeries R) : UpOp p (VpOp p f) = f := by
  ext n
  simp [UpOp, VpOp, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

lemma proj (f g : PowerSeries R) : UpOp p (VpOp p g * f) = g * UpOp p f := by
  have hp := (Fact.out : p.Prime).pos
  ext n
  rw [UpOp, coeff_mk, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (VpOp p g) * coeff j f),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g * coeff j (UpOp p f))]
  let s := (Finset.range n.succ).image (p * ·)
  have hs : s ⊆ Finset.range (p * n).succ := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  rw [← Finset.sum_subset hs]
  · unfold s
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
    simp [UpOp, VpOp, Nat.mul_div_cancel_left _ hp, Nat.mul_sub]
  · intro i hi hn
    have nd : ¬p ∣ i := by
      rintro ⟨j,rfl⟩
      exact hn (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp)), rfl⟩)
    simp [VpOp, nd]

lemma vp (g : PowerSeries (ZMod p)) : VpOp p g = g ^ p := by
  have hp := (Fact.out : p.Prime).ne_zero
  have h : PowerSeries.map (frobenius (ZMod p) p) (expand p hp g) = g ^ p :=
    MvPowerSeries.map_frobenius_expand p hp (f := g)
  rw [← h]
  ext n
  rw [coeff_map, frobenius_def, ZMod.pow_card, coeff_expand, VpOp, coeff_mk]

lemma theta (h : PowerSeries R) (n : ℕ) :
    coeff n (X * PowerSeries.derivative R h) = coeff n h * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ]

lemma decomp (f : PowerSeries (ZMod p)) :
    ∃ h, f = UpOp p f ^ p + X * PowerSeries.derivative (ZMod p) h := by
  refine ⟨PowerSeries.mk fun i => coeff i f / (i : ZMod p), ?_⟩
  rw [← vp]
  ext n
  rw [map_add, theta, coeff_mk, VpOp, coeff_mk]
  by_cases hn : p ∣ n
  · rw [if_pos hn, UpOp, coeff_mk, Nat.mul_div_cancel' hn,
      (ZMod.natCast_eq_zero_iff n p).mpr hn, mul_zero, add_zero]
  · rw [if_neg hn, zero_add, div_mul_cancel₀ _ (mt (ZMod.natCast_eq_zero_iff n p).mp hn)]

lemma red (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (UpOp p f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  ext n
  simp only [UpOp, coeff_mk, coeff_map]

lemma reduceT (k : ℕ) (hk : 2 ≤ k) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  rw [HeckeTp, map_add, red, map_mul, map_C, map_pow, map_natCast,
    ZMod.natCast_self, zero_pow (by omega : k - 1 ≠ 0), map_zero, zero_mul, add_zero]

omit [Fact p.Prime]
lemma usub (f g : PowerSeries R) : UpOp p (f - g) = UpOp p f - UpOp p g := by
  ext n
  simp [UpOp]

lemma uc (a : R) (f : PowerSeries R) : UpOp p (C a * f) = C a * UpOp p f := by
  ext n
  simp only [UpOp, coeff_mk, coeff_C_mul]

end OMA.Aux_mo_282761

open PowerSeries OMA.S_mo_282761 OMA.Aux_mo_282761 in
theorem OMA.solution : type_of% @OMA.S_mo_282761.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p inst
    refine ⟨vp p, ?_, ?_, decomp p, ?_⟩
    · intro f g
      rw [← vp, proj]
    · intro h
      ext n
      simp only [UpOp, coeff_mk, theta, Nat.cast_mul, ZMod.natCast_self, zero_mul,
        mul_zero, map_zero]
    · intro ψ ha hf hz f
      obtain ⟨h,hh⟩ := decomp p f
      conv_lhs => rw [hh, ha, hf, hz, add_zero]
  · intro p inst
    refine ⟨red p, fun R _ f g => ⟨proj p f g, uv p g⟩, ?_, reduceT p 2 le_rfl, ?_⟩
    · intro R _ h
      ext n
      rw [UpOp, coeff_mk, theta, coeff_C_mul, theta, UpOp, coeff_mk, Nat.cast_mul]
      ring
    · intro he
      have h := add_left_cancel (show UpOp p (X : PowerSeries ℤ) +
          C ((p : ℤ) ^ (2 - 1)) * VpOp p X = UpOp p X + 0 by rw [add_zero]; exact he)
      have e := congrArg (coeff p) h
      have hp := (Fact.out : p.Prime).pos
      rw [coeff_C_mul, VpOp, coeff_mk, if_pos (dvd_refl p), Nat.div_self hp] at e
      simp [hp.ne'] at e
  · intro p inst k hk
    refine ⟨reduceT p k hk, ?_, ?_⟩
    · intro R _ a f he
      unfold HeckeTp at he
      have eq := eq_sub_of_add_eq he
      refine ⟨?_, ?_, ?_⟩
      · have h := congrArg (UpOp p) eq
        rw [usub, uc, uc, uv] at h
        rw [h]
        ring
      · rw [uv, eq]
        ring
      · intro α β ha hb
        rw [usub, uc, uv, eq, ← ha, ← hb, map_add, map_mul]
        ring
    · intro a f he
      rw [← reduceT p k hk, he, map_mul, map_C, Int.coe_castRingHom]
