import OMAStatements.S_mo_386754
import Mathlib

-- Problem: mo-386754
-- Upstream: https://mathoverflow.net/questions/386754
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_386754
open OMA.S_mo_386754 Matrix Finset
variable {p n : ℕ} [Fact p.Prime]

lemma count (S : Finset (Fin n → ℤ)) (h : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0) :
    ∑ a ∈ (univ : Finset (Fin n → ZMod p)).erase 0,
      (S.filter (modLattice a)).card = S.card * (p ^ (n - 1) - 1) := by
  simp only [card_filter]
  rw [sum_comm]
  suffices ∀ x ∈ S, (((univ : Finset (Fin n → ZMod p)).erase 0).filter
      (fun a => modLattice a x)).card = p ^ (n - 1) - 1 by
    simp only [sum_boole, Nat.cast_id]
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  let f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun a => ∑ j, a j * (x j : ZMod p)
      map_add' := by intros; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum, mul_assoc] }
  have hs : Function.Surjective f := by
    intro b
    refine ⟨fun j => if i = j then b / (x i : ZMod p) else 0, ?_⟩
    simp [f, ite_mul, div_mul_cancel₀ _ hi]
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  simp at hr
  have hd : Module.finrank (ZMod p) f.ker = n - 1 := by omega
  rw [filter_erase, card_erase_of_mem (by simp [modLattice])]
  classical
  have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := f.ker)
  rw [hd, ZMod.card] at hc
  rw [← Fintype.card_subtype]
  exact congrArg (fun m : ℕ => m - 1) (by
    rw [← hc]
    exact Fintype.card_congr (Equiv.refl _))

lemma avoid (S : Finset (Fin n → ℤ)) (h : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0)
    (d : ℕ) (bound : S.card * (p ^ (n - 1) - 1) < (p ^ n - 1) * d)
    (low : ∀ a : Fin n → ZMod p, ∀ x ∈ S, modLattice a x →
      d ≤ (S.filter (modLattice a)).card) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  by_contra! bad
  apply bound.not_ge
  rw [← count S h]
  let T := (univ : Finset (Fin n → ZMod p)).erase 0
  have ht : T.card = p ^ n - 1 := by
    simp [T, card_erase_of_mem, ZMod.card]
  rw [← ht, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  obtain ⟨x,hx,hax⟩ := bad a (mem_erase.mp ha).1
  exact low a x hx hax

lemma determinant (a : Fin n → ZMod p) (k : Fin n) :
    (genMatrix a k).det = p := by
  rw [det_apply, sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, one_smul, Equiv.Perm.one_apply]
    rw [prod_eq_single k]
    · simp [genMatrix]
    · intro i _ hi
      simp [genMatrix, hi]
    · simp
  · intro σ _ hn
    suffices ∃ i, genMatrix a k (σ i) i = 0 by
      obtain ⟨i,hi⟩ := this
      rw [prod_eq_zero (f := fun j => genMatrix a k (σ j) j) (mem_univ i) hi, smul_zero]
    by_cases hk : σ k = k
    · have : ∃ i, σ i ≠ i := by
        by_contra! he
        exact hn (Equiv.ext he)
      obtain ⟨i,hi⟩ := this
      have hik : i ≠ k := by rintro rfl; contradiction
      have hsk : σ i ≠ k := hk ▸ σ.injective.ne hik
      exact ⟨i, by simp [genMatrix, hik, hi, hsk]⟩
    · exact ⟨k, by simp [genMatrix, hk]⟩
  · simp


lemma spanGen (a : Fin n → ZMod p) (k : Fin n) (hk : a k ≠ 0) (x : Fin n → ℤ) :
    modLattice a x ↔ ∃ z, genMatrix a k *ᵥ z = x := by
  let T := univ.erase k
  let c := fun z : Fin n → ℤ => ∑ i ∈ T, genMatrix a k k i * z i
  have row (z : Fin n → ℤ) : (genMatrix a k *ᵥ z) k = c z + p * z k := by
    change ∑ i, genMatrix a k k i * z i = _
    rw [← sum_erase_add _ _ (mem_univ k)]
    simp [c, T, genMatrix]
  have rest (z : Fin n → ℤ) (i : Fin n) (hi : i ≠ k) :
      (genMatrix a k *ᵥ z) i = z i := by
    change ∑ j, genMatrix a k i j * z j = _
    rw [sum_eq_single i]
    · simp [genMatrix, hi]
    · intro j _ hj
      simp [genMatrix, hi, Ne.symm hj]
    · simp
  have hc : a k * (c x : ZMod p) = -∑ i ∈ T, a i * (x i : ZMod p) := by
    unfold c
    rw [Int.cast_sum, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h := (mem_erase.mp hi).1
    simp [genMatrix, h, Ne.symm h, ← mul_assoc, hk]
  have iffD : modLattice a x ↔ (p : ℤ) ∣ x k - c x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← mul_right_inj' hk, mul_zero,
      Int.cast_sub, mul_sub, hc, sub_neg_eq_add, add_comm]
    unfold modLattice T
    rw [sum_erase_add _ _ (mem_univ k)]
  rw [iffD]
  constructor
  · rintro ⟨b,hb⟩
    let z := Function.update x k b
    have hz : c z = c x := by
      apply sum_congr rfl
      intro i hi
      simp [z, (mem_erase.mp hi).1]
    refine ⟨z, ?_⟩
    funext i
    by_cases hi : i = k
    · subst i
      rw [row, hz, show z k = b by simp [z], ← hb]
      ring
    · rw [rest z i hi]
      simp [z, hi]
  · rintro ⟨z,rfl⟩
    have hz : c (genMatrix a k *ᵥ z) = c z := by
      apply sum_congr rfl
      intro i hi
      rw [rest z i (mem_erase.mp hi).1]
    rw [hz, row, add_sub_cancel_left]
    exact dvd_mul_right _ _


end OMA.Aux_mo_386754

open OMA.S_mo_386754 OMA.Aux_mo_386754 Finset

theorem OMA.solution : type_of% @OMA.S_mo_386754.main := by
  refine ⟨fun _ _ _ => count, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n inst S h hb
    apply avoid S h 1 (by simpa using hb)
    intro a x hx ha
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,ha⟩⟩
  · intro p n inst hn S h hs _ hb
    apply avoid S h 2
    · have hp := inst.out.one_lt
      have he : p ^ n = p * p ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hq : 0 < p ^ (n - 1) := by positivity
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) ?_
      rw [mul_assoc, Nat.mul_sub_left_distrib, mul_one, ← he]
      have : p ≤ p ^ n := he ▸ Nat.le_mul_of_pos_right p hq
      omega
    · intro a x hx ha
      apply one_lt_card.mpr
      refine ⟨x, mem_filter.mpr ⟨hx,ha⟩, -x, mem_filter.mpr ⟨hs x hx, ?_⟩, ?_⟩
      · simp [modLattice, sum_neg_distrib, show ∑ i, a i * (x i : ZMod p) = 0 from ha]
      · intro he
        obtain ⟨i,hi⟩ := h x hx
        have hi' := congrFun he i
        simp only [Pi.neg_apply] at hi'
        exact hi (by rw [show x i = 0 by omega, Int.cast_zero])
  · intro p n inst a x k hk
    have hk' : (k : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk
    unfold modLattice
    simp only [Int.cast_mul, mul_left_comm (a _) (k : ZMod p), ← mul_sum,
      mul_eq_zero, hk', false_or]
  · intro p n inst a k hk
    exact ⟨determinant a k, spanGen a k hk⟩
  · intro a
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨determinant a 0, ?_⟩
    intro x hx hn
    have hd : (5 : ℤ) ∣ x 0 ^ 2 + x 1 ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      have he : (x 0 : ZMod 5) + 2 * x 1 = 0 := by
        simpa [modLattice, a, Fin.sum_univ_two] using hx
      push_cast
      rw [eq_neg_of_add_eq_zero_left he]
      calc
        _ = (5 : ZMod 5) * (x 1 : ZMod 5) ^ 2 := by ring
        _ = 0 := by rw [show (5 : ZMod 5) = 0 by decide, zero_mul]
    apply Int.le_of_dvd _ hd
    by_contra! h
    apply hn
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

