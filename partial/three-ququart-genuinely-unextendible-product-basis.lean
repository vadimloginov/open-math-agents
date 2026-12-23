import OMAStatements.S_three_ququart_genuinely_unextendible_product_basis
import Mathlib
-- ID: three-ququart-genuinely-unextendible-product-basis
-- UTC: 2026-12-23T20:31:05Z
-- SHA: 1ce28303ed0d895e2727d51f9e94d17f46d2c45e
-- Model: GPT-6
open OMA.S_three_ququart_genuinely_unextendible_product_basis
-- It remains to construct or exclude a simultaneous realization on all three cuts.
theorem OMA.partial_1 {n : ℕ} {x y z : Fin n → Fin 4 → ℂ}
    (h : UnextendibleAcross x y z) (u : Fin 4 → ℂ) (hu : u ≠ 0) :
    16 ≤ Nat.card {i // inner4 u (x i) ≠ 0} := by
  classical
  let S := {i // inner4 u (x i) ≠ 0}
  let T : (Fin 4 × Fin 4 → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun w i => ∑ k, ∑ l, w (k,l) * (y i.val k * z i.val l)
      map_add' := by intros; ext1; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext1; simp [Finset.mul_sum, mul_assoc] }
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 ?_
    intro w hw
    by_contra hn
    obtain ⟨i, hi⟩ := h u hu (star w) (by simpa using hn)
    have hix := left_ne_zero_of_mul hi
    have he := congrFun hw (⟨i,hix⟩ : S)
    apply (right_ne_zero_of_mul hi)
    simpa [innerPair, T] using he
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi, Nat.card_eq_fintype_card, S] using bound

#print axioms OMA.partial_1

theorem OMA.partial_2 {n : ℕ} {a b c : Fin n → Fin 4 → ℂ}
    (i : Fin n) (hi : a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0)
    (ho : ∀ j, i ≠ j → inner4 (a i) (a j) * inner4 (b i) (b j) * inner4 (c i) (c j) = 0)
    (ha : UnextendibleAcross a b c) (hb : UnextendibleAcross b c a)
    (hc : UnextendibleAcross c a b) : 24 ≤ n := by
  classical
  let f := fun (x : Fin n → Fin 4 → ℂ) (j : Fin n) =>
    if inner4 (x i) (x j) ≠ 0 then 1 else (0 : ℕ)
  have lower (x y z : Fin n → Fin 4 → ℂ) (h : UnextendibleAcross x y z)
      (hx : x i ≠ 0) : 16 ≤ ∑ j, f x j := by
    simpa only [f, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
      using OMA.partial_1 h (x i) hx
  have upper : (∑ j, (f a j + f b j + f c j)) ≤ ∑ j : Fin n, (2 + if i = j then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · simp only [f, if_pos e]; split_ifs <;> omega
    · have h := ho j e
      simp only [mul_eq_zero] at h
      simp only [f, if_neg e]; split_ifs <;> grind
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at upper
  have := lower a b c ha hi.1
  have hb' := lower b c a hb hi.2.1
  have hc' := lower c a b hc hi.2.2
  omega

#print axioms OMA.partial_2
