import OMAStatements.S_arxiv_2309_13870
import Mathlib

-- ID: arxiv-2309.13870
-- UTC: 2026-12-26T11:10:46Z
-- SHA: 64172eaf8cd59844f97aa1fb89d302e1c1b856bb
-- Model: GPT-6

open OMA.S_arxiv_2309_13870
open scoped Classical
open MvPolynomial

-- Boundary of the product expansion. Larger output sizes still require hook factorization.
theorem OMA.partial_1 {n : ℕ} {a c : ℚ} {s t v : Shape n}
    (ha : 0 < a) (hc : IsProductCoefficient a s t v c) (h : size v ≤ size s) :
    ∃ Q : JackPolynomial n, IsShiftedJack a t Q ∧
      c = if v = s then eval (fun i => (v i : ℚ)) Q else 0 := by
  obtain ⟨P,Q,B,f,k,hP,hQ,hB,he,rfl,rfl⟩ := hc
  refine ⟨Q,hQ,?_⟩
  let d := size s + size t
  let u : BoundedPartition n d → Shape n := fun i => boundedParts i.val
  have inj : Function.Injective u := by
    intro i j hij
    exact Subtype.ext (funext fun l => Fin.ext (congrFun hij l))
  change size (u k) ≤ size s at h
  change f k = if u k = s then eval (fun i => (u k i : ℚ)) Q else 0
  induction k using (measure fun i => size (u i)).wf.induction with
  | h k ih =>
    let x := fun i => (u k i : ℚ)
    have e := congrArg (eval x) he
    rw [map_mul, map_sum, Finset.sum_eq_single k] at e
    · rw [map_mul, eval_C, hP.2.2 _ k.property.1 h,
        (hB k).2.2 _ k.property.1 le_rfl, if_pos rfl] at e
      have hp : 0 < hookProduct a (u k) (boxes (u k)) / a ^ size (u k) := by
        apply div_pos _ (pow_pos ha _)
        apply Finset.prod_pos
        intro b hb
        rw [if_pos hb]
        unfold upperHook
        positivity
      by_cases hk : u k = s
      · rw [if_pos hk]
        rw [if_pos (show boundedParts k.val = s from hk), congrArg (fun w => hookProduct a w (boxes w) / a ^ size w) hk.symm, mul_comm (f k)] at e
        exact (mul_left_cancel₀ hp.ne' e).symm
      · rw [if_neg hk]
        rw [if_neg (show boundedParts k.val ≠ s from hk), zero_mul] at e
        exact (mul_eq_zero.mp e.symm).resolve_right hp.ne'
    · intro j _ hj
      rw [map_mul, eval_C]
      rcases lt_or_ge (size (u j)) (size (u k)) with hjk | hjk
      · have hj' := ih j hjk (hjk.le.trans h)
        rw [hj', if_neg (show u j ≠ s from fun eq => (hjk.trans_le h).ne (congrArg size eq)), zero_mul]
      · rw [(hB j).2.2 _ k.property.1 hjk, if_neg (show u k ≠ u j from fun eq => hj (inj eq.symm)), mul_zero]
    · simp

theorem OMA.partial_2 {n : ℕ} (s t v : Shape n) (hv : Antitone v)
    (hs : size v ≤ size s) (ht : size v ≤ size t)
    (hc : IsProductCoefficient 1 s t v 1) :
    ∃ U V W : Finset (Fin n × ℕ),
      U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
      U.card + V.card + W.card = size v ∧
      ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W := by
  obtain ⟨Q,hQ,e⟩ := OMA.partial_1 zero_lt_one hc hs
  rw [hQ.2.2 v hv ht] at e
  split_ifs at e with h1 h2 <;> try contradiction
  subst s t
  simp only [one_pow, div_one] at e
  have card : (boxes v).card = size v := by
    unfold boxes size
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.card_image_of_injective _ (fun j k h => (Prod.mk.inj h).2), Finset.card_range]
    · intro i _ j _ hij
      simp [Function.onFun, Finset.disjoint_left, hij.symm]
  refine ⟨∅,∅,boxes v,by simp,by simp,by simp,by simpa using card,?_⟩
  intro a c ha h
  obtain ⟨R,hR,ec⟩ := OMA.partial_1 ha h hs
  rw [if_pos rfl,hR.2.2 v hv le_rfl, if_pos rfl] at ec
  have hd : hookProduct a v (boxes v) = a ^ size v := by
    rw [← card, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro b hb
    rw [if_pos hb]
    have hb1 : upperHook 1 v b ≤ 1 := by
      conv_rhs => rw [e]
      unfold hookProduct
      rw [← Finset.mul_prod_erase _ _ hb, if_pos hb]
      apply le_mul_of_one_le_right (by unfold upperHook; positivity)
      apply Finset.one_le_prod
      intro z hz
      rw [if_pos (Finset.mem_of_mem_erase hz)]
      unfold upperHook
      linarith [Nat.cast_nonneg (α := ℚ) (arm v z), Nat.cast_nonneg (α := ℚ) (leg v z)]
    unfold upperHook at *
    nlinarith [Nat.cast_nonneg (α := ℚ) (arm v b), Nat.cast_nonneg (α := ℚ) (leg v b)]
  rw [hd, div_self (pow_ne_zero _ ha.ne')] at ec
  rw [ec,mul_one]
