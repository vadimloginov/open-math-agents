import OMAStatements.S_mo_420581
import Mathlib

-- Problem: mo-420581
-- Upstream: https://mathoverflow.net/questions/420581
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_420581

namespace OMA.Aux_mo_420581

lemma origin {α : Type} (f : ℕ → Option α) (k : ℕ) (a : α)
    (h : throughRound f k = some a) : ∃ t, f t = some a := by
  induction k with
  | zero => exact ⟨1, h⟩
  | succ k ih =>
    rw [throughRound] at h
    cases he : throughRound f k with
    | none => rw [he] at h; exact ⟨_, h⟩
    | some x =>
      rw [he] at h
      exact ih (he.trans h)

lemma success {α : Type} (f : ℕ → Option α) (k : ℕ)
    (h : (f (2 ^ k)).isSome) : (throughRound f k).isSome := by
  cases k with
  | zero => simpa [throughRound] using h
  | succ k =>
    rw [throughRound]
    cases throughRound f k
    · exact h
    · rfl

lemma budget (m T : ℕ) (ht : 0 < T) :
    ∃ k : ℕ, T ≤ 2 ^ k ∧ totalBudget m k ≤ 8 * m * (m + 1) * T := by
  have ex : ∃ k : ℕ, T ≤ 2 ^ k := ⟨T, Nat.lt_two_pow_self.le⟩
  let k := Nat.find ex
  have hk : 2 ^ k ≤ 2 * T := by
    cases e : k with
    | zero => simp; omega
    | succ i =>
      have hi : i < Nat.find ex := show i < k by omega
      have := Nat.find_min ex hi
      rw [pow_succ]
      omega
  have hs (j : ℕ) :
      ∑ i ∈ Finset.range (j + 1), ((2 : ℕ) ^ i + 1) ≤ 4 * 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : 0 < (2 : ℕ) ^ j := by positivity
      omega
  refine ⟨k, Nat.find_spec ex, ?_⟩
  unfold totalBudget
  rw [show 8 * m * (m + 1) * T = m * (m + 1) * (8 * T) by ring]
  exact Nat.mul_le_mul_left _ ((hs k).trans (by omega))

end OMA.Aux_mo_420581

open OMA.Aux_mo_420581

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro p n hp hn F instF finF decF hF solver cs b₀ hb₀ hprim g
  constructor
  · intro k b r h
    obtain ⟨t, ht⟩ := origin _ k _ h
    unfold attempt at ht
    obtain ⟨a, ha, hit⟩ := List.exists_of_findSome?_eq_some ht
    split at hit
    · rename_i hall
      obtain ⟨e, he, pair⟩ := Option.map_eq_some_iff.mp hit
      cases pair
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall b₀ hb₀)
      have hd' : b ^ d.val = b₀ := of_decide_eq_true (Option.filter_eq_some_iff.mp hd).2
      have he' : b ^ e.val = g := of_decide_eq_true (Option.filter_eq_some_iff.mp he).2
      have ha' : orderOf b = p ^ n - 1 := by
        apply le_antisymm
        · exact orderOf_le_card.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_units, hF])
        · rw [← hprim, ← hd', orderOf_pow]
          exact Nat.div_le_self _ _
      have hg : orderOf g = (p ^ n - 1) / Nat.gcd (p ^ n - 1) e.val := by
        rw [← he', orderOf_pow, ha']
      refine ⟨ha, ha', ?_, ?_⟩
      · rw [← hg]
        exact ⟨⟨orderOf_pos g, pow_orderOf_eq_one g⟩, fun _ hx hx' =>
          orderOf_le_of_pow_eq_one hx hx'⟩
      · rw [hg]
    · contradiction
  · intro T ht H
    obtain ⟨k, hk, cost⟩ := budget cs.length T ht
    have ok (x : Fˣ) (hx : x ∈ g :: cs) : (checkedLog solver (2 ^ k) b₀ x).isSome := by
      obtain ⟨e, he, hex⟩ := H _ hk x hx
      exact Option.isSome_iff_exists.mpr ⟨e, Option.filter_eq_some_iff.mpr
        ⟨he, decide_eq_true hex⟩⟩
    have good : (attempt solver cs g (2 ^ k)).isSome := by
      unfold attempt
      refine List.findSome?_isSome_iff.mpr ⟨b₀, hb₀, ?_⟩
      rw [if_pos (List.all_eq_true.mpr (fun x hx => ok x (List.mem_cons_of_mem _ hx)))]
      simpa using ok g (by simp)
    obtain ⟨⟨b, r⟩, hr⟩ := Option.isSome_iff_exists.mp (success (attempt solver cs g) k good)
    exact ⟨k, b, r, hr, cost⟩
