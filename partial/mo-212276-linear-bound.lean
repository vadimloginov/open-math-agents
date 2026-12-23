import OMAStatements.S_mo_212276_linear_bound
import Mathlib
-- ID: mo-212276-linear-bound
-- UTC: 2026-12-23T04:50:28Z
-- SHA: b025f1ce5a67c3576b21f3256e9cefc2f539f4d1
-- Model: GPT-6
-- Colour each edge by its smaller endpoint. At most n colours suffice
-- for the weaker bound t. The missing step is to force an extra colour
-- even on cycles alternating between small and large vertices.
open OMA.S_mo_212276_linear_bound Finset

theorem OMA.partial_1 (n : ℕ) :
    ∃ c : Sym2 (Fin n) → ℕ, coloursUsed c ≤ n ∧
      ∀ t : ℕ, ∀ v : Fin (2*t) → Fin n, Function.Injective v →
        t ≤ cycleColours c v := by
  classical
  let c : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun x y => min x.val y.val, fun x y => min_comm _ _⟩
  refine ⟨c, ?_, ?_⟩
  · unfold coloursUsed
    apply le_trans (card_le_card (t := range n) ?_) (card_range n).le
    intro k hk
    obtain ⟨e, _, rfl⟩ := mem_image.mp hk
    induction e using Sym2.ind with
    | _ x y => exact mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) x.isLt)
  intro t v hv
  let r := finRotate (2*t)
  let f := fun i => c s(v i, v (r i))
  let A := univ.filter fun i => (v i).val ≤ (v (r i)).val
  have ha : Set.InjOn f A := by
    intro i hi j hj h
    change min (v i).val (v (r i)).val = min (v j).val (v (r j)).val at h
    rw [min_eq_left (mem_filter.mp hi).2, min_eq_left (mem_filter.mp hj).2] at h
    exact hv (Fin.ext h)
  have hb : Set.InjOn f ↑(Aᶜ : Finset _) := by
    intro i hi j hj h
    change min (v i).val (v (r i)).val = min (v j).val (v (r j)).val at h
    have aux (k) (hk : k ∈ Aᶜ) : (v (r k)).val ≤ (v k).val := by
      simp [A] at hk
      exact hk.le
    rw [min_eq_right (aux i hi), min_eq_right (aux j hj)] at h
    exact r.injective (hv (Fin.ext h))
  have h1 := card_le_card (image_mono (subset_univ A) (f := f))
  have h2 := card_le_card (image_mono (subset_univ Aᶜ) (f := f))
  rw [card_image_of_injOn ha] at h1
  rw [card_image_of_injOn hb, card_compl, Fintype.card_fin] at h2
  change t ≤ (univ.image f).card
  omega
