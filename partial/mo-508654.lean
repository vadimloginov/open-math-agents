import OMAStatements.S_mo_508654
import Mathlib
-- ID: mo-508654
-- UTC: 2026-12-23T03:41:43Z
-- SHA: 0f7402322d43f18deb636211fcaea4f0c06639d6
-- Model: GPT-6
-- It remains to construct the coordinate sets T and stationary witnesses S
-- for every family in the specified cardinal arithmetic range.

open Cardinal Set Order OMA.S_mo_508654
universe u

theorem OMA.partial_1 {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hc : ℵ₀ < cof α) (hi : ∀ a : α, #(Iio a) < cof α)
    (C : α → Set α) (hC : ∀ a, IsClub (C a)) :
    IsClub {a | ∀ b < a, a ∈ C b} := by
  constructor
  · intro t ht hn _ a ha b hb
    obtain ⟨z,hz,hbz⟩ : ∃ z ∈ t, b < z := by
      by_contra! h
      exact hb.not_ge (ha.2 (fun z hz => by simpa using h z hz))
    apply (hC b).isLUB_mem (t := t ∩ Ioi b) (fun w hw => ht hw.1 b hw.2) ⟨z,hz,hbz⟩
    exact ⟨fun w hw => ha.1 hw.1, fun w hw => ha.2 fun v hv =>
      (lt_or_ge b v).elim (fun h => hw ⟨hv,h⟩) (fun h => h.trans (hbz.le.trans (hw ⟨hz,hbz⟩)))⟩
  · intro x
    haveI : Nonempty α := ⟨x⟩
    letI := WellFoundedLT.toOrderBot (α := α)
    letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (α := α)
    have step : ∀ a : α, ∃ z, a ≤ z ∧ ∀ b < a, z ∈ C b := by
      intro a
      have h := IsClub.iInter (f := fun b : Iio a => C b) hc.ne'
        (by simpa using hi a) (fun b => hC b)
      obtain ⟨z,hz,ha⟩ := h.isCofinal a
      exact ⟨z,ha,fun b hb => mem_iInter.mp hz ⟨b,hb⟩⟩
    choose f hf hf' using step
    let g : ℕ → α := Nat.rec x (fun _ z => f z)
    have mg : Monotone g := monotone_nat_of_le_succ (fun i => hf (g i))
    have hg : BddAbove (range g) := by
      refine .of_not_isCofinal fun h => (cof_le h).not_gt (hc.trans_le' ?_)
      simpa using mk_range_le_lift (f := g)
    refine ⟨sSup (range g),?_,le_csSup hg ⟨0,rfl⟩⟩
    intro b hb
    obtain ⟨i,hi'⟩ : ∃ i, b < g i := by
      by_contra! h
      exact hb.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact h i))
    apply (hC b).isLUB_mem (t := range fun n => g (max i n + 1)) _ (range_nonempty _)
    · constructor
      · rintro _ ⟨n,rfl⟩
        exact le_csSup hg ⟨max i n + 1,rfl⟩
      · intro w hw
        apply csSup_le (range_nonempty _)
        rintro _ ⟨n,rfl⟩
        exact (mg (show n ≤ max i n + 1 by omega)).trans (hw ⟨n,rfl⟩)
    · rintro _ ⟨n,rfl⟩
      exact hf' (g (max i n)) b (hi'.trans_le (mg (le_max_left _ _)))

theorem OMA.partial_2 {κ lam : Cardinal.{u}} (hκ : ℵ₀ < κ) (hr : κ.IsRegular) :
    WeakDiamond κ lam ↔
    ∀ F : Set (Set κ.ord.ToType), #F ≤ lam →
      ∃ T : κ.ord.ToType → Set κ.ord.ToType, ∀ B ∈ F,
        ∃ S : Set κ.ord.ToType, IsStationary S ∧ ∀ b : κ.ord.ToType,
          ∃ C : Set κ.ord.ToType, IsClub C ∧
            ∀ a ∈ S ∩ C, b < a → (a ∈ T b ↔ b ∈ B) := by
  have hc : ℵ₀ < cof κ.ord.ToType := by rw [Ordinal.cof_toType,hr.cof_ord]; exact hκ
  have hi : ∀ a : κ.ord.ToType, #(Iio a) < cof κ.ord.ToType := by
    intro a
    rw [Ordinal.cof_toType,hr.cof_ord]
    simpa using mk_Iio_lt a (by simp)
  constructor
  · intro h F hF
    obtain ⟨A,_,ha⟩ := h F hF
    refine ⟨fun b => {a | b ∈ A a},fun B hb => ⟨_,ha B hb,fun b => ⟨univ,.univ,?_⟩⟩⟩
    intro a hmem hlt
    change b ∈ A a ↔ _
    rw [← show B ∩ Iio a = A a from hmem.1]
    simp [hlt]
  · intro h F hF
    obtain ⟨T,ht⟩ := h F hF
    refine ⟨fun a => {b | b < a ∧ a ∈ T b},fun _ _ h => h.1,?_⟩
    intro B hb
    obtain ⟨S,hs,hb'⟩ := ht B hb
    choose C hC he using hb'
    intro D hd
    obtain ⟨a,ha,had,hac⟩ := hs (hd.inter hc.ne' (OMA.partial_1 hc hi C hC))
    refine ⟨a,?_,had⟩
    change B ∩ Iio a = {b | b < a ∧ a ∈ T b}
    ext b
    by_cases hlt : b < a
    · simp [hlt,he b a ⟨ha,hac b hlt⟩ hlt]
    · simp [hlt]
