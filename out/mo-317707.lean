import OMAStatements.S_mo_317707
import Mathlib
-- ID: mo-317707
-- UTC: 2026-12-23T06:38:57Z
-- SHA: e93a9269e7103b29b15f1c8fcfaf2d031d51ad84
-- Model: GPT-6

open Finset OMA.S_mo_317707

theorem OMA.solution : type_of% @OMA.S_mo_317707.main := by
  classical
  constructor
  · intro v
    -- Keep both faces over each nonempty base face until its pair is removed.
    let L (s : Finset Face) : Set Face := {b | b = {v} ∨ b.erase v ∈ s}
    have pair (a b : Face) (e : b.erase v = a) : b = a ∨ b = insert v a := by
      subst a
      by_cases h : v ∈ b
      · exact Or.inr (insert_erase h).symm
      · exact Or.inl (erase_eq_of_notMem h).symm
    have reduce (s : Finset Face) (hs : ∀ a ∈ s, a.Nonempty ∧ v ∉ a) :
        Collapses (L s) {{v}} := by
      induction s using Finset.strongInductionOn with
      | _ s ih =>
        rcases s.eq_empty_or_nonempty with h | h
        · subst s
          have e : L ∅ = {{v}} := by ext b; simp [L]
          rw [e]
          exact .refl _
        obtain ⟨a, ha, maximal⟩ := s.exists_max_image Finset.card h
        obtain ⟨hne, hv⟩ := hs a ha
        have ea : a.erase v = a := erase_eq_of_notMem hv
        have ei : (insert v a).erase v = a := erase_insert hv
        refine Collapses.step _ _ a v (Or.inr (ea.symm ▸ ha : a.erase v ∈ s)) hv
          (Or.inr (by rw [ei]; exact ha)) ?_ ?_
        · intro b hb hab
          have sub : a ⊆ b.erase v := by
            intro x hx
            exact mem_erase.mpr ⟨fun e => hv (e ▸ hx), hab hx⟩
          rcases hb with e | hb
          · subst b
            simpa using hne.mono sub
          exact pair a b (eq_of_subset_of_card_le sub (maximal _ hb)).symm
        · have e : {b ∈ L s | b ≠ a ∧ b ≠ insert v a} = L (s.erase a) := by
            ext b
            change ((b = {v} ∨ b.erase v ∈ s) ∧ b ≠ a ∧ b ≠ insert v a) ↔
              b = {v} ∨ b.erase v ∈ s.erase a
            rw [mem_erase]
            have ne (h : b = {v}) : b.erase v ≠ a := by
              rw [h, erase_singleton]
              exact hne.ne_empty.symm
            have iff : b.erase v ≠ a ↔ b ≠ a ∧ b ≠ insert v a := by
              constructor
              · intro hn
                exact ⟨fun h => hn (h.symm ▸ ea), fun h => hn (h.symm ▸ ei)⟩
              · rintro ⟨h₁, h₂⟩ he
                exact (pair a b he).elim h₁ h₂
            rw [← iff]
            tauto
          rw [e]
          exact ih _ (erase_ssubset ha) fun b hb => hs b (mem_erase.mp hb).2
    let s := univ.filter (fun a : Face => a.Nonempty ∧ v ∉ a)
    have e : {a : Face | a.Nonempty} = L s := by
      ext b
      simp only [L, s, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, notMem_erase,
        not_false_eq_true, and_true]
      constructor
      · intro hb
        by_cases he : (b.erase v).Nonempty
        · exact Or.inr he
        left
        rcases pair ∅ b (not_nonempty_iff_eq_empty.mp he) with h | h
        · exact (hb.ne_empty h).elim
        · simpa using h
      · rintro (rfl | h)
        · exact singleton_nonempty _
        · exact h.mono (erase_subset _ _)
    rw [e]
    exact reduce s fun _ h => (mem_filter.mp h).2
  · intro K t _ _
    have pos {n : ℕ} [NeZero n] (x : Fin n → ℝ) (hx : ∑ i, x i = 1) :
        0 < peak x := by
      by_contra! h
      have z : ∑ i, x i ≤ 0 := sum_nonpos fun i hi => (le_sup' x hi).trans h
      linarith
    have cont {n : ℕ} [NeZero n] : Continuous (peak (n := n)) := by
      have hc := Continuous.finset_sup' (s := (univ : Finset (Fin n)))
        (f := fun i (x : Fin n → ℝ) => x i) univ_nonempty (fun i _ => continuous_apply i)
      convert hc using 1
      funext x
      rw [Finset.sup'_apply]
      rfl
    let A (p : Directions K) := peak p.val.1
    let B (p : Directions K) := peak p.val.2
    have ha (p : Directions K) : 0 < A p := pos _ p.property.2.2.1
    have hb (p : Directions K) : 0 < B p := pos _ p.property.2.2.2.1
    have hd (p : Directions K) := add_pos (ha p) (hb p)
    let r (p : Directions K) := B p / (A p + B p)
    have cr : Continuous r := by
      have ca : Continuous A := cont.comp continuous_subtype_val.fst
      have cb : Continuous B := cont.comp continuous_subtype_val.snd
      exact cb.div (ca.add cb) fun p => (hd p).ne'
    have balance (p : Directions K) :
        0 < r p ∧ r p < 1 ∧ r p * A p = (1 - r p) * B p := by
      refine ⟨div_pos (hb p) (hd p), (div_lt_one (hd p)).mpr (by linarith [ha p]), ?_⟩
      have e : r p * (A p + B p) = B p := div_mul_cancel₀ _ (hd p).ne'
      linarith
    refine ⟨{ toFun := fun q => ⟨(q.val.1, r q.val.1), balance _⟩
              invFun := fun q => ⟨(q.val.1, t), rfl⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun _ => rfl⟩
    · intro q
      exact Subtype.ext (Prod.ext rfl q.property.symm)
    · intro q
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change r q.val.1 = q.val.2
      apply (div_eq_iff (hd q.val.1).ne').mpr
      have e : q.val.2 * A q.val.1 = (1 - q.val.2) * B q.val.1 := q.property.2.2
      linarith
    · exact (continuous_subtype_val.fst.prodMk
        (cr.comp continuous_subtype_val.fst)).subtype_mk _
    · exact (continuous_subtype_val.fst.prodMk continuous_const).subtype_mk _
