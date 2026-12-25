import OMAStatements.S_mo_401912
import Mathlib

-- ID: mo-401912
-- UTC: 2026-12-25T20:02:18Z
-- SHA: 82f38815c37a674003173ec42a45d8365bdc8872
-- Model: GPT-6
-- It remains to produce the internal witnesses in every countable model
-- failing choice and to exclude them in the models satisfying choice.
open FirstOrder FirstOrder.Language Cardinal OMA.S_mo_401912

theorem OMA.partial_1 : (ZF ⊨ᵇ (expStrictMono ⇔ AC)) ↔
    ∀ (M : ZF.ModelType.{0,0,0}) (_ : Countable M), (¬ M ⊨ AC) ↔
      ∃ m n p q : M, isPowerSetF.Realize ![p,m] ∧ isPowerSetF.Realize ![q,n] ∧
        cardLtF.Realize ![p,q] ∧ ¬ cardLtF.Realize ![m,n] := by
  have unfoldExp (M : ZF.ModelType.{0,0,0}) : (M ⊨ expStrictMono) ↔
      ∀ m n p q : M, ((isPowerSetF.Realize ![p,m] ∧ isPowerSetF.Realize ![q,n]) ∧
        cardLtF.Realize ![p,q]) → cardLtF.Realize ![m,n] := by
    unfold expStrictMono Sentence.Realize Formula.Realize isPowerSet cardLt
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_relabel]
    iterate 4 refine forall_congr' fun _ => ?_
    have aux (φ : LSet.Formula (Fin 2)) (v w : Fin 2 → M) (xs : Fin 0 → M)
        (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
        BoundedFormula.Realize φ v xs ↔ BoundedFormula.Realize φ w default := by
      have : v = w := by funext i; fin_cases i <;> assumption
      rw [this, Subsingleton.elim xs default]
    refine imp_congr (and_congr (and_congr ?_ ?_) ?_) ?_ <;> apply aux <;> rfl
  rw [Theory.models_sentence_iff]
  have red : (∀ M : ZF.ModelType.{0,0,0}, M ⊨ (expStrictMono ⇔ AC)) ↔
      ∀ M : ZF.ModelType.{0,0,0}, Countable M → M ⊨ (expStrictMono ⇔ AC) := by
    refine ⟨fun h M _ => h M, fun h M => ?_⟩
    rcases le_total (#M) ℵ₀ with hm | hm
    · exact h M (mk_le_aleph0_iff.mp hm)
    have hc : LSet.card ≤ ℵ₀ := by
      have (n : ℕ) : Countable (LSet.Relations n) := by
        change Countable (match n with | 2 => Unit | _ => Empty)
        split <;> infer_instance
      have (n : ℕ) : Countable (LSet.Functions n) := inferInstanceAs (Countable Empty)
      exact mk_le_aleph0
    obtain ⟨S, _, hs⟩ := exists_elementarySubstructure_card_eq LSet (∅ : Set M)
      (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simpa using hc) (by simpa using hm)
    simp only [lift_id] at hs
    exact (S.realize_sentence _).mp (h (Theory.ModelType.of ZF S) (mk_le_aleph0_iff.mp hs.le))
  rw [red]
  apply forall_congr'
  intro M
  apply imp_congr_right
  intro _
  rw [Sentence.realize_iff, unfoldExp, ← @not_iff_not _ (M ⊨ AC), @iff_comm _ (¬ M ⊨ AC)]
  push Not
  simp only [and_assoc]

