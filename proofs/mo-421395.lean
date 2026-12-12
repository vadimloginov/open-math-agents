import OMAStatements.S_mo_421395
import Mathlib

-- Problem: mo-421395
-- Upstream: https://mathoverflow.net/questions/421395
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421395

lemma gap {k n : ℕ} (f : Fin k ↪o Fin n) (i j : Fin k) (h : i ≤ j) :
    (f i).val + j.val ≤ (f j).val + i.val := by
  cases k
  · exact Fin.elim0 i
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_antisymm h (Fin.zero_le _)
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases e : i = j.succ
    · subst i
      exact le_rfl
    have step : j.succ.val = j.castSucc.val + 1 := rfl
    have a := ih (by omega)
    have b : f j.castSucc < f j.succ := f.strictMono Fin.castSucc_lt_succ
    omega

end OMA.Aux_mo_421395

open OMA.S_mo_421395 OMA.Aux_mo_421395

theorem OMA.solution : type_of% @OMA.S_mo_421395.main := by
  intro k n hkn
  refine ⟨⟨?_, ?_⟩, by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]⟩
  · let row := fun (l : {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}) (i : Fin k) =>
      (⟨l.val i.rev + i.val, by have := l.property.1 i.rev; omega⟩ : Fin n)
    have sorted (l) : row l = (youngToSubset hkn l).val.orderEmbOfFin
        (youngToSubset hkn l).property := by
      apply Finset.orderEmbOfFin_unique
      · intro i
        exact Finset.mem_image_of_mem (row l) (Finset.mem_univ i)
      · intro i j hij
        have a := l.property.2 (show j.rev ≤ i.rev by simp only [Fin.le_def, Fin.val_rev]; omega)
        simp only [row, Fin.lt_def]
        omega
    intro l m he
    have e := sorted l
    rw [he, ← sorted m] at e
    apply Subtype.ext
    funext i
    have a := congrArg Fin.val (congrFun e i.rev)
    simpa [row] using a
  · intro s
    let f := s.val.orderEmbOfFin s.property
    have lower (i : Fin k) : i.val ≤ (f i).val := by
      let z : Fin k := ⟨0, by have := i.isLt; omega⟩
      have := gap f z i (by exact Nat.zero_le _)
      simp only [z] at this
      omega
    let l := fun i : Fin k => (f i.rev).val - i.rev.val
    have bound (i : Fin k) : l i ≤ n - k := by
      let t : Fin k := ⟨k - 1, by have := i.isLt; omega⟩
      have a := gap f i.rev t (by change i.rev.val ≤ k - 1; omega)
      have b : t.val = k - 1 := rfl
      unfold l
      omega
    have anti : Antitone l := by
      intro i j hij
      have := gap f j.rev i.rev (by simp only [Fin.le_def, Fin.val_rev]; omega)
      unfold l
      omega
    refine ⟨⟨l, bound, anti⟩, Subtype.ext ?_⟩
    change Finset.univ.image (fun i : Fin k => (⟨l i.rev + i.val, by have := bound i.rev; omega⟩ : Fin n)) = s.val
    refine Eq.trans ?_ (Finset.image_orderEmbOfFin_univ s.val s.property)
    apply Finset.image_congr
    intro i _
    apply Fin.ext
    simp only [l, Fin.rev_rev, Nat.sub_add_cancel (lower i)]
    rfl
