import OMAStatements.S_mo_323325
import Mathlib

-- Problem: mo-323325
-- Upstream: https://mathoverflow.net/questions/323325
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_323325
open OMA.S_mo_323325

variable {I : Type}

lemma sparse (g : I → I) (s : Finset I) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j : I, ∀ k ∈ s, g k = i → k = j := by
  classical
  by_cases h : s ⊆ s.image g
  · have hin := Finset.injOn_of_card_image_eq
      (le_antisymm Finset.card_image_le (Finset.card_le_card h))
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (h hi)
    exact ⟨i, hi, j, fun k hk e => hin hk hj (e.trans he.symm)⟩
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    exact ⟨i, hi, i, fun k hk e => (hn (Finset.mem_image.mpr ⟨k, hk, e⟩)).elim⟩

lemma finiteColor (g : I → I) (s : Finset I) :
    ∃ c : I → Fin 3, ∀ i ∈ s, g i ≠ i → c (g i) ≠ c i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, j, hj⟩ := sparse g s hs
      obtain ⟨c, hc⟩ := ih _ (Finset.erase_ssubset hi)
      have third : ∀ a b : Fin 3, ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by decide
      obtain ⟨d, ha, hb⟩ := third (c (g i)) (c j)
      refine ⟨Function.update c i d, ?_⟩
      intro k hk hne
      by_cases e : k = i
      · subst k
        rw [Function.update_self, Function.update_of_ne hne]
        exact ha.symm
      rw [Function.update_of_ne e]
      by_cases f : g k = i
      · rw [f, Function.update_self, hj k hk f]
        exact hb
      rw [Function.update_of_ne f]
      exact hc k (Finset.mem_erase.mpr ⟨e, hk⟩) hne
    · exact ⟨fun _ => 0, fun i hi => (hs ⟨i, hi⟩).elim⟩

lemma color (g : I → I) :
    ∃ c : I → Fin 3, ∀ i, g i ≠ i → c (g i) ≠ c i := by
  classical
  let B := fun i : I => {c : I → Fin 3 | g i ≠ i ∧ c (g i) = c i}
  have ho : ∀ i, IsOpen (B i) := by
    intro i
    have hp : Continuous (fun c : I → Fin 3 => (c (g i), c i)) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isOpen_discrete {p : Fin 3 × Fin 3 | g i ≠ i ∧ p.1 = p.2}).preimage
      hp
  by_contra! h
  have cover : Set.univ ⊆ ⋃ i, B i := by
    intro c _
    obtain ⟨i, hi⟩ := h c
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B ho cover
  obtain ⟨c, hc⟩ := finiteColor g s
  obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ c))
  exact hc i hi he.1 he.2

lemma rigid (U : UltrafilterData I) (g : I → I)
    (h : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) :
    U.U (fun i => g i = i) := by
  obtain ⟨c, hc⟩ := color g
  have large : ∃ a : Fin 3, U.U (fun i => c i = a) := by
    rcases U.ultra (fun i => c i = 0) with h0 | h0
    · exact ⟨0, h0⟩
    rcases U.ultra (fun i => c i = 1) with h1 | h1
    · exact ⟨1, h1⟩
    refine ⟨2, U.upward ?_ (U.inter h0 h1)⟩
    intro i hi
    have aux : ∀ a : Fin 3, a ≠ 0 ∧ a ≠ 1 → a = 2 := by decide
    exact aux _ hi
  obtain ⟨a, ha⟩ := large
  refine U.upward ?_ (U.inter (h _ ha) ha)
  intro i hi
  exact Classical.byContradiction fun hn => hc i hn (hi.1.trans hi.2.symm)

lemma fix {V : Type} (U : UltrafilterData I)
    (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U)
    (hp : ∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x))
    (hf : ∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) :
    kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y := by
  have gen : kI (ultGen U) = ultGen U := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep (kI (ultGen U))
    rw [← hg]
    apply Quotient.sound
    apply rigid U g
    intro P hP
    obtain ⟨f, he, hu⟩ := hp P (ultGen U) ⟨id, rfl, hP⟩
    have eq : U.U (fun i => f i = g i) := Quotient.exact (he.trans hg.symm)
    exact U.upward (fun i hi => (congrArg P hi.1).mp hi.2) (U.inter eq hu)
  refine ⟨gen, ?_⟩
  intro y
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  change k (ultFunc U f (ultGen U)) = ultFunc U f (ultGen U)
  rw [hf, gen]

end OMA.Aux_mo_323325

open OMA.Aux_mo_323325

theorem OMA.solution : type_of% @OMA.S_mo_323325.main := by
  refine ⟨fun g => color g, fun U g => rigid U g, fun U k kI => fix U k kI, ?_⟩
  intro I U e hp hf
  exact (fix U e e hp hf).2
