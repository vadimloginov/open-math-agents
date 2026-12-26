import OMAStatements.S_arxiv_2407_20217
-- ID: arxiv-2407.20217
-- UTC: 2026-12-26T12:42:29Z
-- SHA: 54ff370a6ae9a27753b771bde97238d17b3bd572
-- Model: GPT-6
-- Looplessness for all optimal multigraphs with at least two vertices.
-- The classification of loopless optimizers as Petersen subdivisions remains open.
open OMA.S_arxiv_2407_20217 Finset Relation

theorem OMA.partial_1 {n m : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (G : MultiGraph n m) (hc : ConnectedWith G univ)
    (opt : ∀ H : MultiGraph n m, ConnectedWith H univ → reliability H p ≤ reliability G p)
    (i : Fin m) : (G i).1 ≠ (G i).2 := by
  classical
  intro hi
  have loop : ∀ x y, Endpoints (G i) x y → x = y := by
    intro x y h
    rcases h with e|e <;> rw [e] at hi <;> first | exact hi | exact hi.symm
  have bad : ¬ ConnectedWith G {i} := by
    intro h
    have aux : ∀ a b, ReflTransGen (fun x y => ∃ j ∈ ({i} : Finset (Fin m)), Endpoints (G j) x y) a b → a = b := by
      intro a b r
      induction r with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨j,hj,e⟩ := step
        rw [mem_singleton.mp hj] at e
        exact ih.trans (loop _ _ e)
    have e := aux _ _ (h ⟨0, by omega⟩ ⟨1, by omega⟩)
    simp at e
  let D := univ.filter (fun S : Finset (Fin m) => i ∈ S ∧ ¬ ConnectedWith G S)
  obtain ⟨S,hS,hmax⟩ := exists_max_image D card ⟨{i}, by simp [D,bad]⟩
  obtain ⟨hiS,hdis⟩ := (mem_filter.mp hS).2
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact hdis (by rwa [show S = univ from eq_univ_of_forall h])
  have hjc : ConnectedWith G (insert j S) := by
    by_contra h
    have := hmax (insert j S) (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem hiS,h⟩)
    rw [card_insert_of_notMem hj] at this
    omega
  let H := Function.update G i (G j)
  have transfer (A B : Finset (Fin m))
      (f : ∀ t ∈ A, t ≠ i → ∃ u ∈ B, H u = G t)
      (h : ConnectedWith G A) : ConnectedWith H B := by
    intro a b
    induction h a b with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨t,ht,e⟩ := step
      by_cases he : t = i
      · subst t
        exact (loop _ _ e) ▸ ih
      obtain ⟨u,hu,eu⟩ := f t ht he
      exact ih.tail ⟨u,hu,eu.symm ▸ e⟩
  have monoC (A) := transfer A A (fun t ht ne => ⟨t,ht,Function.update_of_ne ne _ _⟩)
  have good : ConnectedWith H S := by
    apply transfer _ _ _ hjc
    intro t ht ne
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨i,hiS,Function.update_self ..⟩
    exact ⟨t,ht,Function.update_of_ne ne _ _⟩
  apply (opt H (monoC _ hc)).not_gt
  unfold reliability
  apply sum_lt_sum
  · intro A _
    split_ifs with h g g
    · exact le_rfl
    · exact False.elim (g (monoC _ h))
    · exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hq.le) _)
    · exact le_rfl
  · refine ⟨S,mem_powerset.mpr (subset_univ _),?_⟩
    rw [if_neg hdis,if_pos good]
    exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _)
#print axioms OMA.partial_1
