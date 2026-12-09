import OMAStatements.S_mo_346489
import Mathlib

-- Problem: mo-346489
-- Upstream: https://mathoverflow.net/questions/346489
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux346489

open Matrix Polynomial

def EG : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)]
def EH : List (ℕ × ℕ) := [(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3)]

/-- The graph on `Fin 6` with the given edge list. -/
def mk (E : List (ℕ × ℕ)) : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (E : List (ℕ × ℕ)) : DecidableRel (mk E).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)))

def MG : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 0, -1, -1, -1, -1; 0, 2, 0, 0, -1, -1; -1, 0, 2, -1, 0, 0;
     -1, 0, -1, 2, 0, 0; -1, -1, 0, 0, 2, 0; -1, -1, 0, 0, 0, 2]
def MH : Matrix (Fin 6) (Fin 6) ℤ :=
  !![3, 0, -1, 0, -1, -1; 0, 3, -1, 0, -1, -1; -1, -1, 3, -1, 0, 0;
     0, 0, -1, 1, 0, 0; -1, -1, 0, 0, 2, 0; -1, -1, 0, 0, 0, 2]
def PM : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, -1, 1, 0, 1, 1; -1, 1, 1, 1, 0, 0; 1, 1, 1, -1, 0, 0;
     0, 1, -1, 0, 1, 1; 1, 0, 0, 1, -1, 1; 1, 0, 0, 1, 1, -1]

lemma lap_entry {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) : G.lapMatrix ℝ i j =
      if i = j then ∑ k, (if G.Adj i k then (1 : ℝ) else 0) else if G.Adj i j then -1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree_eq_sum_if_adj]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
    split_ifs <;> simp

lemma entG : ∀ i j : Fin 6, (if i = j then ∑ k, (if (mk EG).Adj i k then (1 : ℤ) else 0)
    else if (mk EG).Adj i j then -1 else 0) = MG i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

lemma entH : ∀ i j : Fin 6, (if i = j then ∑ k, (if (mk EH).Adj i k then (1 : ℤ) else 0)
    else if (mk EH).Adj i j then -1 else 0) = MH i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

lemma lapG [inst : DecidableEq (Fin 6)] [d : DecidableRel (mk EG).Adj] :
    (mk EG).lapMatrix ℝ = MG.map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [lap_entry, Matrix.map_apply, ← entG i j]
  push_cast
  congr! 
  
lemma lapH [inst : DecidableEq (Fin 6)] [d : DecidableRel (mk EH).Adj] :
    (mk EH).lapMatrix ℝ = MH.map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [lap_entry, Matrix.map_apply, ← entH i j]
  push_cast
  congr!

lemma int1 : PM * MG = MH * PM := by decide
lemma int2 : PMᵀ * PM = Matrix.diagonal (fun _ => 4) := by decide
lemma int3 : PM * PMᵀ = Matrix.diagonal (fun _ => 4) := by decide

lemma map4 : ((Matrix.diagonal (fun _ => 4) : Matrix (Fin 6) (Fin 6) ℤ)).map (Int.castRingHom ℝ) =
    (4 : ℝ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.smul_apply, h]

lemma charpoly6 [DecidableRel (mk EG).Adj] [DecidableRel (mk EH).Adj] :
    ((mk EG).lapMatrix ℝ).charpoly = ((mk EH).lapMatrix ℝ).charpoly := by
  rw [lapG, lapH]
  change (MG.map (Int.castRingHom ℝ)).charpoly = (MH.map (Int.castRingHom ℝ)).charpoly
  set f := Int.castRingHom ℝ
  have e1 : PM.map f * MG.map f = MH.map f * PM.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, int1]
  have e2 : (PM.map f)ᵀ * PM.map f = (4 : ℝ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, int2, map4]
  have e3 : PM.map f * (PM.map f)ᵀ = (4 : ℝ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, int3, map4]
  have e4 : MH.map f = (PM.map f * MG.map f) * ((1 / 4 : ℝ) • (PM.map f)ᵀ) := by
    rw [e1, Matrix.mul_assoc, Matrix.mul_smul, e3, smul_smul]
    norm_num
  rw [e4, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.smul_mul, e2, smul_smul]
  norm_num

lemma charpoly6g [inst : DecidableEq (Fin 6)] [DecidableRel (mk EG).Adj]
    [DecidableRel (mk EH).Adj] :
    ((mk EG).lapMatrix ℝ).charpoly = ((mk EH).lapMatrix ℝ).charpoly := by
  obtain rfl : inst = instDecidableEqFin 6 := Subsingleton.elim _ _
  exact charpoly6

lemma connG : (mk EG).Connected := by
  have h : ∀ v : Fin 6, (mk EG).Reachable v 0 := by
    have a : ∀ i j : Fin 6, (mk EG).Adj i j → (mk EG).Reachable i j := fun _ _ h => h.reachable
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (a 1 4 (by decide)).trans (a 4 0 (by decide))
    · exact a 2 0 (by decide)
    · exact a 3 0 (by decide)
    · exact a 4 0 (by decide)
    · exact a 5 0 (by decide)
  exact ⟨fun u v => (h u).trans (h v).symm⟩

lemma connH : (mk EH).Connected := by
  have h : ∀ v : Fin 6, (mk EH).Reachable v 0 := by
    have a : ∀ i j : Fin 6, (mk EH).Adj i j → (mk EH).Reachable i j := fun _ _ h => h.reachable
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (a 1 2 (by decide)).trans (a 2 0 (by decide))
    · exact a 2 0 (by decide)
    · exact (a 3 2 (by decide)).trans (a 2 0 (by decide))
    · exact a 4 0 (by decide)
    · exact a 5 0 (by decide)
  exact ⟨fun u v => (h u).trans (h v).symm⟩

lemma triG : ¬ (mk EG).CliqueFree 3 := by
  intro h
  refine h {0, 2, 3} ?_
  rw [SimpleGraph.is3Clique_iff]
  exact ⟨0, 2, 3, by decide, by decide, by decide, rfl⟩

lemma triH : (mk EH).CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  revert a b c
  decide

lemma noniso {V : Type*} {G H : SimpleGraph V} (hG : ¬ G.CliqueFree 3) (hH : H.CliqueFree 3) :
    ¬ Nonempty (G ≃g H) := by
  rintro ⟨φ⟩
  exact hG (hH.comap φ.isContained)

/-- Laplacian charpoly of a graph mapped along an embedding. -/
lemma charpoly_map_emb {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G.map f).Adj] :
    ((G.map f).lapMatrix ℝ).charpoly =
      (G.lapMatrix ℝ).charpoly * X ^ Fintype.card ↥(Set.range f)ᶜ := by
  classical
  let e : V ⊕ ↥(Set.range f)ᶜ ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range f))
  have el : ∀ v, e (Sum.inl v) = f v := fun v => by simp [e]
  have er : ∀ c, e (Sum.inr c) = c.1 := fun c => by simp [e]
  have adj1 : ∀ a b, (G.map f).Adj (f a) (f b) ↔ G.Adj a b := fun a b => by simp
  have adj2 : ∀ (c : ↥(Set.range f)ᶜ) w, ¬ (G.map f).Adj c.1 w := by
    intro c w h
    rw [SimpleGraph.map_adj] at h
    obtain ⟨u, v, -, hu, -⟩ := h
    exact c.2 ⟨u, hu⟩
  have key : ((G.map f).lapMatrix ℝ).submatrix e e =
      Matrix.fromBlocks (G.lapMatrix ℝ) 0 0 (0 : Matrix ↥(Set.range f)ᶜ ↥(Set.range f)ᶜ ℝ) := by
    ext x y
    rw [Matrix.submatrix_apply, lap_entry]
    rcases x with i | c <;> rcases y with j | c'
    · rw [el, el, Matrix.fromBlocks_apply₁₁, lap_entry]
      simp only [f.injective.eq_iff, adj1]
      congr 1
      calc (∑ k, if (G.map f).Adj (f i) k then (1 : ℝ) else 0)
          = ∑ k ∈ Finset.univ.map f, if (G.map f).Adj (f i) k then (1 : ℝ) else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro w _ hw
            rw [if_neg]
            intro h
            rw [SimpleGraph.map_adj] at h
            obtain ⟨u, v, -, -, hv⟩ := h
            exact hw (by simp [← hv])
        _ = ∑ v, if (G.map f).Adj (f i) (f v) then (1 : ℝ) else 0 := Finset.sum_map _ _ _
        _ = _ := by simp only [adj1]
    · rw [el, er, Matrix.fromBlocks_apply₁₂]
      have h1 : f i ≠ c'.1 := fun h => c'.2 ⟨i, h⟩
      have h2 : ¬ (G.map f).Adj (f i) c'.1 := fun h => adj2 c' _ h.symm
      simp [h1, h2]
    · rw [el, er, Matrix.fromBlocks_apply₂₁]
      have h1 : c.1 ≠ f j := fun h => c.2 ⟨j, h.symm⟩
      simp [h1, adj2 c]
    · rw [er, er, Matrix.fromBlocks_apply₂₂]
      simp [adj2 c]
  have h1 : ((G.map f).lapMatrix ℝ).charpoly =
      (((G.map f).lapMatrix ℝ).submatrix e e).charpoly :=
    (Matrix.charpoly_reindex e.symm ((G.map f).lapMatrix ℝ)).symm
  rw [h1, key, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero]

end OMA.Aux346489

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  open OMA.Aux346489 in
  refine ⟨⟨mk EG, mk EH, connG, connH, noniso triG triH, ?_⟩, ?_⟩
  · exact @charpoly6 (fun _ _ => propDecidable _) (fun _ _ => propDecidable _)
  intro n hn
  refine ⟨(mk EG).map (Fin.castLEEmb hn), (mk EH).map (Fin.castLEEmb hn), ?_, ?_⟩
  · exact noniso (by rw [SimpleGraph.cliqueFree_map_iff]; exact triG)
      (by rw [SimpleGraph.cliqueFree_map_iff]; exact triH)
  · rw [charpoly_map_emb, charpoly_map_emb, charpoly6g]
