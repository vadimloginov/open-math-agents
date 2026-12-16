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
    (i j : V) : G.lapMatrix ℚ i j =
      if i = j then ∑ k, (if G.Adj i k then (1 : ℚ) else 0) else if G.Adj i j then -1 else 0 := by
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
    (mk EG).lapMatrix ℚ = MG.map (Int.cast : ℤ → ℚ) := by
  ext i j
  rw [lap_entry, Matrix.map_apply, ← entG i j]
  push_cast
  congr! 
  
lemma lapH [inst : DecidableEq (Fin 6)] [d : DecidableRel (mk EH).Adj] :
    (mk EH).lapMatrix ℚ = MH.map (Int.cast : ℤ → ℚ) := by
  ext i j
  rw [lap_entry, Matrix.map_apply, ← entH i j]
  push_cast
  congr!

lemma int1 : PM * MG = MH * PM := by decide
lemma int2 : PMᵀ * PM = Matrix.diagonal (fun _ => 4) := by decide
lemma int3 : PM * PMᵀ = Matrix.diagonal (fun _ => 4) := by decide

lemma map4 : ((Matrix.diagonal (fun _ => 4) : Matrix (Fin 6) (Fin 6) ℤ)).map (Int.castRingHom ℚ) =
    (4 : ℚ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.smul_apply, h]

lemma charpoly6 [DecidableRel (mk EG).Adj] [DecidableRel (mk EH).Adj] :
    ((mk EG).lapMatrix ℚ).charpoly = ((mk EH).lapMatrix ℚ).charpoly := by
  rw [lapG, lapH]
  change (MG.map (Int.castRingHom ℚ)).charpoly = (MH.map (Int.castRingHom ℚ)).charpoly
  set f := Int.castRingHom ℚ
  have e1 : PM.map f * MG.map f = MH.map f * PM.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, int1]
  have e2 : (PM.map f)ᵀ * PM.map f = (4 : ℚ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, int2, map4]
  have e3 : PM.map f * (PM.map f)ᵀ = (4 : ℚ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, int3, map4]
  have e4 : MH.map f = (PM.map f * MG.map f) * ((1 / 4 : ℚ) • (PM.map f)ᵀ) := by
    rw [e1, Matrix.mul_assoc, Matrix.mul_smul, e3, smul_smul]
    norm_num
  rw [e4, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.smul_mul, e2, smul_smul]
  norm_num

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

end OMA.Aux346489

theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  refine ⟨OMA.Aux346489.mk OMA.Aux346489.EG, OMA.Aux346489.mk OMA.Aux346489.EH, inferInstance, inferInstance,
    OMA.Aux346489.charpoly6, ?_⟩
  exact not_nonempty_iff.mp (OMA.Aux346489.noniso OMA.Aux346489.triG OMA.Aux346489.triH)
