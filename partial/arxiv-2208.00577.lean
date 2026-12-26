import OMAStatements.S_arxiv_2208_00577
import Mathlib
-- ID: arxiv-2208.00577
-- UTC: 2026-12-26T17:56:28Z
-- SHA: a70ee3a3972bd546835c11235ba63f2c004c86bd
-- Model: GPT-6
-- The case s > 2 remains open here.
open OMA.S_arxiv_2208_00577
theorem OMA.partial_1 (m : ℕ) :
    (∑ x ∈ paths (2*m+1) 2, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths (2*m+1) 2, symString (area x) (dinv x) := by
  classical
  let f (k : ℕ) : Steps (2*m+1) 2 :=
    ![⟨m-k, by omega⟩, ⟨m+1+min k m, by omega⟩]
  have hp (x : Steps (2*m+1) 2) : x ∈ paths (2*m+1) 2 ↔
      (x 0).val + (x 1).val = 2*m+1 ∧ (x 0).val ≤ m := by
    simp [paths, IsDyck, heightThrough, Fin.sum_univ_two]
  have hf (k : ℕ) (hk : k ≤ m) : f k ∈ paths (2*m+1) 2 := by
    rw [hp]
    simp [f, min_eq_left hk]
    omega
  have he (x : Steps (2*m+1) 2) (hx : x ∈ paths (2*m+1) 2) :
      f (m-(x 0).val) = x := by
    rw [hp] at hx
    funext i
    apply Fin.ext
    fin_cases i <;> simp [f] <;> omega
  have ha (x : Steps (2*m+1) 2) : area x = m-(x 0).val ∧ dinv x = m-(m-(x 0).val) := by
    simp [dinv, area, triangleCells, degree, Fin.sum_univ_two]
    all_goals omega
  have ht : maximalPaths (2*m+1) 2 = {f 0} := by
    ext x
    simp only [maximalPaths, Finset.mem_filter, Finset.mem_singleton]
    have h : IsMaximal x ↔ (x 0).val = m := by
      simp [IsMaximal, heightThrough, Fin.sum_univ_two]
    rw [h]
    constructor
    · rintro ⟨hx,h0⟩
      simpa [h0] using (he x hx).symm
    · rintro rfl
      exact ⟨hf 0 (by omega), by simp [f]⟩
  rw [ht, Finset.sum_singleton, (ha _).1, (ha _).2]
  simp only [show ((f 0) 0).val = m by simp [f], Nat.sub_self, Nat.sub_zero,
    symString, zero_le, if_true, zero_add]
  symm
  apply Finset.sum_bij (fun k _ => f k)
  · exact fun k hk => hf k (Finset.mem_Icc.mp hk).2
  · intro i hi j hj hij
    have e := congrArg (fun x : Steps (2*m+1) 2 => (x 0).val) hij
    simp [f] at e
    simp at hi hj
    omega
  · exact fun x hx => ⟨_, Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.sub_le _ _⟩, he x hx⟩
  · intro k hk
    rw [(ha _).1, (ha _).2]
    have e : m - ((f k) 0).val = k := by
      simp [f]
      simp at hk
      omega
    rw [e]
#print axioms OMA.partial_1
