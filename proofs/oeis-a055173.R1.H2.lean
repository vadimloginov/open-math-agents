import OMAReductions.R_oeis_a055173_R1
import Mathlib

-- Step oeis-a055173.R1.H2: hypothesis H2 of reduction oeis-a055173.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a055173


namespace OMA.AuxStep
open OMA.S_oeis_a055173

lemma distinct (xs : List ℕ) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: ys =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma pref {i j : ℕ} (h : i ≤ j) : (stage i).eraseDups <+: (stage j).eraseDups := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [stage, List.eraseDups_append]
    exact ih.trans (List.prefix_append _ _)

def counter (n : ℕ) := (stage n).count 1

lemma growth : StrictMono counter := by
  apply strictMono_nat_of_lt_succ
  intro n
  have one : 1 ∈ (stage n).eraseDups := (pref (Nat.zero_le n)).subset (by simp [stage])
  have hm : 1 ∈ nextSegment (stage n) :=
    List.mem_flatMap.mpr ⟨1, one, by simp⟩
  unfold counter
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr hm)

lemma enough (n : ℕ) : n ≤ (stage n).eraseDups.length := by
  have sub : (List.range n).map counter ⊆ (stage n).eraseDups := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    apply (pref (show i + 1 ≤ n from List.mem_range.mp hi)).subset
    rw [List.mem_eraseDups, stage]
    have one : 1 ∈ (stage i).eraseDups := (pref (Nat.zero_le i)).subset (by simp [stage])
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨1, one, by simp [counter]⟩)
  simpa using (List.nodup_range.map growth.injective).length_le_of_subset sub

noncomputable def first (n : ℕ) := sInf {k : ℕ | n - 1 < (stage k).eraseDups.length}

lemma bound (n : ℕ) : n - 1 < (stage (first n)).eraseDups.length := by
  apply Nat.sInf_mem (s := {k : ℕ | n - 1 < (stage k).eraseDups.length})
  exact ⟨n + 1, lt_of_lt_of_le (by omega) (enough _)⟩

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_oeis_a055173_R1.H2 := by
  intro i hi j hj h
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  unfold OMA.S_oeis_a055173.a at h
  erw [List.getD_eq_getElem _ _ (bound i), List.getD_eq_getElem _ _ (bound j),
    (pref (le_max_left (first i) (first j))).getElem (bound i),
    (pref (le_max_right (first i) (first j))).getElem (bound j)] at h
  have he := (distinct _).getElem_inj_iff.mp h
  omega
