import OMAStatements.S_mo_183113
import Mathlib

-- Problem: mo-183113
-- Upstream: https://mathoverflow.net/questions/183113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_183113
open OMA.S_mo_183113

def support {m : ℕ} (S : Fin m → Bool) := Finset.univ.filter fun i => S i = true

lemma dim {n : ℕ} (S : Fin (n - 1) → Bool) : cellDim S = (support S).card := by
  have aux (k : ℕ) (hk : k ≤ n - 1) :
      countPrefix S k hk = ((support S).filter fun i => i.val < k).card := by
    induction k with
    | zero => simp [countPrefix]
    | succ k ih =>
      rw [countPrefix, ih]
      by_cases h : S ⟨k, hk⟩ = true
      · rw [if_pos h]
        have e : ((support S).filter fun i => i.val < k+1) =
            insert ⟨k, hk⟩ ((support S).filter fun i => i.val < k) := by
          ext i
          simp [support, Fin.ext_iff]
          by_cases hi : i.val = k
          · have he : i = ⟨k, hk⟩ := Fin.ext hi
            subst i
            simp [h]
          · simp only [hi, show i.val ≤ k ↔ i.val < k by omega, false_or]
        rw [e, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg h, Nat.add_zero]
        congr 1
        ext i
        simp [support]
        by_cases hi : i.val = k
        · have he : i = ⟨k, hk⟩ := Fin.ext hi
          subst i
          simp [h]
        · intro _
          omega
  unfold cellDim
  rw [aux, Finset.filter_true_of_mem (fun i _ => i.isLt)]

lemma realize (n : ℕ) (S : Fin (n - 1) → Bool) : ∃ z : LexConfig n, fnStratum z = S := by
  cases n
  · exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, funext fun i => Fin.elim0 i⟩
  rename_i n
  let x (i : Fin (n+1)) := countPrefix (fun j => !S j) i.val (by omega)
  have mono : Monotone x := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    simp [x, countPrefix]
  refine ⟨⟨fun i => (x i, i.val), ?_⟩, ?_⟩
  · intro i j hij
    have h := mono (show i ≤ j from Nat.le_of_lt hij)
    unfold lexLt
    dsimp
    omega
  · funext i
    simp [fnStratum, x, countPrefix]

end OMA.Aux_mo_183113

open OMA.S_mo_183113 OMA.Aux_mo_183113 in
theorem OMA.solution : type_of% @OMA.S_mo_183113.main := by
  refine ⟨realize, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n S
    rw [dim, Finset.card_eq_zero, Finset.ext_iff, funext_iff]
    simp [support]
  · intro n S
    rw [dim, Finset.card_eq_one]
    apply exists_congr
    intro i
    rw [Finset.ext_iff, funext_iff]
    simp [support, oneCell]
    apply forall_congr'
    intro a
    by_cases h : a = i <;> simp [h]
  · intro n i j h
    simpa [oneCell] using congrFun h i
  · intro n S
    rw [dim, Finset.card_eq_two]
    have eq (i j : Fin (n-1)) : support S = {i,j} ↔ S = twoCell n i j := by
      rw [Finset.ext_iff, funext_iff]
      simp [support, twoCell]
      apply forall_congr'
      intro a
      by_cases h : a = i <;> by_cases g : a = j <;> simp [h,g]
    constructor
    · rintro ⟨i,j,h,e⟩
      rcases lt_or_gt_of_ne h with l | l
      · exact ⟨i,j,l,(eq i j).mp e⟩
      · exact ⟨j,i,l,(eq j i).mp (e.trans (Finset.pair_comm _ _))⟩
    · rintro ⟨i,j,h,e⟩
      exact ⟨i,j,by omega,(eq i j).mpr e⟩
  · intro n i j a b hij hab e
    have hi := congrFun e i
    have hj := congrFun e j
    simp [twoCell] at hi hj
    omega
  · intro n i j h
    by_cases e : j.val = i.val + 1
    · simp [classifyTwoCell, boundaryWord, e, expSum]
    · have l : i.val + 2 ≤ j.val := by omega
      simp [classifyTwoCell, boundaryWord, e, l, expSum]
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2+k-2 = k by omega, show 2+k-1 = k+1 by omega]
    unfold choose2
    cases k with
    | zero => decide
    | succ k =>
      simp only [Nat.succ_sub_one]
      rw [show ((k+1) + 1) * (k+1) = (k+1) * k + 2 * (k+1) by ring]
      omega
