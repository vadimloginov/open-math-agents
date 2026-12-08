import OMAStatements.S_mo_229106
import Mathlib

-- Problem: mo-229106
-- Upstream: https://mathoverflow.net/questions/229106
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux229106
open OMA.S_mo_229106

def S (d r : ℕ) : Set (Fin d → ℤ) := {x | ∑ i, |x i| ≤ (r : ℤ)}

lemma S_finite (d r : ℕ) : (S d r).Finite := by
  refine Set.Finite.subset (Set.Finite.pi (fun _ : Fin d => Set.finite_Icc (-(r : ℤ)) r)) ?_
  intro x hx i _
  have h1 : |x i| ≤ ∑ i, |x i| :=
    Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hx' : ∑ i, |x i| ≤ (r : ℤ) := hx
  exact abs_le.mp (h1.trans hx')

lemma slice_eq (d r : ℕ) (j : ℤ) (hj : |j| ≤ (r : ℤ)) :
    {x : Fin (d + 1) → ℤ | ∑ i, |x i| ≤ (r : ℤ) ∧ x 0 = j} =
      (fun y : Fin d → ℤ => (Fin.cons j y : Fin (d + 1) → ℤ)) '' S d (r - j.natAbs) := by
  have hc : ((r - j.natAbs : ℕ) : ℤ) = r - |j| := by
    rw [Nat.cast_sub (by zify; exact hj)]; simp
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, S]
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨Fin.tail x, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, h0] at h
      rw [hc]
      simp only [Fin.tail]
      linarith
    · rw [← h0]; exact Fin.cons_self_tail x
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_succ]
    rw [hc] at hy
    simp only [Fin.cons_zero, Fin.cons_succ]
    linarith

lemma slice_ncard (d r : ℕ) (j : ℤ) (hj : |j| ≤ (r : ℤ)) :
    Set.ncard {x : Fin (d + 1) → ℤ | ∑ i, |x i| ≤ (r : ℤ) ∧ x 0 = j} =
      (S d (r - j.natAbs)).ncard := by
  rw [slice_eq d r j hj]
  exact Set.ncard_image_of_injective _
    (fun a b h => Fin.cons_right_injective (α := fun _ => ℤ) j h)

lemma sum_sym (h : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, h j.natAbs = h 0 + 2 * ∑ m ∈ Finset.range n, h (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hI, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · have e1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      have e2 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [e1, e2]; ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma S_rec (d r : ℕ) :
    (S (d + 1) r).ncard = (S d r).ncard + 2 * ∑ m ∈ Finset.range r, (S d m).ncard := by
  have hfin := S_finite (d + 1) r
  rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.Icc (-(r : ℤ)) r)]
  · have : ∀ j ∈ Finset.Icc (-(r : ℤ)) r,
        (Finset.filter (fun x : Fin (d + 1) → ℤ => x 0 = j) hfin.toFinset).card =
          (S d (r - j.natAbs)).ncard := by
      intro j hj
      rw [← slice_ncard d r j (abs_le.mpr (Finset.mem_Icc.mp hj)), ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [S]
    rw [Finset.sum_congr rfl this, sum_sym (fun m => (S d (r - m)).ncard) r]
    simp only [Nat.sub_zero]
    congr 2
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := Finset.mem_range.mp hm
    congr 2
    omega
  · intro x hx
    have hx' : x ∈ S (d + 1) r := by simpa using hx
    have h1 : |x 0| ≤ ∑ i, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ 0)
    exact Finset.mem_Icc.mpr (abs_le.mp (h1.trans hx'))

lemma hockey (k r : ℕ) : ∑ m ∈ Finset.range r, m.choose k = r.choose (k + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

lemma count_rec (d r : ℕ) :
    count (d + 1) r = count d r + 2 * ∑ m ∈ Finset.range r, count d m := by
  have h2 : ∑ m ∈ Finset.range r, count d m =
      ∑ k ∈ Finset.range (d + 1), 2 ^ k * d.choose k * r.choose (k + 1) := by
    unfold count
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hockey]
  have h3 : count d r = ∑ k ∈ Finset.range (d + 2), 2 ^ k * d.choose k * r.choose k := by
    unfold count
    rw [Finset.sum_range_succ _ (d + 1)]
    simp
  rw [h2, h3]
  unfold count
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1), Finset.mul_sum,
    add_right_comm, ← Finset.sum_add_distrib]
  simp only [Nat.choose_zero_right]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ d k]
  ring

lemma S_ncard (d : ℕ) : ∀ r, (S d r).ncard = count d r := by
  induction d with
  | zero =>
    intro r
    have : S 0 r = Set.univ := by ext x; simp [S]
    rw [this]
    simp [count]
  | succ d ih =>
    intro r
    rw [S_rec, count_rec, ih]
    congr 2
    exact Finset.sum_congr rfl fun m _ => ih m

end OMA.Aux229106

theorem OMA.solution : type_of% @OMA.S_mo_229106.main := by
  intro d r
  refine ⟨OMA.Aux229106.S_ncard d r, fun j hj => ?_⟩
  rw [OMA.Aux229106.slice_ncard d r j hj, OMA.Aux229106.S_ncard]
