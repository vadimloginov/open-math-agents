import OMAStatements.S_mo_365570
import Mathlib

-- Problem: mo-365570
-- Upstream: https://mathoverflow.net/questions/365570
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


open OMA.S_mo_365570
namespace OMA.Aux_mo_365570
variable {l : ℕ} (a : Fin l → ℕ)

lemma alt (m : List ℕ) (t : Equiv.Perm (Fin l)) :
    frobCoeff (fun i => a (t i)) m = (Equiv.Perm.sign t : ℤ) * frobCoeff a m := by
  induction m generalizing a with
  | nil =>
    simp only [frobCoeff, vandermondeCoeff, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun s => ?_
    have e : (∀ i, a (t i) = staircase l (s (t i))) ↔ ∀ i, a i = staircase l (s i) :=
      (t.surjective.forall (p := fun i => a i = staircase l (s i))).symm
    simp [e, mul_comm]
  | cons r m ih =>
    simp only [frobCoeff, Finset.mul_sum]
    refine Fintype.sum_equiv t _ _ fun i => ?_
    have e : shiftAt (fun k => a (t k)) i r = fun k => shiftAt a (t i) r (t k) := by
      ext k
      simp [shiftAt]
    rw [e, ih, mul_ite, mul_zero]

lemma vanish (m : List ℕ) (i j : Fin l) (h : i ≠ j) (e : a i = a j) :
    frobCoeff a m = 0 := by
  have E : (fun k => a (Equiv.swap i j k)) = a := by
    ext k
    by_cases hi : k = i
    · simp [hi, e]
    by_cases hj : k = j
    · simp [hj, e]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have H := alt a m (Equiv.swap i j)
  rw [E, Equiv.Perm.sign_swap h] at H
  simp at H
  omega

lemma perm {m n : List ℕ} (h : m.Perm n) : frobCoeff a m = frobCoeff a n := by
  induction h generalizing a with
  | nil => rfl
  | cons r h ih => simp only [frobCoeff, ih]
  | trans _ _ ih jh => rw [ih, jh]
  | swap x y m =>
    simp only [frobCoeff, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : shiftAt (shiftAt a j y) i x = shiftAt (shiftAt a i x) j y := by
      ext k
      unfold shiftAt
      split_ifs <;> subst_vars <;> simp_all [Nat.sub_sub, add_comm]
    rw [e]
    by_cases hij : i = j
    · subst j
      simp only [shiftAt, if_true]
      split_ifs <;> first | rfl | omega
    simp only [shiftAt, if_neg hij, if_neg (Ne.symm hij)]
    split_ifs <;> rfl

lemma degree (m : List ℕ) (h : ∑ i, a i ≠ (∑ i, staircase l i) + m.sum) :
    frobCoeff a m = 0 := by
  induction m generalizing a with
  | nil =>
    rw [frobCoeff, vandermondeCoeff]
    apply Finset.sum_eq_zero
    intro s _
    split
    · next e => exact (h (by simp only [e, List.sum_nil, add_zero]; exact Equiv.sum_comp s _)).elim
    · rfl
  | cons r m ih =>
    rw [frobCoeff]
    apply Finset.sum_eq_zero
    intro i _
    split
    · next hi =>
        apply ih
        have E : (∑ k, shiftAt a i r k) + r = ∑ k, a k := by
          rw [← Finset.sum_ite_eq' Finset.univ i (fun _ => r) |>.trans (if_pos (Finset.mem_univ i)),
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          by_cases e : k = i
          · simp [shiftAt, e, Nat.sub_add_cancel hi]
          simp [shiftAt, e]
        rw [List.sum_cons] at h
        omega
    · rfl

lemma base : frobCoeff (betaSeq a) [] = if ∀ i, a i = 0 then 1 else 0 := by
  split
  · next h =>
      rw [frobCoeff, vandermondeCoeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin l))]
      · simp [betaSeq, h]
      · intro s _ hs
        apply if_neg
        intro e
        apply hs
        ext i
        specialize e i
        simp [betaSeq, h, staircase] at e
        change (s i).val = i.val
        omega
      · simp
  · next h =>
      apply degree
      simp [betaSeq, Finset.sum_add_distrib, Finset.sum_eq_zero_iff, h]

def slide (i j : Fin l) (v : ℕ) (k : Fin l) :=
  if h : i ≤ k ∧ k < j then a ⟨k.val+1, by omega⟩ else if k = j then v else a k

lemma slideSign (i j : Fin l) (r : ℕ) (m : List ℕ) (h : i ≤ j) :
    frobCoeff (shiftAt a i r) m =
      (-1 : ℤ) ^ (j.val-i.val) * frobCoeff (slide a i j (a i-r)) m := by
  by_cases e : i = j
  · subst j
    simp
    congr 1
    funext k
    unfold shiftAt slide
    split_ifs <;> first | subst_vars; rfl | omega
  let p : Fin l := ⟨j.val-1, by omega⟩
  have ep : p.val = j.val-1 := rfl
  have E : slide a i p (a i-r) = fun k => slide a i j (a i-r) (Equiv.swap p j k) := by
    funext k
    by_cases ek : k = p
    · subst k
      simp [slide, Equiv.swap_apply_left]
    by_cases ej : k = j
    · subst k
      rw [Equiv.swap_apply_right]
      unfold slide
      rw [dif_neg (by omega), if_neg ek, dif_pos (by omega)]
      congr 1
      ext
      simp
      omega
    rw [Equiv.swap_apply_of_ne_of_ne ek ej]
    unfold slide
    split_ifs <;> first | rfl | omega
  rw [slideSign i p r m (by omega), E, alt, Equiv.Perm.sign_swap (by omega),
    show j.val-i.val = p.val-i.val+1 by omega, pow_succ, mul_assoc]
  simp
termination_by j.val

lemma decreasing (ha : IsPartition a) : StrictAnti (betaSeq a) := by
  intro i j h
  have := ha i j h.le
  unfold betaSeq staircase
  omega

lemma sortedSlide (ha : IsPartition a) {i j : Fin l} {r : ℕ} (H : isRimHook a r i j) :
    StrictAnti (slide (betaSeq a) i j (betaSeq a i-r)) := by
  obtain ⟨h, _, left, right⟩ := H
  have d : ∀ u v : Fin l, u < v → betaSeq a v < betaSeq a u := fun _ _ h => decreasing a ha h
  intro x y xy
  unfold slide
  split_ifs with hy ey hx ex
  all_goals first | omega | (apply d; simp only [Fin.lt_def]; omega) | (apply left <;> simp only [Fin.lt_def, Fin.le_def] <;> omega) | (apply right; omega) | (apply lt_of_le_of_lt (Nat.sub_le _ _); apply d; omega)

lemma floorBound (d : StrictAnti a) (k : Fin l) : staircase l k ≤ a k := by
  by_cases h : k.val+1 < l
  · let t : Fin l := ⟨k.val+1,h⟩
    have e : t.val = k.val+1 := rfl
    have := floorBound d t
    have := d (show k < t by omega)
    unfold staircase at *
    omega
  unfold staircase
  omega
termination_by l-k.val

lemma partitionOf (d : StrictAnti (betaSeq a)) : IsPartition a := by
  intro i j h
  cases l
  · exact Fin.elim0 i
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_bot_iff.mp h
    subst i
    exact le_rfl
  | succ k ih =>
    by_cases e : i = k.succ
    · subst i; exact le_rfl
    apply le_trans _ (ih (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at h e ⊢; omega))
    have D := d (Fin.castSucc_lt_succ (i := k))
    simp only [betaSeq, staircase, Fin.val_succ, Fin.val_castSucc] at D
    omega

lemma hookBeta (ha : IsPartition a) {i j : Fin l} {r : ℕ} (H : isRimHook a r i j) :
    betaSeq (removeRimHook a r i j) = slide (betaSeq a) i j (betaSeq a i-r) := by
  funext k
  have B := floorBound _ (sortedSlide a ha H) k
  unfold slide at B ⊢
  unfold betaSeq removeRimHook
  split_ifs at B ⊢ <;> subst_vars <;> simp only [betaSeq, staircase] at * <;> omega

lemma uniqueEnd {i j k : Fin l} {r : ℕ} (H : isRimHook a r i j) (K : isRimHook a r i k) :
    j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (lt_asymm (H.2.2.2 k h) (K.2.2.1 k (H.1.trans_lt h) le_rfl)).elim
  · exact h
  exact (lt_asymm (K.2.2.2 j h) (H.2.2.1 j (K.1.trans_lt h) le_rfl)).elim

lemma existsEnd (ha : IsPartition a) (i : Fin l) (r : ℕ) (hr : r ≤ betaSeq a i)
    (ne : ∀ k, i < k → betaSeq a i-r ≠ betaSeq a k) :
    ∃ j, isRimHook a r i j := by
  let s := Finset.univ.filter fun k => k = i ∨ betaSeq a i-r < betaSeq a k
  have hi : i ∈ s := by simp [s]
  let j := s.max' ⟨i,hi⟩
  have hij : i ≤ j := Finset.le_max' s i hi
  refine ⟨j,hij,hr,?_,?_⟩
  · intro k ik kj
    have hj : j ∈ s := Finset.max'_mem _ _
    rcases (Finset.mem_filter.mp hj).2 with e|e
    · omega
    exact e.trans_le ((decreasing a ha).antitone kj)
  intro k jk
  by_contra! h
  have hk : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr
    (lt_of_le_of_ne h (ne k (hij.trans_lt jk)))⟩
  exact jk.not_ge (Finset.le_max' s k hk)

lemma equivalent (m : List ℕ) (ha : IsPartition a) : frobCoeff (betaSeq a) m = mnChar a m := by
  induction m generalizing a with
  | nil => rw [base, mnChar]
  | cons r m ih =>
    rw [frobCoeff, mnChar]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases H : ∃ j, isRimHook a r i j
    · obtain ⟨j,h⟩ := H
      rw [Finset.sum_eq_single j, if_pos h, if_pos h.2.1, slideSign _ i j r m h.1,
        ← hookBeta a ha h, ih]
      · apply partitionOf
        rw [hookBeta a ha h]
        exact sortedSlide a ha h
      · intro k _ hk
        exact if_neg fun e => hk (uniqueEnd a e h)
      · simp
    push Not at H
    simp only [if_neg (H _), Finset.sum_const_zero]
    split
    · next hr =>
        have E : ¬ ∀ k, i < k → betaSeq a i-r ≠ betaSeq a k :=
          fun e => (not_exists.mpr H) (existsEnd a ha i r hr e)
        push Not at E
        obtain ⟨k,hk,e⟩ := E
        exact vanish _ m i k hk.ne (by simp [shiftAt, hk.ne', e])
    · rfl

lemma single {i j : Fin l} {r : ℕ} (m : List ℕ) (H : isRimHook a r i j)
    (U : ∀ x y, isRimHook a r x y → x = i) :
    mnChar a (r :: m) = (-1 : ℤ)^(j.val-i.val) * mnChar (removeRimHook a r i j) m := by
  rw [mnChar, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j, if_pos H]
    · intro k _ hk
      exact if_neg fun e => hk (uniqueEnd a e H)
    · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => if_neg fun e => hx (U x y e)
  · simp

lemma bounds {i j : Fin l} {r : ℕ} (hr : 0 < r) (H : isRimHook a r i j) :
    staircase l j ≤ betaSeq a i-r ∧ betaSeq a i-r < betaSeq a j ∧
    (∀ h : j.val+1 < l, betaSeq a ⟨j.val+1,h⟩ < betaSeq a i-r) := by
  have E : ∀ h : j.val+1 < l, betaSeq a ⟨j.val+1,h⟩ < betaSeq a i-r :=
    fun h => H.2.2.2 _ (by simp [Fin.lt_def])
  refine ⟨?_,?_,E⟩
  · by_cases h : j.val+1 < l
    · specialize E h
      have ev : (⟨j.val+1,h⟩ : Fin l).val = j.val+1 := rfl
      unfold betaSeq staircase at *
      omega
    unfold staircase
    omega
  rcases H.1.eq_or_lt with e|e
  · subst j
    have := H.2.1
    omega
  exact H.2.2.1 j e le_rfl

lemma row (hl : 0 < l) (m : List ℕ) (hp : ∀ r ∈ m, 0 < r) :
    mnChar (rowPart l m.sum) m = 1 := by
  induction m with
  | nil => simp [mnChar, rowPart]
  | cons r m ih =>
    have hr := hp r (by simp)
    let z : Fin l := ⟨0,hl⟩
    have ez : z.val = 0 := rfl
    rw [List.sum_cons]
    have H : isRimHook (rowPart l (r+m.sum)) r z z := by
      refine ⟨le_rfl, ?_, ?_, ?_⟩
      · simp [betaSeq, rowPart, ez]; omega
      · intros; omega
      intro k hk
      unfold betaSeq rowPart staircase
      split_ifs <;> omega
    have R : removeRimHook (rowPart l (r+m.sum)) r z z = rowPart l m.sum := by
      funext k
      unfold removeRimHook betaSeq rowPart staircase
      split_ifs <;> omega
    rw [single _ m H, R, ih (fun x hx => hp x (by simp [hx]))]
    · simp
    intro x y h
    obtain ⟨b,c,_⟩ := bounds _ hr h
    have := h.1
    unfold betaSeq rowPart staircase at b c
    split_ifs at b c <;> omega

lemma col (m : List ℕ) (hl : m.sum ≤ l) (hp : ∀ r ∈ m, 0 < r) :
    mnChar (colPart l m.sum) m = (m.map (fun r => (-1 : ℤ)^(r-1))).prod := by
  induction m with
  | nil => simp [mnChar, colPart]
  | cons r m ih =>
    have hr := hp r (by simp)
    rw [List.sum_cons] at hl ⊢
    let i : Fin l := ⟨m.sum, by omega⟩
    let j : Fin l := ⟨r+m.sum-1, by omega⟩
    have ei : i.val = m.sum := rfl
    have ej : j.val = r+m.sum-1 := rfl
    have H : isRimHook (colPart l (r+m.sum)) r i j := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · unfold betaSeq colPart staircase
        split_ifs <;> omega
      · intro k hk kj
        unfold betaSeq colPart staircase
        split_ifs <;> omega
      intro k hk
      unfold betaSeq colPart staircase
      split_ifs <;> omega
    have R : removeRimHook (colPart l (r+m.sum)) r i j = colPart l m.sum := by
      funext k
      unfold removeRimHook betaSeq colPart staircase
      split_ifs <;> omega
    rw [single _ m H, R, ih (by omega) (fun x hx => hp x (by simp [hx])),
      show j.val-i.val = r-1 by omega, List.map_cons, List.prod_cons]
    intro x y h
    obtain ⟨b,c,d⟩ := bounds _ hr h
    have xy := h.1
    have rx := h.2.1
    have Y : y.val+1 ≥ r+m.sum := by
      by_contra! f
      specialize d (by omega)
      simp only [betaSeq, colPart, staircase] at c d
      split_ifs at c d <;> omega
    unfold betaSeq colPart staircase at b c rx
    split_ifs at b c rx <;> omega

end OMA.Aux_mo_365570

open OMA.Aux_mo_365570

theorem OMA.solution : type_of% @OMA.S_mo_365570.main := by
  refine ⟨fun a m => ⟨alt a m, vanish a m⟩, fun a m _ => ⟨perm a, degree a m⟩,
    fun a m => equivalent a m, ?_, ?_⟩
  · intro l n m hl hp e
    subst n
    exact row hl m hp
  intro l n m hl hp e
  subst n
  exact col m hl hp
