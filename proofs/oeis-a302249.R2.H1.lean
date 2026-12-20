import OMAReductions.R_oeis_a302249_R2
import Mathlib

-- Step oeis-a302249.R2.H1: hypothesis H1 of reduction oeis-a302249.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a302249


namespace OMA.AuxStep
open OMA.S_oeis_a302249 Finset

def normSq (p : ℕ × ℕ) := p.1 ^ 2 + p.2 ^ 2
def box (n : ℕ) := Icc 1 n ×ˢ range (n+1)
def divs (n : ℕ) := (box n).filter fun p =>
  normSq p ∣ n*p.1 ∧ normSq p ∣ n*p.2

def partner (n : ℕ) (p : ℕ × ℕ) := (n*p.1 / normSq p, n*p.2 / normSq p)

theorem paired {n : ℕ} {p : ℕ × ℕ} (h : p ∈ divs n) :
    partner n p ∈ divs n ∧ partner n (partner n p) = p ∧
    normSq p * normSq (partner n p) = n^2 := by
  simp only [divs, box, mem_filter, mem_product, mem_Icc, mem_range] at h
  obtain ⟨⟨⟨hx, hxn⟩, _⟩, ha, hb⟩ := h
  have hn : 0 < n := hx.trans hxn
  have hd : 0 < normSq p := by unfold normSq; positivity
  let q := partner n p
  have a : normSq p * q.1 = n*p.1 := Nat.mul_div_cancel' ha
  have b : normSq p * q.2 = n*p.2 := Nat.mul_div_cancel' hb
  have c : normSq p * normSq q = n^2 := by
    apply mul_left_cancel₀ hd.ne'
    calc
      _ = (normSq p * q.1)^2 + (normSq p * q.2)^2 := by unfold normSq; ring
      _ = _ := by rw [a,b]; unfold normSq; ring
  have hq : 0 < q.1 := Nat.pos_of_mul_pos_left (a.symm ▸ (show 0 < n*p.1 by positivity))
  have he : 0 < normSq q := by unfold normSq; positivity
  have u : n*q.1 = normSq q*p.1 := by
    apply mul_left_cancel₀ hd.ne'
    rw [← mul_assoc, mul_comm (normSq p) n, mul_assoc, a, ← mul_assoc, ← mul_assoc, c, sq]
  have v : n*q.2 = normSq q*p.2 := by
    apply mul_left_cancel₀ hd.ne'
    rw [← mul_assoc, mul_comm (normSq p) n, mul_assoc, b, ← mul_assoc, ← mul_assoc, c, sq]
  refine ⟨?_, ?_, c⟩
  · change q ∈ divs n
    have le : normSq q ≤ n^2 := c ▸ Nat.le_mul_of_pos_left _ hd
    unfold normSq at le
    simp only [divs, box, mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨⟨hq, by nlinarith⟩, by nlinarith⟩, ⟨_,u⟩, ⟨_,v⟩⟩
  · change partner n q = p
    simp [partner, u, v, Nat.mul_div_cancel_left _ he]

theorem counts (n : ℕ) :
    gdiv n = ((divs n).filter fun p => normSq p ≤ n).card +
      ((divs n).filter fun p => normSq p < n).card := by
  have e : ((divs n).filter fun p => ¬ normSq p ≤ n).card =
      ((divs n).filter fun p => normSq p < n).card := by
    refine card_nbij' (partner n) (partner n) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h,lt⟩ := mem_filter.mp hp
      obtain ⟨m,_,c⟩ := paired h
      have hn : 0 < n := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1).1.trans
        (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1).2
      exact mem_filter.mpr ⟨m, by by_contra! hh; nlinarith⟩
    · intro p hp
      obtain ⟨h,lt⟩ := mem_filter.mp hp
      obtain ⟨m,_,c⟩ := paired h
      exact mem_filter.mpr ⟨m, by intro hh; nlinarith⟩
    · exact fun _ hp => (paired (mem_filter.mp hp).1).2.1
    · exact fun _ hp => (paired (mem_filter.mp hp).1).2.1
  rw [← e, card_filter_add_card_filter_not]
  rfl
def tally (f : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => tally f k + f k
def small (n t : ℕ) := tally (fun i => tally (fun y =>
  let x := i+1
  let d := x*x+y*y
  if d < t ∧ n*x % d = 0 ∧ n*y % d = 0 then 1 else 0)
  (min n 14 + 1)) (min n 14)

def fast (n : ℕ) := small n (n+1) + small n n

def scan : ℕ → ℕ × ℕ
| 0 => (0,0)
| k+1 => let r := scan k
         let v := fast k
         if r.1 < v then (v,r.2+1) else r

theorem tally_sum (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

theorem small_eq (n t : ℕ) (ht : t ≤ 201) :
    small n t = ((divs n).filter fun p => normSq p < t).card := by
  have e : ((divs n).filter fun p => normSq p < t) =
      (box (min n 14)).filter fun p => normSq p < t ∧
        normSq p ∣ n*p.1 ∧ normSq p ∣ n*p.2 := by
    apply Finset.ext
    intro p
    simp only [divs, box, mem_filter, mem_product, mem_Icc, mem_range]
    unfold normSq
    constructor
    · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,l⟩
      have x : p.1 ≤ 14 := by by_contra! h; nlinarith
      have y : p.2 ≤ 14 := by by_contra! h; nlinarith
      exact ⟨⟨⟨a,by omega⟩,by omega⟩,l,d⟩
    · rintro ⟨⟨⟨a,b⟩,c⟩,l,d⟩
      exact ⟨⟨⟨⟨a,by omega⟩,by omega⟩,d⟩,l⟩
  have eq : Icc 1 (min n 14) = Ico 1 (min n 14 + 1) := by
    ext; simp
  rw [e, box, card_filter, sum_product, eq, sum_Ico_eq_sum_range]
  simp only [small, tally_sum, Nat.add_sub_cancel, pow_two, Nat.dvd_iff_mod_eq_zero,
    Nat.add_comm 1, normSq]

theorem fast_eq (n : ℕ) (hn : n ≤ 200) : fast n = gdiv n := by
  rw [counts, fast, small_eq n _ (by omega), small_eq n _ (by omega)]
  simp only [Nat.lt_succ_iff]

theorem pos {n : ℕ} (hn : 0 < n) : 0 < gdiv n := by
  apply card_pos.mpr
  exact ⟨(1,0), by simp; exact hn⟩

theorem bound (n t : ℕ) (ht : 0 < t) (hn : n ≤ 201) :
    (scan n).1 < t ↔ ∀ i, i < n → gdiv i < t := by
  induction n with
  | zero => simp [scan, ht]
  | succ n ih =>
    rw [scan]
    rw [fast_eq n (by omega), Nat.forall_lt_succ_right, ← ih (by omega)]
    split <;> omega

theorem record (n : ℕ) (hle : n ≤ 200) : IsRec n ↔ (scan n).1 < fast n := by
  rw [fast_eq n hle]
  by_cases hn : n = 0
  · subst n
    simp [IsRec, scan, gdiv]
  rw [bound n _ (pos (by omega)) (by omega)]
  constructor
  · intro h i hi
    by_cases hz : i = 0
    · subst i
      simpa [gdiv] using (pos (n := n) (by omega))
    exact h.2 i (by omega) hi
  · exact fun h => ⟨by omega, fun i _ hi => h i hi⟩

theorem count_eq [DecidablePred IsRec] (n : ℕ) (hn : n ≤ 201) : Nat.count IsRec n = (scan n).2 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [Nat.count_succ, ih (by omega), scan]

    have e := record n (by omega)
    split_ifs <;> simp_all

theorem computed : scan 200 = (60,13) := by decide +kernel
theorem lastVal : fast 200 = 63 := by decide +kernel

end OMA.AuxStep

open OMA.AuxStep OMA.S_oeis_a302249

theorem OMA.solution : OMA.R_oeis_a302249_R2.H1 := by
  classical
  have hc : Nat.count IsRec 200 = 13 := by
    rw [count_eq _ (by decide), computed]
  have hr : IsRec 200 := by
    rw [record _ (by decide), computed, lastVal]
    decide
  have hn : Nat.nth IsRec 13 = 200 := hc ▸ Nat.nth_count hr
  have hv : gdiv 200 = 63 := (fast_eq 200 (by decide)).symm.trans lastVal
  constructor
  · change gdiv (Nat.nth IsRec 13) = 63
    rw [hn, hv]
  intro n h1 h2 _
  change gdiv (Nat.nth IsRec (n-1)) ≤ 63
  by_cases h : n-1 = 13
  · rw [h, hn, hv]
  have lt : Nat.nth IsRec (n-1) < 200 := Nat.nth_lt_of_lt_count (by omega)
  have e := (bound 200 63 (by decide) (by decide)).mp
    (by rw [computed]; decide) _ lt
  exact e.le
