import OMAStatements.S_mo_437300
import Mathlib

-- Problem: mo-437300
-- Upstream: https://mathoverflow.net/questions/437300
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_437300
namespace OMA.Aux_mo_437300

lemma fs {n : ℕ} (f : Fin n → ℤ) : finIntSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih => rw [finIntSum, ih, Fin.sum_univ_castSucc]; rfl

lemma single {n : ℕ} (m : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    divAn n m (singletonSubset n i) = m i := by
  simp [divAn, singletonSubset, fs]

lemma proj {n : ℕ} (a : (Fin (n+1) → Bool) → ℤ) (m : Fin (n+1) → ℤ)
    (hm : IsRootLattice n m) (ha : ∀ i : Fin n, m i.castSucc = a (singletonSubset n i.castSucc))
    (S : Fin (n+1) → Bool) : picProjAn n a S = a S - divAn n m S := by
  change finIntSum (fun i : Fin n => m i.castSucc) + m (Fin.last n) = 0 at hm
  simp only [ha] at hm
  unfold picProjAn divAn
  have e (f : Fin (n+1) → ℤ) : finIntSum f = finIntSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl
  rw [e]
  simp only [ha]
  change _ - finIntSum (fun i : Fin n => if S i.castSucc then a (singletonSubset n i.castSucc) else 0) + (if S (Fin.last n) then finIntSum (fun i : Fin n => a (singletonSubset n i.castSucc)) else 0) = _
  split <;> omega

open scoped Classical
lemma sect {n : ℕ} (b : (Fin (n+1) → Bool) → ℤ) (S : Fin (n+1) → Bool) :
    picSectAn n b S = if _ : IsDroppedSingleton n S then 0 else b S := by
  classical
  unfold picSectAn
  have e : IsDroppedSingleton n S ↔ ∃ i : Fin n, ∀ j : Fin (n+1), S j = decide (j.val = i.val) := by
    simp [IsDroppedSingleton, singletonSubset, funext_iff, Fin.ext_iff]
  simp [e]

lemma bits {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) :
    bitSubset n x = bitSubset n y ↔ x = y := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, by rintro rfl; rfl⟩
  by_cases hi : i < n
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    exact congrFun h ⟨i,hi⟩
  · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le le), Nat.testBit_lt_two_pow (hy.trans_le le)]

lemma masks (n x : ℕ) (hx : x < 2^(n+1)) :
    IsPicBasisRay n (bitSubset (n+1) x) ↔
    x ≠ 0 ∧ x ≠ 2^(n+1)-1 ∧ ∀ i : Fin n, x ≠ 2^i.val := by
  have p : 0 < 2^(n+1) := by positivity
  have z : bitSubset (n+1) 0 = fun _ => false := by ext; simp [bitSubset]
  have u : bitSubset (n+1) (2^(n+1)-1) = fun _ => true := by
    funext j
    simp [bitSubset, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one, j.isLt]
  have s (i : Fin n) : bitSubset (n+1) (2^i.val) = singletonSubset n i.castSucc := by
    funext j
    unfold bitSubset
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow]
    simp [ 
      singletonSubset, Fin.ext_iff, eq_comm]
  have t (i : Fin n) : 2^i.val < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [Ne, ← bits hx p, ← bits hx (show 2^(n+1)-1 < 2^(n+1) by omega),
    ← fun i : Fin n => bits hx (t i), z, u, s]
  simp [IsPicBasisRay, IsRay, IsDroppedSingleton, funext_iff, and_assoc]
  intros; rfl

lemma rank (n : ℕ) (hn : 1 ≤ n) : picRankCount n = 2^(n+1)-n-2 := by
  let P := (Finset.univ : Finset (Fin n)).image fun i => 2^i.val
  have lt (i : Fin n) : 2^i.val < 2^(n+1)-1 := by
    have a : 2^i.val < 2^n := Nat.pow_lt_pow_right (by decide) i.isLt
    rw [pow_succ]; omega
  have pos : 1 < 2^(n+1) := one_lt_pow₀ (by decide) (by omega)
  have hc : P.card = n := by
    rw [show P = _ from rfl, Finset.card_image_of_injective]
    · simp
    · intro i j h
      exact Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h)
  have h0 : 0 ∉ P := by simp [P]
  have ht : 2^(n+1)-1 ∉ P := by
    simp only [P, Finset.mem_image]
    rintro ⟨i, _, e⟩
    exact (lt i).ne e
  let B := insert 0 (insert (2^(n+1)-1) P)
  have sub : B ⊆ Finset.range (2^(n+1)) := by
    intro x h
    simp only [B, P, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at *
    rcases h with rfl | rfl | ⟨i,_,rfl⟩
    · omega
    · omega
    · specialize lt i; omega
  unfold picRankCount
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
  trans (Finset.range (2^(n+1)) \ B).card
  · congr 1
    ext x
    simp [B, P]
    grind
  · rw [Finset.card_sdiff_of_subset sub, Finset.card_range]
    unfold B
    rw [Finset.card_insert_of_notMem (by simp [h0, show 0 ≠ 2^(n+1)-1 by omega]),
      Finset.card_insert_of_notMem ht, hc]
    omega

lemma inter (a b : Fin 6 → ℤ) : interA2 a b =
    0 + a 0 * (b 5 + b 1 - b 0) + a 1 * (b 0 + b 2 - b 1) + a 2 * (b 1 + b 3 - b 2) + a 3 * (b 2 + b 4 - b 3) + a 4 * (b 3 + b 5 - b 4) + a 5 * (b 4 + b 0 - b 5) := rfl

lemma dv (m : ℤ × ℤ) : divA2 m = ![m.1, m.1+m.2, m.2, -m.1, -m.1-m.2, -m.2] := by
  funext i
  fin_cases i <;> norm_num [divA2, rayA2]; ring

lemma twice (x : ℤ) : 2 * (x * (x-1) / 2) = x * (x-1) := by
  apply Int.mul_ediv_cancel'
  rcases Int.even_or_odd x with h | h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · obtain ⟨k,hk⟩ := h
    exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _

lemma rr (a : Fin 6 → ℤ) : 2 * chiA2 a = 2 + interA2 a (divAdd a antiCanonA2) := by
  have e : chiA2 a = 1 + (0 + a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 0) -
      (0 + a 0 * (a 0-1) / 2 + a 1 * (a 1-1) / 2 + a 2 * (a 2-1) / 2 + a 3 * (a 3-1) / 2 + a 4 * (a 4-1) / 2 + a 5 * (a 5-1) / 2) := rfl
  rw [e, inter]
  simp only [divAdd, antiCanonA2, mul_sub (2 : ℤ), mul_add (2 : ℤ), twice]
  ring

def tri (x : ℤ) := max x 0 * (max x 0 + 1)

lemma step (x : ℤ) : tri x = tri (x-1) + 2 * max x 0 := by
  unfold tri
  by_cases h : x ≤ 0
  · rw [max_eq_right h, max_eq_right (by omega : x-1 ≤ 0)]
    ring
  · rw [max_eq_left (by omega : 0 ≤ x), max_eq_left (by omega : 0 ≤ x-1)]
    ring

lemma slices (f : ℕ → ℤ) (l b h : ℤ) (n : ℕ)
    (hf : ∀ i : ℕ, i < n → f i = h - max (l-i) 0 - max ((i : ℤ)-b) 0) :
    2 * natIntSum n f = 2*n*h - tri l + tri (l-n) - tri ((n : ℤ)-1-b) + tri (-1-b) := by
  induction n with
  | zero => simp [natIntSum]
  | succ n ih =>
    rw [natIntSum, mul_add, ih (fun i hi => hf i (by omega)), hf n (by omega)]
    push_cast
    rw [show l - (n+1 : ℤ) = l-n-1 by ring, show (n : ℤ)+1-1-b = n-b by ring]
    rw [show (n : ℤ)-1-b = n-b-1 by ring]
    linear_combination step (l-n) + step (n-b)

lemma count (a : Fin 6 → ℤ) (ha : IsNefA2 a) : polytopeLatticeCount a = chiA2 a := by
  have h0 : a 0 ≤ a 5 + a 1 := ha 0
  have h1 : a 1 ≤ a 0 + a 2 := ha 1
  have h2 : a 2 ≤ a 1 + a 3 := ha 2
  have h3 : a 3 ≤ a 2 + a 4 := ha 3
  have h4 : a 4 ≤ a 3 + a 5 := ha 4
  have h5 : a 5 ≤ a 4 + a 0 := ha 5
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [rr, inter]
  unfold polytopeLatticeCount
  change 2 * natIntSum (a 3 - -a 0 + 1).toNat _ = _
  rw [slices _ (a 0 + a 2 - a 1) (a 4 + a 0 - a 5) (a 2 + a 5 + 1)]
  · rw [Int.toNat_of_nonneg (by omega)]
    unfold tri
    rw [max_eq_left (by omega : 0 ≤ a 0 + a 2 - a 1),
      max_eq_right (by omega : a 0 + a 2 - a 1 - (a 3 - -a 0 + 1) ≤ 0),
      max_eq_left (by omega : 0 ≤ a 3 - -a 0 + 1 - 1 - (a 4 + a 0 - a 5)),
      max_eq_right (by omega : -1 - (a 4 + a 0 - a 5) ≤ 0)]
    simp only [divAdd, antiCanonA2]
    ring
  · intro i hi
    change (if max (-a 2) (-a 1 - (-a 0 + i)) ≤ min (a 5) (a 4 - (-a 0 + i)) then
      min (a 5) (a 4 - (-a 0 + i)) - max (-a 2) (-a 1 - (-a 0 + i)) + 1 else 0) = _
    split <;> omega

end OMA.Aux_mo_437300

open OMA.Aux_mo_437300

theorem OMA.solution : type_of% @OMA.S_mo_437300.main := by
  refine ⟨?_, ?_, rr, ?_, ?_, count, by decide⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, rank n hn, masks n⟩
    · intro m hm S
      rw [proj _ m hm (fun i => (single m i.castSucc).symm), sub_self]
    · intro a ha
      let g := fun i : Fin n => a (singletonSubset n i.castSucc)
      let m : Fin (n+1) → ℤ := Fin.lastCases (-finIntSum g) g
      have e (i : Fin n) : m i.castSucc = a (singletonSubset n i.castSucc) := by
        simp [m, g]
      have hm : IsRootLattice n m := by
        change finIntSum (fun i : Fin n => m i.castSucc) + m (Fin.last n) = 0
        simp [m]
      refine ⟨m, hm, fun S hS => ?_⟩
      by_cases d : IsDroppedSingleton n S
      · obtain ⟨i,rfl⟩ := d
        rw [single]
        exact (e i).symm
      · exact sub_eq_zero.mp ((proj a m hm e S).symm.trans (ha S ⟨hS,d⟩))
    · intro b S hS
      have e (i : Fin n) : (fun _ : Fin (n+1) => (0 : ℤ)) i.castSucc =
          picSectAn n b (singletonSubset n i.castSucc) := by
        rw [sect, dif_pos (show IsDroppedSingleton n (singletonSubset n i.castSucc) from ⟨i,rfl⟩)]
      rw [proj _ (fun _ : Fin (n+1) => (0 : ℤ)) (by simp [IsRootLattice, fs]) e, sect, dif_neg hS.2]
      simp [divAn, fs]
  · refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide,
      ⟨(-2,1), by decide⟩, by decide⟩
    intro m b
    rw [inter, inter, dv]
    constructor <;> simp only [Matrix.cons_val] <;> ring
  · intro a m
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [rr, rr, inter, inter, dv]
    simp only [divAdd, antiCanonA2, Matrix.cons_val]
    ring
  · intro a
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [rr, rr, inter, inter]
    simp only [divSub, canonA2, divAdd, antiCanonA2]
    ring
