import OMAStatements.S_mo_462382
import Mathlib

-- Problem: mo-462382
-- Upstream: https://mathoverflow.net/questions/462382
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_462382
open OMA.S_mo_462382

variable {n N : ℕ} {F : CompleteFan n} {p : PLFunction F}

lemma fs (f : Fin n → ℚ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

lemma lower (f : Fin (N+1) → ℚ) (a : ℚ) :
    a ≤ finMin f ↔ ∀ k, a ≤ f k := by
  induction N with
  | zero => simp [finMin]
  | succ N ih =>
    rw [finMin, le_min_iff, ih]
    exact ⟨fun h k => Fin.lastCases h.2 h.1 k,
      fun h => ⟨fun i => h i.castSucc, h _⟩⟩

lemma atMin (f : Fin (N+1) → ℚ) (k : Fin (N+1)) : finMin f ≤ f k :=
  (lower f _).mp le_rfl k

lemma flat (a : ℚ) : finMin (N := N) (fun _ => a) = a :=
  le_antisymm (atMin _ 0) ((lower _ _).mpr fun _ => le_rfl)

lemma bd (p : PLFunction F) (s : F.ConeIdx) (J : Fin n → Fin (N+1))
    (u : Fin n → Fin (N+1) → ℚ) :
    borelDot (fun i k => (borelSlope N p s J i k : ℚ)) u =
      dot (fun i => (p.slope s i : ℚ)) (fun i => -u i (J i)) := by
  simp [borelDot, dot, fs, borelSlope, ite_mul]

lemma base (h : IsBorelStrictlyConvex N p) : IsStrictlyConvex p := by
  intro s v
  have proj : borelFiberProj (N := N) (fun i _ => -v i) = v := by
    funext i; simp [borelFiberProj, flat]
  simpa [bd, borelVal, borelInCone, proj, flat] using
    h s (fun _ => 0) (fun i _ => -v i)

lemma positive (hn : 1 ≤ N) (h : IsBorelStrictlyConvex N p) :
    AllSlopesPositive p := by
  intro s i
  let u : Fin n → Fin (N+1) → ℚ := fun j k => if j = i ∧ k = 0 then 1 else 0
  have hm (j : Fin n) : finMin (u j) = 0 := by
    refine le_antisymm ?_ ((lower _ _).mpr fun k => by unfold u; split <;> norm_num)
    have ne : (⟨1, by omega⟩ : Fin (N+1)) ≠ 0 := by intro e; have := congrArg Fin.val e; contradiction
    exact (atMin (u j) ⟨1, by omega⟩).trans (by simp [u, ne])
  have t := h s (fun _ => 0) u
  rw [bd, borelVal, show borelFiberProj u = (fun _ => 0) by
    funext j; simp [borelFiberProj, hm], p.linear_on_cone s _ (F.zero_mem s)] at t
  have lt := lt_of_le_of_ne t.1 (fun e => by
    have q := (t.2.mp e.symm).2 i
    rw [hm] at q
    simp [u] at q)
  simp [dot, fs, u, mul_ite] at lt
  exact lt

lemma inc {m v w : Fin n → ℚ} (hm : ∀ i, 0 < m i) (hw : ∀ i, v i ≤ w i)
    (ht : ∃ i, v i < w i) : dot m v < dot m w := by
  simp only [dot, fs]
  obtain ⟨i, hi⟩ := ht
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hw j) (hm j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hm i)⟩

lemma liftPL (h : IsStrictlyConvex p) (hp : 1 ≤ N → AllSlopesPositive p) :
    IsBorelStrictlyConvex N p := by
  intro s J u
  rw [bd, borelVal, borelInCone]
  by_cases e : ∀ i, u i (J i) = finMin (u i)
  · have eq : (fun i => -u i (J i)) = borelFiberProj u :=
      funext fun i => congrArg Neg.neg (e i)
    rw [eq, and_iff_left e]
    exact h s _
  · have hn : 1 ≤ N := by
      cases N with
      | zero => exact False.elim (e fun i => congrArg (u i) (by omega : J i = 0))
      | succ => omega
    have lt : dot (fun i => (p.slope s i : ℚ)) (fun i => -u i (J i)) <
        p.val (borelFiberProj u) := by
      refine lt_of_lt_of_le (inc ?_ ?_ ?_) (h s _).1
      · intro i; exact_mod_cast hp hn s i
      · intro i; exact neg_le_neg (atMin _ _)
      · push Not at e
        obtain ⟨i, hi⟩ := e
        exact ⟨i, neg_lt_neg (lt_of_le_of_ne (atMin _ _) (Ne.symm hi))⟩
    exact ⟨lt.le, ⟨fun q => (lt.ne' q).elim, fun q => (e q.2).elim⟩⟩

lemma criterion (p : PLFunction F) (hn : 1 ≤ N) :
    IsBorelStrictlyConvex N p ↔ IsStrictlyConvex p ∧ AllSlopesPositive p :=
  ⟨fun h => ⟨base h, positive hn h⟩, fun h => liftPL h.1 (fun _ => h.2)⟩

lemma shifted (h : IsStrictlyConvex p) (c : Fin n → ℤ) :
    IsStrictlyConvex (shiftPL p c) := by
  intro s v
  simpa [shiftPL, dot, fs, add_mul, Finset.sum_add_distrib] using h s v

lemma mono (hi : HasInteriorPoints F) (h : IsStrictlyConvex p) :
    AllSlopesPositive p ↔ StrictCoordIncreasing p.val := by
  constructor
  · intro hp v w hw ht
    obtain ⟨s, hs⟩ := F.complete v
    rw [p.linear_on_cone s v hs]
    exact lt_of_lt_of_le (inc (fun i => by exact_mod_cast hp s i) hw ht) (h s w).1
  · intro hm s i
    obtain ⟨v, hv, room⟩ := hi s
    obtain ⟨a, ha, hw⟩ := room i
    let w := fun j => if j = i then v j + a else v j
    have lt := hm v w (fun j => by unfold w; split <;> linarith) ⟨i, by simp [w, ha]⟩
    rw [p.linear_on_cone s v hv, p.linear_on_cone s w hw] at lt
    have eq : w = fun j => v j + if j = i then a else 0 := by
      funext j; unfold w; split <;> simp
    rw [eq] at lt
    simp [dot, fs, mul_add, Finset.sum_add_distrib, mul_ite] at lt
    exact_mod_cast pos_of_mul_pos_left lt ha.le

def lineFan : CompleteFan 1 where
  ConeIdx := Unit
  inCone _ _ := True
  zero_mem _ := trivial
  cone_smul _ _ _ _ _ := trivial
  cone_add _ _ _ _ _ := trivial
  complete _ := ⟨(), trivial⟩

def zeroPL : PLFunction lineFan where
  val _ := 0
  slope _ _ := 0
  linear_on_cone _ _ _ := by simp [dot, fs]

end OMA.Aux_mo_462382

open OMA.S_mo_462382 OMA.Aux_mo_462382

theorem OMA.solution : type_of% @OMA.S_mo_462382.main := by
  refine ⟨fun _ _ _ p hn => criterion p hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro n F p
    exact ⟨base, fun h => liftPL h (by omega)⟩
  · intro n N M F p hn hm
    rw [criterion p hn, criterion p hm]
  · intro n m N F e p he h
    let c := fun i => (∑ k, |p.slope (e k) i|) + 1
    refine ⟨c, liftPL (shifted h c) ?_⟩
    intro _ s i
    obtain ⟨k, rfl⟩ := he s
    have le : -p.slope (e k) i ≤ ∑ j, |p.slope (e j) i| :=
      (neg_le_abs _).trans (Finset.single_le_sum (f := fun j => |p.slope (e j) i|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ k))
    change 0 < p.slope (e k) i + c i
    unfold c
    omega
  · intro n F p hi h
    exact mono hi h
  · refine ⟨lineFan, zeroPL, ?_, ?_⟩
    · intro s v
      rw [zeroPL.linear_on_cone s v trivial]
      exact ⟨le_rfl, iff_of_true rfl trivial⟩
    · intro h
      exact (lt_irrefl (0 : ℤ)) (positive (by decide) h () 0)
