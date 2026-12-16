import OMAStatements.S_mo_281240
import Mathlib

-- Problem: mo-281240
-- Upstream: https://mathoverflow.net/questions/281240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_281240
open OMA.S_mo_281240
noncomputable section

abbrev Rule (n : ℕ) := ∀ h : Fin (n+1) → ℝ, (∀ i, 0 < h i) →
  (∀ i : Fin n, h i.succ < h i.castSucc) →
  {r : ℝ // 0 < r ∧ r < h (Fin.last n)}

def moves (a : Strategy1) (b : Strategy2) (n : ℕ) : Rule n :=
  if e : n = 2*(n/2) then e.symm ▸ (b.next (n/2) : Rule (2*(n/2)))
  else
    have e' : n = 2*(n/2)+1 := by omega
    e'.symm ▸ (a.next (n/2) : Rule (2*(n/2)+1))

def play (a : Strategy1) (b : Strategy2) : ℕ → ℝ
  | 0 => a.first.val
  | n+1 =>
    let h := fun i : Fin (n+1) => play a b i.val
    if p : ∀ i, 0 < h i then
      if d : ∀ i : Fin n, h i.succ < h i.castSucc then
        moves a b n h p d |>.val
      else 0
    else 0
termination_by n => n
decreasing_by exact i.isLt

lemma together (a : Strategy1) (b : Strategy2) :
    ∃ x, ∃ l : IsLegalPlay x, FollowsS1 a x l ∧ FollowsS2 b x l := by
  let x := play a b
  have step (n : ℕ) (p : ∀ i : Fin (n+1), 0 < x i.val)
      (d : ∀ i : Fin n, x i.succ.val < x i.castSucc.val) :
      x (n+1) = (moves a b n (fun i => x i.val) p d).val := by
    unfold x at *
    rw [play]
    dsimp only
    rw [dif_pos p, dif_pos d]
  have ok (n : ℕ) : 0 < x (n+1) ∧ x (n+1) < x n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have p (i : Fin (n+1)) : 0 < x i.val := by
        obtain ⟨i,hi⟩ := i
        cases i with
        | zero => change 0 < play a b 0; rw [play]; exact a.first.property
        | succ j => exact (ih j (by omega)).1
      have d (i : Fin n) : x i.succ.val < x i.castSucc.val := (ih i i.isLt).2
      rw [step n p d]
      exact (moves a b n _ p d).property
  have l : IsLegalPlay x := by
    refine ⟨?_, fun n => (ok n).2⟩
    rintro (_|n)
    · change 0 < play a b 0
      rw [play]
      exact a.first.property
    exact (ok n).1
  refine ⟨x,l,⟨?_,?_⟩,?_⟩
  · exact play.eq_1 a b
  · intro k
    have e : moves a b (2*k+1) = a.next k := by
      unfold moves
      split
      · omega
      · have aux (j : ℕ) (hj : j = k) (E : 2*j+1 = 2*k+1) :
            (E ▸ (a.next j : Rule (2*j+1)) : Rule (2*k+1)) = a.next k := by subst j; rfl
        exact aux ((2*k+1)/2) (by omega) (by omega)
    rw [step (2*k+1) (fun i => l.1 _) (fun i => l.2 _), e]
  · intro k
    have e : moves a b (2*k) = b.next k := by
      unfold moves
      split
      · have aux (j : ℕ) (hj : j = k) (E : 2*j = 2*k) :
            (E ▸ (b.next j : Rule (2*j)) : Rule (2*k)) = b.next k := by subst j; rfl
        exact aux ((2*k)/2) (by omega) (by omega)
      · omega
    rw [step (2*k) (fun i => l.1 _) (fun i => l.2 _), e]

lemma excl (A : ℝ → Prop) : ¬ (Player1Wins A ∧ Player2Wins A) := by
  rintro ⟨⟨a,ha⟩,b,hb⟩
  obtain ⟨x,l,f,g⟩ := together a b
  obtain ⟨s,h,u⟩ := ha x l f
  exact hb x l g s h u

lemma mono (A B : ℝ → Prop) (h : ∀ r, A r → B r) :
    (Player1Wins A → Player1Wins B) ∧ (Player2Wins B → Player2Wins A) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, fun x l f => ?_⟩
    obtain ⟨s,t,u⟩ := ha x l f
    exact ⟨s,t,h s u⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,fun x l f s t u => hb x l f s t (h s u)⟩

variable {x : ℕ → ℝ} {s c : ℝ}

lemma sm (l : IsLegalPlay x) : StrictMono (partialSum x) :=
  strictMono_nat_of_lt_succ fun n => by rw [partialSum]; exact lt_add_of_pos_right _ (l.1 n)

lemma limit (h : HasSeriesSum x s) :
    Filter.Tendsto (partialSum x) Filter.atTop (nhds s) := by
  simpa only [HasSeriesSum, Metric.tendsto_atTop, Real.dist_eq] using h

lemma below (l : IsLegalPlay x) (h : HasSeriesSum x s) (n : ℕ) : partialSum x n < s :=
  (sm l (Nat.lt_succ_self n)).trans_le
    (ge_of_tendsto (limit h) (Filter.eventually_atTop.2
      ⟨n+1, fun _ hn => (sm l).monotone hn⟩))

lemma scaleSum (hc : 0 < c) (h : HasSeriesSum x s) :
    HasSeriesSum (fun i => x i / c) (s / c) := by
  have e (n : ℕ) : partialSum (fun i => x i / c) n = partialSum x n / c := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih => rw [partialSum, partialSum, ih, add_div]
  intro ε he
  obtain ⟨N,hN⟩ := h _ (mul_pos he hc)
  refine ⟨N,fun n hn => ?_⟩
  rw [e, ← sub_div, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  exact hN n hn

def scaleRule (hc : 0 < c) {n : ℕ} (r : Rule n) : Rule n :=
  fun h p d =>
    let z := r (fun i => h i / c) (fun i => div_pos (p i) hc)
      (fun i => div_lt_div_of_pos_right (d i) hc)
    ⟨z.val*c, mul_pos z.property.1 hc, (lt_div_iff₀ hc).mp z.property.2⟩

lemma forward (hc : 0 < c) (A : ℝ → Prop) :
    (Player1Wins A → Player1Wins (fun r => A (r/c))) ∧
    (Player2Wins A → Player2Wins (fun r => A (r/c))) := by
  have legal (y : ℕ → ℝ) (l : IsLegalPlay y) : IsLegalPlay (fun i => y i/c) :=
    ⟨fun i => div_pos (l.1 i) hc, fun i => div_lt_div_of_pos_right (l.2 i) hc⟩
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨⟨⟨a.first.val*c,mul_pos a.first.property hc⟩,fun k => scaleRule hc (a.next k)⟩,
      fun y l f => ?_⟩
    obtain ⟨t,h,u⟩ := ha _ (legal y l)
      ⟨(div_eq_iff hc.ne').mpr f.1,fun k => (div_eq_iff hc.ne').mpr (f.2 k)⟩
    refine ⟨t*c,?_,by simpa only [mul_div_cancel_right₀ _ hc.ne'] using u⟩
    simpa [div_inv_eq_mul, hc.ne'] using scaleSum (inv_pos.mpr hc) h
  · rintro ⟨b,hb⟩
    refine ⟨⟨fun k => scaleRule hc (b.next k)⟩,fun y l f t h => ?_⟩
    exact hb _ (legal y l) (fun k => (div_eq_iff hc.ne').mpr (f k)) _ (scaleSum hc h)

lemma scaling (c : ℝ) (hc : 0 < c) (A : ℝ → Prop) :
    (Player1Wins (fun r => A (r/c)) ↔ Player1Wins A) ∧
    (Player2Wins (fun r => A (r/c)) ↔ Player2Wins A) := by
  have h := forward (inv_pos.mpr hc) (fun r => A (r/c))
  simp only [div_inv_eq_mul, mul_div_cancel_right₀ _ hc.ne'] at h
  exact ⟨⟨h.1,(forward hc A).1⟩,⟨h.2,(forward hc A).2⟩⟩

lemma bound (l : IsLegalPlay x) (m : ℕ)
    (h : ∀ k : ℕ, x (m+2*k+2) ≤ x (m+2*k+1)/2) :
    ∀ n, partialSum x n ≤ partialSum x m + 4*x m := by
  have aux (k : ℕ) : partialSum x (m+2*k) + 4*x (m+2*k) ≤ partialSum x m + 4*x m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m+2*(k+1) = m+2*k+2 by omega, partialSum, partialSum]
      linarith [h k,l.2 (m+2*k)]
  intro n
  exact ((sm l).monotone (show n ≤ m+2*n by omega)).trans
    (by linarith [aux n,l.1 (m+2*n)])

def small (v d : ℝ) := if 0 < d then min (v/2) (d/8) else v/2

lemma good {v : ℝ} (hv : 0 < v) (d : ℝ) :
    0 < small v d ∧ small v d ≤ v/2 := by
  unfold small
  split
  · exact ⟨lt_min (by positivity) (by positivity), min_le_left _ _⟩
  · exact ⟨by positivity,le_rfl⟩

lemma tiny (v d : ℝ) (hd : 0 < d) : 4*small v d < d := by
  rw [small, if_pos hd]
  linarith [min_le_right (v/2) (d/8)]

lemma win (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (h : 2*a ≤ b) :
    Player1Wins (fun r => a < r ∧ r < b) := by
  let t := b/2
  have ht : 0 < t := by unfold t; linarith
  let R : Strategy1 := ⟨⟨t,ht⟩,fun k y p _ =>
    let i := Fin.last (2*k+1)
    let d := t - y i
    ⟨small (y i) d,(good (p i) d).1, (good (p i) d).2.trans_lt (by linarith [p i])⟩⟩
  refine ⟨R,fun y l f => ?_⟩
  have e : y 0 = t := f.1
  have g (k : ℕ) : y (2*k+2) = small (y (2*k+1)) (t-y (2*k+1)) := f.2 k
  have u := bound l 2 (by
    intro k
    rw [show 2+2*k = 2*(k+1) by omega,g]
    exact (good (l.1 _) _).2)
  have ub : partialSum y 2 + 4*y 2 < b := by
    rw [partialSum,partialSum,partialSum,e,show y 2 = _ from g 0]
    have w := tiny (y 1) (t-y 1) (by linarith [l.2 0])
    change 0 + t + y 1 + 4 * small (y 1) (t-y 1) < b
    unfold t at *
    linarith
  have bd : BddAbove (Set.range (partialSum y)) :=
    ⟨_,Set.forall_mem_range.mpr u⟩
  have hs : HasSeriesSum y (⨆ i, partialSum y i) := by
    simpa only [HasSeriesSum,Metric.tendsto_atTop,Real.dist_eq] using
      tendsto_atTop_ciSup (sm l).monotone bd
  refine ⟨_,hs,?_,(ciSup_le u).trans_lt ub⟩
  apply lt_of_le_of_lt _ (below l hs 1)
  rw [partialSum,partialSum,e]
  unfold t
  linarith

def reply (D : ℝ → ℝ) : Strategy2 where
  next k y p _ :=
    let i := Fin.last (2*k)
    let d := D (y i)
    ⟨small (y i) d,(good (p i) d).1,(good (p i) d).2.trans_lt (by linarith [p i])⟩

lemma positive (A : ℝ → Prop) (h : Player1Wins A) : ∃ r, 0 < r ∧ A r := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨y,l,f,_⟩ := together a (reply id)
  obtain ⟨t,u,v⟩ := ha y l f
  exact ⟨t,below l u 0,v⟩

lemma avoid (A : ℝ → Prop)
    (h : ∀ v : ℝ, 0 < v → ∃ w : ℝ, 0 < w ∧ w < v ∧
      ∀ z, v+w < z → z ≤ v+4*w → ¬ A z) : Player2Wins A := by
  choose r hr using h
  let R : Strategy2 := ⟨fun k y p _ =>
    let i := Fin.last (2*k)
    if k = 0 then ⟨r (y i) (p i),(hr _ (p i)).1,(hr _ (p i)).2.1⟩
    else ⟨y i/2, by linarith [p i], by linarith [p i]⟩⟩
  refine ⟨R,fun y l f z hz => ?_⟩
  have e : y 1 = r (y 0) (l.1 0) := f 0
  have u := bound l 1 (by
    intro k
    rw [show 1+2*k+2 = 2*(k+1)+1 by omega, f]
    simp only [R, Nat.succ_ne_zero, if_false, Fin.val_last]
    rw [show 1+2*k+1 = 2*(k+1) by omega])
  have lo := below l hz 2
  have hi := le_of_tendsto (limit hz) (Filter.Eventually.of_forall u)
  simp only [partialSum,zero_add,e] at lo hi
  exact (hr _ (l.1 0)).2.2 z lo hi

lemma lose (a b : ℝ) (hb : 0 < b) (h : b < 2*a) :
    Player2Wins (fun r => a < r ∧ r < b) := by
  apply avoid
  intro v hv
  by_cases e : v < a
  · exact ⟨_,(good hv (a-v)).1,(good hv (a-v)).2.trans_lt (by linarith),
      fun z _ hi hz => by linarith [tiny v (a-v) (by linarith),hz.1]⟩
  · exact ⟨b/2,by linarith,by linarith,fun z lo _ hz => by linarith [hz.2]⟩

lemma finite (F : List ℝ) : Player2Wins (fun r => r ∈ F) := by
  classical
  apply avoid
  intro v hv
  let T := F.toFinset.filter (fun z => v < z)
  by_cases e : T.Nonempty
  · let t := T.min' e
    have ht : v < t := (Finset.mem_filter.mp (T.min'_mem e)).2
    refine ⟨_,(good hv (t-v)).1,(good hv (t-v)).2.trans_lt (by linarith),?_⟩
    intro z lo hi hz
    have m : z ∈ T := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hz,by linarith [(good hv (t-v)).1]⟩
    have le : t ≤ z := T.min'_le z m
    linarith [tiny v (t-v) (by linarith)]
  · refine ⟨v/2,by linarith,by linarith,?_⟩
    intro z lo _ hz
    exact e ⟨z,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz,by linarith⟩⟩

end
end OMA.Aux_mo_281240

open OMA.S_mo_281240 OMA.Aux_mo_281240

theorem OMA.solution : type_of% @OMA.S_mo_281240.main := by
  refine ⟨⟨excl,mono,positive,scaling⟩,⟨?_,?_⟩,finite,?_,?_,?_⟩
  · intro a b ha hab
    have w := win a b ha hab
    have u := lose a b (ha.trans_lt hab)
    exact ⟨⟨fun h => le_of_not_gt fun e => excl _ ⟨h,u e⟩,w⟩,
      ⟨fun h => lt_of_not_ge fun e => excl _ ⟨w e,h⟩,u⟩⟩
  · intro a ha
    exact (mono _ _ (fun _ h => h.1)).1 (win a (2*a+1) ha (by linarith) (by linarith))
  · refine ⟨_,_,win 0 3 (by norm_num) (by norm_num) (by norm_num),
      win 2 6 (by norm_num) (by norm_num) (by norm_num),?_⟩
    exact (mono _ _ (fun _ h => ⟨h.2.1,h.1.2⟩)).2 (lose 2 3 (by norm_num) (by norm_num))
  · refine ⟨_,_,lose 2 (7/2) (by norm_num) (by norm_num),
      lose 3 5 (by norm_num) (by norm_num),?_⟩
    apply (mono _ _ _).1 (win 2 5 (by norm_num) (by norm_num) (by norm_num))
    intro r h
    rcases lt_or_ge r (7/2) with e|e
    · exact Or.inl ⟨h.1,e⟩
    · exact Or.inr ⟨by linarith,h.2⟩
  · refine ⟨_,2,win 0 1 (by norm_num) (by norm_num) (by norm_num),?_⟩
    apply (mono _ _ _).2 (lose 2 3 (by norm_num) (by norm_num))
    rintro r ⟨h,k⟩
    constructor <;> linarith
