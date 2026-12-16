import OMAStatements.S_mo_168141
import Mathlib

-- Problem: mo-168141
-- Upstream: https://mathoverflow.net/questions/168141
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_168141
namespace OMA.Aux_mo_168141
variable {r k l : ℕ}

lemma fs (f : Fin r → ℕ) : finSumNat f = ∑ i, f i := by
  induction r with
  | zero => simp [finSumNat]
  | succ r ih => rw [finSumNat, ih, Fin.sum_univ_castSucc]

lemma lower {a : Part r k} (T : SSYT a) (i : Fin r) (j) (h : j < a.row i) :
    i.val ≤ (T.entry i j h).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    let u : Fin r := ⟨i, by omega⟩
    have hu := h.trans_le (a.anti u _ (Nat.le_succ i))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u.isLt hu)
      (T.col_strict u _ j hu h (Nat.lt_succ_self i)))

variable {a : Part (r+1) k}
lemma cut (T : SSYT a) (i) (m) (h : m ≤ a.row i) :
    countLtRow T i m h ≤ m ∧ ∀ j (hj : j < m),
    (j < countLtRow T i m h ↔ (T.entry i j (hj.trans_le h)).val < r) := by
  induction m with
  | zero => simp [countLtRow]
  | succ m ih =>
    obtain ⟨b,e⟩ := ih (by omega)
    rw [countLtRow]
    split
    next ht =>
      have eq : countLtRow T i m (by omega) = m := by
        by_contra hn
        have hh : countLtRow T i m (by omega) < m := by omega
        exact lt_irrefl _ ((e _ hh).mpr ((T.row_mono i _ m _ h hh.le).trans_lt ht))
      rw [eq]
      exact ⟨le_rfl, fun j hj => iff_of_true hj
        ((T.row_mono i j m _ h (by omega)).trans_lt ht)⟩
    next ht =>
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases he : j = m
      · subst j
        exact iff_of_false (by omega) ht
      exact e j (by omega)

def len (T : SSYT a) (i) := countLtRow T i (a.row i) le_rfl

lemma spec (T : SSYT a) (i j) (h : j < a.row i) :
    j < len T i ↔ (T.entry i j h).val < r := (cut T i _ le_rfl).2 j h

lemma lb (T : SSYT a) (i) : len T i ≤ a.row i := (cut T i _ le_rfl).1

lemma strip (T : SSYT a) (i : Fin r) : a.row i.succ ≤ len T i.castSucc := by
  by_contra! h
  have b := h.trans_le (a.anti i.castSucc i.succ (Nat.le_succ _))
  have c := T.col_strict _ _ _ b h (Nat.lt_succ_self _)
  exact lt_irrefl _ ((spec T _ _ b).mpr (by omega))

def shape (T : SSYT a) : Part r k where
  row i := len T i.castSucc
  bound i := (lb T _).trans (a.bound _)
  anti i j hij := by
    rcases hij.eq_or_lt with h|h
    · rw [Fin.ext h]
    exact (lb T _).trans ((a.anti i.succ j.castSucc h).trans (strip T i))

abbrev P (a : Part (r+1) k) := Σ b : { b : Part r k // Interlaces b a }, SSYT b.val

def trim (T : SSYT a) : P a :=
  ⟨⟨shape T, fun i => ⟨strip T i, lb T _⟩⟩, {
    entry := fun i j h => ⟨(T.entry i.castSucc j (h.trans_le (lb T _))).val,
      (spec T _ _ _).mp h⟩
    row_mono := fun i _ _ _ _ h => T.row_mono i.castSucc _ _ _ _ h
    col_strict := fun i u _ _ _ h => T.col_strict i.castSucc u.castSucc _ _ _ h }⟩

def fill (p : P a) (i : Fin (r+1)) (j : ℕ) : Fin (r+1) :=
  if h : i.val < r then
    if b : j < p.1.val.row ⟨i.val,h⟩ then (p.2.entry _ j b).castSucc else Fin.last r
  else Fin.last r

lemma small (p : P a) (i : Fin r) (j) (h : j < p.1.val.row i) :
    fill p i.castSucc j = (p.2.entry i j h).castSucc := by simp [fill,h]

def extend (p : P a) : SSYT a where
  entry i j _ := fill p i j
  row_mono i x y _ _ h := by
    unfold fill
    split
    · split
      · split
        · exact p.2.row_mono _ _ _ _ _ h
        · simp
      · split
        · omega
        · exact le_rfl
    · exact le_rfl
  col_strict i u j _ hu h := by
    let v : Fin r := ⟨i.val, by omega⟩
    have hv := (hu.trans_le (a.anti v.succ u h)).trans_le (p.1.property v).1
    change (fill p v.castSucc j).val < _
    rw [small p v j hv]
    unfold fill
    split
    · split
      · exact p.2.col_strict _ _ _ _ _ h
      · simp
    · simp


lemma teq {b : Part r k} (T U : SSYT b)
    (h : ∀ i j hj, T.entry i j hj = U.entry i j hj) : T = U := by
  cases T
  cases U
  congr
  exact funext fun i => funext fun j => funext (h i j)

lemma peq (p q : P a) (e : p.1.val.row = q.1.val.row)
    (h : ∀ i j hj hj', p.2.entry i j hj = q.2.entry i j hj') : p = q := by
  obtain ⟨⟨⟨x,_,_⟩,_⟩,T⟩ := p
  obtain ⟨⟨⟨y,_,_⟩,_⟩,U⟩ := q
  change x = y at e
  subst y
  rw [teq T U (fun i j hj => h i j hj hj)]

lemma left (T : SSYT a) : extend (trim T) = T := by
  apply teq
  intro i j h
  change fill (trim T) i j = _
  unfold fill
  split
  next hi =>
    split
    · rfl
    next hn =>
      have hh : ¬ j < len T i := hn
      rw [spec T i j h] at hh
      apply Fin.ext
      simp only [Fin.val_last]
      omega
  next hi =>
    have := lower T i j h
    apply Fin.ext
    simp only [Fin.val_last]
    omega

lemma right (p : P a) : trim (extend p) = p := by
  apply peq
  · funext i
    change len (extend p) i.castSucc = p.1.val.row i
    apply le_antisymm
    · by_contra! h
      have hh := (spec (extend p) _ _ (h.trans_le (lb _ _))).mp h
      simp [extend,fill] at hh
    · by_contra! h
      have b := h.trans_le (p.1.property i).2
      apply lt_irrefl _ ((spec (extend p) _ _ b).mpr ?_)
      change (fill p i.castSucc _).val < r
      rw [small p i _ h]
      exact (p.2.entry i _ h).isLt
  · intro i j _ h
    apply Fin.ext
    exact congrArg (Fin.val (n := r+1)) (small p i j h)

lemma weight (T : SSYT a) : partWeight (trim T).1.val ≤ partWeight a ∧
    countLastEntry T = partWeight a - partWeight (trim T).1.val := by
  have z : len T (Fin.last r) = 0 := by
    by_contra! hn
    have h := Nat.pos_of_ne_zero hn
    have b := h.trans_le (lb T _)
    exact (Nat.not_lt_of_le (lower T _ _ b)) ((spec T _ _ b).mp h)
  have e : countLastEntry T + partWeight (trim T).1.val = partWeight a := by
    change finSumNat (fun i => a.row i - len T i) +
      finSumNat (fun i : Fin r => len T i.castSucc) = finSumNat a.row
    rw [finSumNat,finSumNat,z,Nat.sub_zero,add_right_comm]
    simp only [fs, ← Finset.sum_add_distrib, Nat.sub_add_cancel (lb T _)]
  omega


lemma inc (b : Part r k) (i : Fin r) (h : canAddBox r k b.row i = true) :
    ∃ c : Part r k, c.row = addBox r b.row i ∧ partWeight c = partWeight b + 1 := by
  simp only [canAddBox,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb (j : Fin r) (hj : j.val < i.val) : b.row i + 1 ≤ b.row j := by
    have e := h.2
    rw [if_pos (show 0 < i.val by omega), decide_eq_true_eq] at e
    exact e.trans (b.anti j _ (by simp; omega))
  refine ⟨⟨addBox r b.row i, ?_, ?_⟩, rfl, ?_⟩
  · intro x y he
    unfold addBox
    split
    next hy =>
      subst y
      split
      · exact le_rfl
      next hx => exact hb x (lt_of_le_of_ne he (mt Fin.ext hx))
    · split
      next hx => subst x; exact (b.anti _ _ he).trans (Nat.le_succ _)
      · exact b.anti _ _ he
  · intro x
    unfold addBox
    split
    · exact h.1
    · exact b.bound _
  · change finSumNat (addBox r b.row i) = finSumNat b.row + 1
    have eq : addBox r b.row i = fun j => b.row j + if j = i then 1 else 0 := by
      funext j
      by_cases hj : j = i <;> simp [addBox,hj]
    simp [eq,fs,Finset.sum_add_distrib]

lemma pieri (s : ℕ) (b c : Part r k) :
    0 < pieriMult r k s b.row c.row ↔ Contains b c ∧ partWeight c = partWeight b + s := by
  induction s generalizing b with
  | zero =>
    simp only [pieriMult,decide_eq_true_eq,Nat.add_zero,partWeight,fs]
    split
    next h => simp [Contains,h]
    next h =>
      simp only [lt_self_iff_false,false_iff,not_and]
      intro hc he
      apply h
      exact fun i => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun j _ => hc j)).mp he.symm i (Finset.mem_univ _)
  | succ s ih =>
    rw [pieriMult,fs,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨i,_,hi⟩
      split at hi
      next h =>
        obtain ⟨u,eu,wu⟩ := inc b i h
        rw [← eu,ih] at hi
        refine ⟨fun j => le_trans ?_ (hi.1 j), by omega⟩
        rw [eu]
        simp [addBox]
        split <;> grind
      · omega
    · rintro ⟨hc,he⟩
      let S := Finset.univ.filter fun i => b.row i < c.row i
      have hn : S.Nonempty := by
        by_contra hn
        have eq : b.row = c.row := by
          funext i
          exact (hc i).eq_or_lt.resolve_right fun h =>
            hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
        unfold partWeight at he
        rw [eq] at he
        omega
      obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S Fin.val hn
      have hl := (Finset.mem_filter.mp hi).2
      have ha : canAddBox r k b.row i = true := by
        simp only [canAddBox,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨hl.trans_le (c.bound i),?_⟩
        split
        next hp =>
          rw [decide_eq_true_eq]
          let j : Fin r := ⟨i.val-1, by omega⟩
          change b.row i + 1 ≤ b.row j
          have hj : j.val < i.val := by simp [j]; omega
          have hj' := c.anti j i hj.le
          by_contra! h
          have := hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
          omega
        · rfl
      refine ⟨i,Finset.mem_univ _,?_⟩
      obtain ⟨u,eu,wu⟩ := inc b i ha
      rw [if_pos ha,← eu,ih]
      refine ⟨fun j => ?_,by omega⟩
      rw [eu]
      unfold addBox
      split
      next h => subst j; exact hl
      · exact hc j


lemma rangeRule (lo hi : ℕ) (g : ℕ → ℕ) :
    (0 < sumRange lo hi g ↔ ∃ v, lo ≤ v ∧ v ≤ hi ∧ 0 < g v) ∧
    (∀ x, (∀ v, lo ≤ v → v ≤ hi → 0 < g v → v = x ∧ g v = 1) →
      sumRange lo hi g ≤ 1) := by
  unfold sumRange
  split
  next h =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    clear h
    induction n with
    | zero =>
      simp only [Nat.add_zero]
      constructor
      · exact ⟨fun hp => ⟨lo,le_rfl,le_rfl,hp⟩,by rintro ⟨v,hv,hv',hp⟩; rwa [← le_antisymm hv hv'] at hp⟩
      · intro x hx
        by_cases hp : 0 < g lo
        · exact (hx lo le_rfl le_rfl hp).2.le
        change g lo ≤ 1
        omega
    | succ n ih =>
      obtain ⟨ihp,ihu⟩ := ih
      change (0 < Nat.rec (motive := fun _ => ℕ) (g lo) (fun d acc => acc + g (lo+d+1)) n + g (lo+n+1) ↔ _) ∧ (∀ x, _ → Nat.rec (motive := fun _ => ℕ) (g lo) (fun d acc => acc + g (lo+d+1)) n + g (lo+n+1) ≤ 1)
      generalize Nat.rec (motive := fun _ => ℕ) (g lo)
        (fun d acc => acc + g (lo+d+1)) n = t at *
      constructor
      · constructor
        · intro hp
          by_cases ht : 0 < t
          · obtain ⟨v,hv,hv',hg⟩ := ihp.mp ht
            exact ⟨v,hv,by omega,hg⟩
          exact ⟨lo+n+1,by omega,le_rfl,by omega⟩
        · rintro ⟨v,hv,hv',hg⟩
          by_cases he : v = lo+n+1
          · subst v; omega
          have := ihp.mpr ⟨v,hv,by omega,hg⟩
          omega
      · intro x hx
        have := ihu x (fun v hv hv' => hx v hv (by omega))
        by_cases hp : 0 < g (lo+n+1)
        · obtain ⟨he,hg⟩ := hx (lo+n+1) (by omega) le_rfl hp
          by_cases ht : 0 < t
          · obtain ⟨v,hv,hv',hg'⟩ := ihp.mp ht
            have := (hx v hv (by omega) hg').1
            omega
          omega
        omega
  next h =>
    constructor
    · simp only [lt_self_iff_false,false_iff]
      rintro ⟨v,hv,hv',_⟩
      omega
    · intros; omega


variable (A : Part (r+1) l) (C : Part r k)

def good (d : ℕ) (b : Part r k) :=
  Interlaces b A ∧ partWeight C = partWeight A ∧ Contains b C ∧
    (d = 0 → b.row = C.row)

lemma wtLe (b : Part r k) (h : Interlaces b A) :
    partWeight b ≤ partWeight A := by
  unfold partWeight
  conv_rhs => rw [finSumNat]
  rw [fs,fs]
  exact le_add_right (Finset.sum_le_sum fun i _ => (h i).2)

lemma term (d : ℕ) (b : Part r k) (h : Interlaces b A) :
    (0 < branchCoeffAux r k l d A C 0 (Nat.zero_le _) b.row ↔ good A C d b) ∧
    (d = 0 → branchCoeffAux r k l d A C 0 (Nat.zero_le _) b.row ≤ 1) := by
  have hw := wtLe A b h
  rw [branchCoeffAux]
  change (0 < (if partWeight b ≤ partWeight A then d ^ (partWeight A - partWeight b) *
    pieriMult r k (partWeight A - partWeight b) b.row C.row else 0) ↔ _) ∧ _
  simp only [← show partWeight b = finSumNat b.row from rfl, if_pos hw]
  by_cases hd : d = 0
  · subst d
    by_cases he : partWeight A = partWeight b
    · simp only [he,Nat.sub_self,pow_zero,one_mul,pieriMult,decide_eq_true_eq]
      split
      next eq =>
        have e := funext eq
        have ew : partWeight C = partWeight b := by unfold partWeight; rw [e]
        simp [good,h,he,ew,Contains,e]
      next eq =>
        have ne : b.row ≠ C.row := fun e => eq (congrFun e)
        simp [good,ne]
    · have ne : partWeight A - partWeight b ≠ 0 := by omega
      rw [zero_pow ne,zero_mul]
      simp only [lt_self_iff_false,false_iff,good,true_implies]
      refine ⟨?_,by omega⟩
      rintro ⟨_,hw',_,eq⟩
      apply he
      rw [← hw']
      unfold partWeight
      rw [eq]
  · have hp := pow_pos (Nat.pos_of_ne_zero hd) (partWeight A - partWeight b)
    rw [Nat.mul_pos_iff_of_pos_left hp,pieri]
    simp [good,hd,h,and_comm,Nat.add_sub_of_le hw]


def valid (i : Fin r) (v : ℕ) (K : ℕ) :=
  A.row i.succ ≤ v ∧ v ≤ min (A.row i.castSucc) K

lemma aux (d n : ℕ) (hn : n ≤ r) (f : Fin r → ℕ)
    (hf : ∀ i : Fin r, n ≤ i.val → valid A i (f i) k) :
    (0 < branchCoeffAux r k l d A C n hn f ↔
      ∃ b, good A C d b ∧ ∀ i : Fin r, n ≤ i.val → b.row i = f i) ∧
    (d = 0 → branchCoeffAux r k l d A C n hn f ≤ 1) := by
  induction n generalizing f with
  | zero =>
    have hv (i) := hf i (Nat.zero_le _)
    let b : Part r k := {
      row := f
      bound := fun i => (le_min_iff.mp (hv i).2).2
      anti := by
        intro i j hij
        rcases hij.eq_or_lt with he|hl
        · rw [Fin.ext he]
        exact (le_min_iff.mp (hv j).2).1.trans
          ((A.anti i.succ j.castSucc hl).trans (hv i).1) }
    have hb : Interlaces b A := fun i => ⟨(hv i).1,(le_min_iff.mp (hv i).2).1⟩
    obtain ⟨ht,hu⟩ := term A C d b hb
    refine ⟨⟨fun h => ⟨b,ht.mp h,fun _ _ => rfl⟩,?_⟩,hu⟩
    rintro ⟨u,hg,he⟩
    rw [← show u.row = f from funext fun i => he i (Nat.zero_le _)]
    exact (term A C d u hg.1).1.mpr hg
  | succ n ih =>
    let i : Fin r := ⟨n,hn⟩
    let F (v : ℕ) (j : Fin r) := if j.val = n then v else f j
    let G (v : ℕ) := branchCoeffAux r k l d A C n (by omega) (F v)
    have step (v) (hv : valid A i v k) := ih (Nat.le_of_succ_le hn) (F v) (by
      intro j hj
      by_cases he : j.val = n
      · have : j = i := Fin.ext he
        subst j
        simpa [F,i] using hv
      · simpa [F,he] using hf j (by omega))
    obtain ⟨hp,hu⟩ := rangeRule (A.row i.succ) (min (A.row i.castSucc) k) G
    rw [branchCoeffAux]
    refine ⟨hp.trans ?_,?_⟩
    · constructor
      · rintro ⟨v,hv,hv',hg⟩
        obtain ⟨b,hb,he⟩ := (step v ⟨hv,hv'⟩).1.mp hg
        refine ⟨b,hb,fun j hj => ?_⟩
        simpa [F,show j.val ≠ n by omega] using he j (by omega)
      · rintro ⟨b,hb,he⟩
        have hv : valid A i (b.row i) k :=
          ⟨(hb.1 i).1,le_min (hb.1 i).2 (b.bound i)⟩
        refine ⟨_,hv.1,hv.2,(step _ hv).1.mpr ⟨b,hb,?_⟩⟩
        intro j hj
        unfold F
        split
        next h => rw [show j = i from Fin.ext h]
        · exact he j (by omega)
    · intro hd
      apply hu (C.row i)
      intro v hv hv' hg
      obtain ⟨hs,ht⟩ := step v ⟨hv,hv'⟩
      obtain ⟨b,hb,he⟩ := hs.mp hg
      refine ⟨?_,le_antisymm (ht hd) hg⟩
      have eq := he i le_rfl
      rw [hb.2.2.2 hd] at eq
      simpa [F,i] using eq.symm

lemma branch (d : ℕ) :
    (0 < branchCoeff r k l d A C ↔ ∃ b, good A C d b) ∧
    (d = 0 → branchCoeff r k l d A C ≤ 1) := by
  obtain ⟨hp,hu⟩ := aux A C d r le_rfl (fun _ => 0) (by intros; omega)
  refine ⟨hp.trans ⟨?_,?_⟩,hu⟩
  · rintro ⟨b,hb,_⟩
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,hb,by intros; omega⟩


lemma standard :
    (0 < branchCoeff r k l 0 A C ↔ A.row (Fin.last r) = 0 ∧
      ∀ i : Fin r, C.row i = A.row i.castSucc) ∧
    (0 < branchCoeff r k l 0 A C → branchCoeff r k l 0 A C = 1) := by
  obtain ⟨hp,hu⟩ := branch A C 0
  refine ⟨hp.trans ⟨?_,?_⟩,fun h => le_antisymm (hu rfl) h⟩
  · rintro ⟨b,hb,hw,_,he⟩
    have hl (i : Fin r) : C.row i ≤ A.row i.castSucc := by
      rw [← he rfl]
      exact (hb i).2
    unfold partWeight at hw
    conv_rhs at hw => rw [finSumNat]
    simp only [fs] at hw
    have hs : ∑ i, C.row i ≤ ∑ i : Fin r, A.row i.castSucc :=
      Finset.sum_le_sum fun i _ => hl i
    refine ⟨by omega,fun i => ?_⟩
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun j _ => hl j)).mp (by omega) i (Finset.mem_univ _)
  · rintro ⟨hz,he⟩
    refine ⟨C,?_,?_,fun _ => le_rfl,fun _ => rfl⟩
    · intro i
      rw [he]
      exact ⟨A.anti _ _ (Nat.le_succ _),le_rfl⟩
    · unfold partWeight
      conv_rhs => rw [finSumNat]
      rw [hz,Nat.add_zero,funext he]

lemma twisted (d : ℕ) (hd : 0 < d) :
    0 < branchCoeff r k l d A C ↔ partWeight C = partWeight A ∧
      ∀ i : Fin r, A.row i.succ ≤ C.row i := by
  rw [(branch A C d).1]
  constructor
  · rintro ⟨b,hb,hw,hc,_⟩
    exact ⟨hw,fun i => (hb i).1.trans (hc i)⟩
  · rintro ⟨hw,hc⟩
    exact ⟨⟨fun i => A.row i.succ,fun i j h => A.anti _ _ (Nat.succ_le_succ h),
      fun i => (hc i).trans (C.bound i)⟩,
      fun i => ⟨le_rfl,A.anti _ _ (Nat.le_succ _)⟩,hw,hc,by intro; omega⟩

end OMA.Aux_mo_168141

open OMA.Aux_mo_168141

theorem OMA.solution : type_of% @OMA.S_mo_168141.main := by
  refine ⟨fun _ _ _ => ⟨trim,extend,left,right,weight⟩,
    fun _ _ => pieri,fun _ _ _ _ _ => standard,
    fun _ _ _ d _ _ hd A C => twisted A C d hd,?_⟩
  decide +kernel

