import OMAStatements.S_mo_299989
import Mathlib

-- Problem: mo-299989
-- Upstream: https://mathoverflow.net/questions/299989
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_299989
open OMA.S_mo_299989
variable {n : ℕ}

lemma sf (f : Fin n → ℤ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]; rfl

variable (M : IntersectionMatrix n) {v w : Fin n → ℤ}

lemma compareRow (h : ∀ i, v i ≤ w i) (j : Fin n) (e : v j = w j) :
    matMul M.entry v j ≤ matMul M.entry w j := by
  simp only [matMul, sf]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : j = i
  · subst i; rw [e]
  exact mul_le_mul_of_nonneg_left (h i) (M.offDiag_nonneg j i a)

lemma positive (h : ∀ i, matMul M.entry v i ≤ 0) :
    (∀ i, 0 ≤ v i) ∧ ((∃ i, v i ≠ 0) → ∀ i, 1 ≤ v i) := by
  have hn : ∀ i, 0 ≤ v i := by
    intro k
    by_contra! hk
    let u := fun i => min (v i) 0
    apply (M.negDef u ⟨k, by dsimp [u]; omega⟩).not_ge
    rw [quadForm, sf]
    apply Finset.sum_nonneg
    intro i _
    by_cases a : v i ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _)
        ((compareRow M (v := u) (fun j => min_le_left _ _) i (min_eq_left a)).trans (h i))
    simp [u, min_eq_right (le_of_not_ge a)]
  refine ⟨hn, ?_⟩
  rintro ⟨k,hk⟩ i
  have go : ∀ j, Reachable M.entry j k → v k ≠ 0 → 1 ≤ v j := by
    intro j r
    induction r with
    | @refl i => intro nz; specialize hn i; omega
    | @step a b c ne pos _ ih =>
      intro nz
      specialize ih nz
      by_contra! ha
      have e : v a = 0 := by specialize hn a; omega
      apply (h a).not_gt
      rw [matMul, sf]
      refine Finset.sum_pos' ?_ ⟨b, Finset.mem_univ _, mul_pos pos (by omega)⟩
      intro j _
      by_cases hj : a = j
      · subst j; simp [e]
      exact mul_nonneg (M.offDiag_nonneg a j hj) (hn j)
  exact go i (M.connected i k) hk

lemma strict (a : IsAntiNef M v) : ∀ i, 1 ≤ v i := by
  obtain ⟨i,hi⟩ := a.2.1
  exact (positive M a.2.2).2 ⟨i,hi.ne'⟩

lemma bound (i : Fin n) : ∃ v, IsAntiNef M v := by
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of M.entry
  have eq (x : Fin n → ℤ) (j) : matMul M.entry x j = A.mulVec x j := by
    rw [matMul, sf]; rfl
  have d : A.det ≠ 0 := by
    intro hd
    obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply (M.negDef x (by contrapose! hx; exact funext hx)).not_ge
    simp [quadForm, eq, he, sf]
  let x := A.adjugate.mulVec (fun _ => -A.det)
  have hx (j) : matMul M.entry x j < 0 := by
    rw [eq]
    unfold x
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    change A.det * -A.det < 0
    nlinarith [sq_pos_of_ne_zero d]
  have p := positive M (v := x) (fun j => (hx j).le)
  refine ⟨x,p.1,⟨i, p.2 ?_ i⟩,fun j => (hx j).le⟩
  by_contra! hz
  have := hx i
  simp [matMul, hz, sf] at this

def start (k : Fin n) (i : Fin n) : ℤ := if i = k then 1 else 0

def inc (u : Fin n → ℤ) (j i : Fin n) := if i = j then u i + 1 else u i

lemma advance (a : IsAntiNef M w) (h : ∀ i, v i ≤ w i) (j)
    (p : 0 < matMul M.entry v j) : ∀ i, inc v j i ≤ w i := by
  intro i
  unfold inc
  split
  · subst i
    have ne : v j ≠ w j := fun e => p.not_ge ((compareRow M h j e).trans (a.2.2 j))
    specialize h j; omega
  exact h i

lemma tracked (k : Fin n) (r : LauferReach M v w) (l : ∀ i, start k i ≤ v i)
    (u : ∀ x, IsAntiNef M x → ∀ i, v i ≤ x i) :
    (∀ i, start k i ≤ w i) ∧ ∀ x, IsAntiNef M x → ∀ i, w i ≤ x i := by
  induction r with
  | refl => exact ⟨l,u⟩
  | step j p _ ih =>
    apply ih
    · intro i; specialize l i; dsimp only; split <;> omega
    exact fun x a => advance M a (u x a) j p

lemma terminal (k : Fin n) (r : LauferReach M (start k) w)
    (t : ∀ i, matMul M.entry w i ≤ 0) : IsFundamentalCycle M w := by
  obtain ⟨l,u⟩ := tracked M k r (fun _ => le_rfl) (by
    intro x a i
    have := strict M a i
    unfold start; split <;> omega)
  exact ⟨⟨(positive M t).1,⟨k,by specialize l k; simp [start] at l; omega⟩,t⟩,u⟩

lemma finish (a : IsAntiNef M w) (b : ℕ) (h : ∀ i, v i ≤ w i)
    (s : (∑ i, (w i - v i).toNat) ≤ b) :
    ∃ x, LauferReach M v x ∧ ∀ i, matMul M.entry x i ≤ 0 := by
  induction b using Nat.strong_induction_on generalizing v with
  | h b ih =>
    by_cases t : ∀ i, matMul M.entry v i ≤ 0
    · exact ⟨v,.refl _,t⟩
    push Not at t
    obtain ⟨j,p⟩ := t
    have h' := advance M a h j p
    have lt : (∑ i, (w i - inc v j i).toNat) < b := by
      apply lt_of_lt_of_le _ s
      apply Finset.sum_lt_sum
      · intro i _; unfold inc; split <;> omega
      refine ⟨j,Finset.mem_univ _,?_⟩
      specialize h' j
      simp [inc] at h' ⊢
      omega
    obtain ⟨x,r,t⟩ := ih _ lt h' le_rfl
    exact ⟨x,.step j p r,t⟩

lemma construct (k : Fin n) : ∃ z, LauferReach M (start k) z ∧ IsFundamentalCycle M z := by
  obtain ⟨w,a⟩ := bound M k
  have h : ∀ i, start k i ≤ w i := by
    intro i; have := strict M a i; unfold start; split <;> omega
  obtain ⟨x,r,t⟩ := finish M a _ h le_rfl
  exact ⟨x,r,terminal M k r t⟩

lemma uniqueCycle (a : IsFundamentalCycle M v) (b : IsFundamentalCycle M w) : v = w :=
  funext fun i => le_antisymm (a.2 w b.1 i) (b.2 v a.1 i)

lemma ones (k : Fin n) (h : ∀ i, sumFin (fun j => M.entry i j) ≤ 0) :
    IsFundamentalCycle M (fun _ => 1) :=
  ⟨⟨fun _ => by simp,⟨k,by simp⟩,by simpa [matMul] using h⟩,fun _ a => strict M a⟩

variable {B : Fin n → Fin n → ℤ}

lemma negative (sy : ∀ i j, B i j = B j i) (off : ∀ i j, i ≠ j → 0 ≤ B i j)
    (t : Fin n → ℤ) (tp : ∀ i, 0 < t i) (tn : ∀ i, matMul B t i < 0)
    (x : Fin n → ℤ) (nz : ∃ i, x i ≠ 0) : quadForm B x < 0 := by
  let y (i) : ℚ := (x i : ℚ) / t i
  have ht (i) : (0 : ℚ) < t i := by exact_mod_cast tp i
  have hy (i) : (t i : ℚ) * y i = x i := mul_div_cancel₀ _ (ht i).ne'
  let F (i j) : ℚ := (B i j : ℚ) * t i * t j * y i ^ 2
  have row (i) : ∑ j, F i j = (matMul B t i : ℚ) * t i * y i ^ 2 := by
    simp only [matMul, sf, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold F; ring
  have neg : ∑ i, ∑ j, F i j < 0 := by
    rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin n)) (M := ℚ)]
    apply Finset.sum_lt_sum
    · intro i _
      rw [row]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (tn i).le) (ht i).le) (sq_nonneg _)
    obtain ⟨i,hi⟩ := nz
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [row]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact_mod_cast tn i) (ht i))
      (sq_pos_of_ne_zero (div_ne_zero (by exact_mod_cast hi) (ht i).ne'))
  have le : 2 * (quadForm B x : ℚ) ≤ (∑ i, ∑ j, F i j) + ∑ j, ∑ i, F i j := by
    simp only [quadForm, matMul, sf, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    unfold F
    rw [sy j i, ← hy i, ← hy j]
    by_cases h : i = j
    · subst j; exact le_of_eq (by ring)
    have hb : (0 : ℚ) ≤ B i j := by exact_mod_cast off i j h
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb (ht i).le) (ht j).le)
      (sq_nonneg (y i - y j))]
  rw [Finset.sum_comm (f := F)] at neg
  have neg' := neg
  rw [Finset.sum_comm] at neg'
  have : (quadForm B x : ℚ) < 0 := by linarith
  exact_mod_cast this

lemma connected (sy : ∀ i j, B i j = B j i)
    (par : ∀ i : Fin n, i.val ≠ 0 → ∃ j, j < i ∧ 0 < B i j) :
    ∀ i j, Reachable B i j := by
  intro i j
  let k : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have down (a b : Fin n) (r : Reachable B k b) : Reachable B a b := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      by_cases e : a.val = 0
      · have : a = k := Fin.ext e
        rwa [this]
      obtain ⟨c,l,p⟩ := par a e
      exact .step l.ne' p (ih c l)
  apply down
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases e : j.val = 0
    · have : j = k := Fin.ext e
      rw [this]; exact .refl _
    obtain ⟨c,l,p⟩ := par j e
    have r := ih c l
    have appendEdge {a b : Fin n} (s : Reachable B a b) (ne : b ≠ j) (q : 0 < B b j) :
        Reachable B a j := by
      induction s with
      | refl => exact .step ne q (.refl _)
      | step h p _ ih' => exact .step h p (ih' ne q)
    exact appendEdge r l.ne (by rwa [sy])

lemma chainRow (f : ℕ → ℤ) (i : Fin n) :
    matMul (cartanA n) (fun j => f j.val) i =
    -2 * f i.val + (if i.val + 1 < n then f (i.val + 1) else 0) +
      (if i.val = 0 then 0 else f (i.val - 1)) := by
  have e (j : Fin n) : cartanA n i j * f j.val =
      (if i = j then -2 * f j.val else 0) +
      (if i.val + 1 = j.val then f j.val else 0) +
      (if j.val + 1 = i.val then f j.val else 0) := by
    unfold cartanA
    split_ifs <;> omega
  simp only [matMul, sf, e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · congr 1
    split
    next h =>
      rw [Finset.sum_eq_single (⟨i.val + 1,h⟩ : Fin n)]
      · simp
      · intro j _ hj; apply if_neg; intro he; apply hj; apply Fin.ext; dsimp; omega
      · simp
    next h =>
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  · split
    next h => exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    next h =>
      rw [Finset.sum_eq_single (⟨i.val - 1,by omega⟩ : Fin n)]
      · simp [Nat.sub_add_cancel (show 1 ≤ i.val by omega)]
      · intro j _ hj; apply if_neg; intro he; apply hj; apply Fin.ext; dsimp; omega
      · simp

lemma chain (hn : 1 ≤ n) :
    ∃ M : IntersectionMatrix n, M.entry = cartanA n ∧
      IsFundamentalCycle M (fun _ => 1) ∧ IsReduced (fun _ : Fin n => (1 : Int)) ∧
      quadForm M.entry (fun _ => 1) = -2 := by
  have sy (i j : Fin n) : cartanA n i j = cartanA n j i := by
    unfold cartanA; split_ifs <;> omega
  have off (i j : Fin n) (h : i ≠ j) : 0 ≤ cartanA n i j := by
    unfold cartanA; split_ifs <;> omega
  have par (i : Fin n) (h : i.val ≠ 0) : ∃ j, j < i ∧ 0 < cartanA n i j := by
    refine ⟨⟨i.val - 1,by omega⟩,by change i.val - 1 < i.val; omega,?_⟩
    simp only [cartanA, Fin.ext_iff]; split_ifs <;> omega
  let f (k : ℕ) : ℤ := (k + 1 : ℤ) * ((n : ℤ) - k)
  have tp (i : Fin n) : 0 < f i.val := mul_pos (by omega) (by omega)
  have tn (i : Fin n) : matMul (cartanA n) (fun j => f j.val) i < 0 := by
    rw [chainRow]
    have right : (if i.val + 1 < n then f (i.val + 1) else 0) =
        ((i.val : ℤ) + 1 + 1) * ((n : ℤ) - (i.val + 1)) := by
      split
      · simp [f]
      · rw [show (n : ℤ) = i.val + 1 by omega]; ring
    have left : (if i.val = 0 then 0 else f (i.val - 1)) =
        (i.val : ℤ) * ((n : ℤ) - (i.val - 1 : ℤ)) := by
      split
      next h => simp [h]
      next h => unfold f; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [right,left]
    unfold f
    ring_nf
    decide
  let M : IntersectionMatrix n :=
    ⟨cartanA n,sy,off,negative sy off _ tp tn,connected sy par⟩
  let a : Fin n := ⟨0,hn⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have row (i : Fin n) : matMul M.entry (fun _ => 1) i =
      (if a = i then -1 else 0) + (if b = i then -1 else 0) := by
    dsimp only [M]
    rw [chainRow (fun _ => 1)]
    simp only [a,b,Fin.ext_iff]
    split_ifs <;> omega
  refine ⟨M,rfl,ones M a ?_,fun _ => rfl,?_⟩
  · intro i
    have h : matMul M.entry (fun _ => 1) i ≤ 0 := by rw [row]; split_ifs <;> omega
    simpa [matMul] using h
  simp [quadForm, sf, row, Finset.sum_add_distrib]

def verify (B : Fin n → Fin n → ℤ) (z : Fin n → ℤ) :
    List (Fin n) → (Fin n → ℤ) → Bool
  | [], u => decide (∀ i, u i = z i)
  | j :: js, u => decide (0 < matMul B u j) && verify B z js (inc u j)

lemma certified (z : Fin n → ℤ) (js : List (Fin n)) (a : IsAntiNef M w)
    (h : ∀ i, v i ≤ w i) (c : verify M.entry z js v = true) : ∀ i, z i ≤ w i := by
  induction js generalizing v with
  | nil =>
    simp only [verify, decide_eq_true_eq] at c
    rwa [← funext c]
  | cons j js ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at c
    exact ih (advance M a h j c.1) c.2

lemma special (B : Fin n → Fin n → ℤ) (k : Fin n) (m : ℤ)
    (z t : Fin n → ℤ) (js : List (Fin n))
    (sy : ∀ i j, B i j = B j i) (off : ∀ i j, i ≠ j → 0 ≤ B i j)
    (par : ∀ i : Fin n, i.val ≠ 0 → ∃ j, j < i ∧ 0 < B i j)
    (tp : ∀ i, 0 < t i) (tn : ∀ i, matMul B t i < 0)
    (zp : ∀ i, 0 < z i) (zn : ∀ i, matMul B z i ≤ 0)
    (c : verify B z js (fun _ => 1) = true)
    (e : z k = m) (ne : m ≠ 1) (q : quadForm B z = -2) :
    ∃ (N : IntersectionMatrix n) (x : Fin n → ℤ), N.entry = B ∧
      IsFundamentalCycle N x ∧ x k = m ∧ ¬ IsReduced x ∧ quadForm N.entry x = -2 := by
  let N : IntersectionMatrix n := ⟨B,sy,off,negative sy off t tp tn,connected sy par⟩
  exact ⟨N,z,rfl,⟨⟨fun i => (zp i).le,⟨k,zp k⟩,zn⟩,
    fun _ a => certified N z js a (strict N a) c⟩,e,fun r => ne (e.symm.trans (r k)),q⟩

end OMA.Aux_mo_299989

open OMA.S_mo_299989 OMA.Aux_mo_299989

theorem OMA.solution : type_of% @OMA.S_mo_299989.main := by
  refine ⟨fun _ M _ => positive M, ?_, ?_, ?_, fun _ => chain, ?_, ?_, ?_, ?_⟩
  · intro n hn M
    obtain ⟨z,_,a⟩ := construct M ⟨0,hn⟩
    exact ⟨z,a,strict M a.1,fun _ b => uniqueCycle M b a⟩
  · intro n hn M z a
    constructor
    · intro r i
      have h := a.1.2.2 i
      simpa [matMul, show z = fun _ => 1 from funext r] using h
    · intro h
      rw [uniqueCycle M a (ones M ⟨0,hn⟩ h)]
      exact fun _ => rfl
  · intro n _ M z a k
    obtain ⟨x,r,b⟩ := construct M k
    rw [uniqueCycle M b a] at r
    exact ⟨r,fun _ s t => uniqueCycle M (terminal M k s t) a⟩
  · apply special cartanD4 ⟨0,by decide⟩ 2 ![2,1,1,1] ![5,3,3,3] [0] <;> decide
  · apply special (cartanE 6) ⟨2,by decide⟩ 3 ![1,2,3,2,1,2] ![8,15,21,15,8,11]
      [2,1,3,2,5] <;> decide
  · apply special (cartanE 7) ⟨2,by decide⟩ 4 ![2,3,4,3,2,1,2] ![18,35,51,40,28,15,26]
      [2,1,3,2,4,3,6,2,1,0] <;> decide
  · apply special (cartanE 8) ⟨2,by decide⟩ 6 ![2,4,6,5,4,3,2,3] ![46,91,135,110,84,57,29,68]
      [2,1,3,2,4,3,5,4,7,2,1,0,3,2,1,7,2,3,4,5,6] <;> decide
