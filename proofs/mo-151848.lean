import OMAStatements.S_mo_151848
import Mathlib

-- Problem: mo-151848
-- Upstream: https://mathoverflow.net/questions/151848
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_151848
open OMA.S_mo_151848

variable {A B : Type} [Fintype A] [Fintype B]

lemma prodAvg (f : A × B → ℚ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a,b))) := by
  simp only [unifAvg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  ring

lemma constAvg [Nonempty A] (q : ℚ) : unifAvg (fun _ : A => q) = q := by
  simp [unifAvg, mul_div_cancel_left₀, Fintype.card_ne_zero]

lemma equivAvg (e : A ≃ B) (f : B → ℚ) :
    unifAvg (fun a => f (e a)) = unifAvg f := by
  unfold unifAvg
  rw [e.sum_comp, Fintype.card_congr e]

lemma swapAvg (f : A → B → ℚ) :
    unifAvg (fun a => unifAvg (f a)) = unifAvg (fun b => unifAvg (fun a => f a b)) := by
  simp only [unifAvg, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

abbrev Bits (d : ℕ) := Fin d → Bool
abbrev F (d : ℕ) := Bits d → Bool
abbrev S (k : ℕ) := Bits (k+1)
abbrev Z (k : ℕ) := S k × S k
abbrev T (k d : ℕ) := Fin (2^d-1) → Z k
abbrev D (k d : ℕ) := S k × T k d

variable {k d : ℕ}

lemma count (d : ℕ) : 2^(d+1)-1 = (2^d-1) + (2^d-1) + 1 := by
  have : 1 ≤ 2^d := Nat.one_le_two_pow
  rw [pow_succ]
  omega

noncomputable def splitT (k d : ℕ) : T k (d+1) ≃ D k d × D k d :=
  Equiv.ofBijective (fun a => (((auxRoot a).1, auxLeft a), ((auxRoot a).2, auxRight a))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      simp only [Prod.mk.injEq] at h
      funext i
      have hi := i.isLt
      have hc := count d
      by_cases h0 : i.val = 0
      · have he : auxRoot a = auxRoot b := Prod.ext h.1.1 h.2.1
        unfold auxRoot at he
        convert he using 2 <;> apply Fin.ext <;> simp [h0]
      by_cases hl : i.val < 2^d
      · have he := congrFun h.1.2 ⟨i.val-1, by omega⟩
        unfold auxLeft at he
        convert he using 2 <;> apply Fin.ext <;> simp <;> omega
      · have he := congrFun h.2.2 ⟨i.val-2^d, by omega⟩
        unfold auxRight at he
        convert he using 2 <;> apply Fin.ext <;> simp <;> omega
    · simp only [T, D, Z, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
        count d]
      rw [pow_succ, pow_add]
      ring)

def joinF (l r : F d) : F (d+1) :=
  fun x => if x 0 = false then l (fun j => x j.succ) else r (fun j => x j.succ)

def joinE (d : ℕ) : F d × F d ≃ F (d+1) where
  toFun p := joinF p.1 p.2
  invFun f := (fun x => f (Fin.cons false x), fun x => f (Fin.cons true x))
  left_inv := by
    intro p
    ext x <;> simp [joinF]
  right_inv := by
    intro f
    funext x
    change (if x 0 = false then f (Fin.cons false (Fin.tail x)) else
      f (Fin.cons true (Fin.tail x))) = f x
    cases h : x 0 <;> simp [← h, Fin.cons_self_tail]

variable (G : S k → Z k)

noncomputable def H (d i : ℕ) (f : F d → ℚ) :=
  unifAvg (fun p : D k d => f (hybridFunc G d i p.1 p.2))

noncomputable def P (g : A → Z k) (d i : ℕ) (f : F d → ℚ) :=
  unifAvg (fun a : T k d => unifAvg (fun x => f (plugFunc G d i (g x) a)))

lemma zeroTree (d : ℕ) (s : S k) (a : T k d) (x : Bits d) :
    ggmTree G d 0 s a x = ggmEval G d s x := by
  induction d generalizing s with
  | zero => simp [ggmTree, ggmEval]
  | succ d ih => simp only [ggmTree, ggmEval, ih]

lemma Hzero (d : ℕ) (f : F d → ℚ) :
    H G d 0 f = unifAvg (fun s => f (ggmFunc G d s)) := by
  unfold H
  rw [prodAvg]
  have he (s : S k) (a : T k d) : hybridFunc G d 0 s a = ggmFunc G d s := by
    funext x
    simp only [hybridFunc, zeroTree, ggmFunc]
  simp only [he, constAvg]

lemma Hstep (d c : ℕ) (f : F (d+1) → ℚ) :
    H G (d+1) (c+1) f =
      H G d (min c (2^d-1)) (fun l =>
        H G d (c-(2^d-1)) (fun r => f (joinF l r))) := by
  let t (p : D k d × D k d) := f (joinF
    (hybridFunc G d (min c (2^d-1)) p.1.1 p.1.2)
    (hybridFunc G d (c-(2^d-1)) p.2.1 p.2.2))
  have he (s : S k) (a : T k (d+1)) :
      f (hybridFunc G (d+1) (c+1) s a) = t (splitT k d a) := by
    congr 1
    funext x
    simp only [hybridFunc, ggmTree, joinF, splitT, Equiv.ofBijective_apply]
    split <;> rfl
  unfold H
  rw [prodAvg]
  simp only [he, constAvg]
  rw [equivAvg (splitT k d) t, prodAvg]

lemma Hfull (d : ℕ) (f : F d → ℚ) :
    H G d (2^d-1) f = unifAvg f := by
  induction d with
  | zero =>
    rw [show 2^0-1 = 0 by decide, Hzero]
    let e : Bool ≃ F 0 := {
      toFun := fun b _ => b
      invFun := fun y => y (fun _ => false)
      left_inv := fun _ => rfl
      right_inv := by
        intro y
        funext x
        exact congrArg y (Subsingleton.elim _ _) }
    rw [← equivAvg (Fin.consEquiv (n := k) (fun _ => Bool)) (fun s => f (ggmFunc G 0 s)),
      prodAvg, ← equivAvg e f]
    have he (b : Bool) (x : Bits k) :
        ggmFunc G 0 (Fin.consEquiv (n := k) (fun _ => Bool) (b,x)) = e b := by
      funext y
      change ggmEval G 0 (Fin.cons b x) y 0 = b
      simp [ggmEval]
    simp only [he, constAvg]
  | succ d ih =>
    rw [count, Hstep, min_eq_right (by omega), Nat.add_sub_cancel]
    simp only [ih]
    rw [← equivAvg (joinE d) f, prodAvg]
    rfl

variable (g : A → Z k)

lemma Pleft (d c : ℕ) (hc : c < 2^d-1) (f : F (d+1) → ℚ) :
    P G g (d+1) (c+1) f =
      P G g d c (fun l => H G d 0 (fun r => f (joinF l r))) := by
  let t (p : D k d × D k d) := unifAvg (fun x =>
    f (joinF (plugFunc G d c (g x) p.1.2) (ggmFunc G d p.2.1)))
  have he (a : T k (d+1)) :
      unifAvg (fun x => f (plugFunc G (d+1) (c+1) (g x) a)) = t (splitT k d a) := by
    unfold t
    congr 1
    funext x
    congr 1
    funext y
    simp only [plugFunc, ggmPlug, if_pos hc, joinF, ggmFunc, splitT, Equiv.ofBijective_apply]
    split <;> rfl
  unfold P
  simp only [he, Hzero]
  rw [equivAvg (splitT k d) t, prodAvg]
  unfold t
  simp only [prodAvg (A := S k) (B := T k d), constAvg]
  congr 1
  funext a
  exact swapAvg _

lemma Pright (d c : ℕ) (hc : ¬ c < 2^d-1) (f : F (d+1) → ℚ) :
    P G g (d+1) (c+1) f =
      H G d (2^d-1) (fun l => P G g d (c-(2^d-1)) (fun r => f (joinF l r))) := by
  let t (p : D k d × D k d) := unifAvg (fun x =>
    f (joinF (hybridFunc G d (2^d-1) p.1.1 p.1.2)
      (plugFunc G d (c-(2^d-1)) (g x) p.2.2)))
  have he (a : T k (d+1)) :
      unifAvg (fun x => f (plugFunc G (d+1) (c+1) (g x) a)) = t (splitT k d a) := by
    unfold t
    congr 1
    funext x
    congr 1
    funext y
    simp only [plugFunc, ggmPlug, if_neg hc, joinF, hybridFunc, splitT, Equiv.ofBijective_apply]
    split <;> rfl
  unfold P H
  simp only [he]
  rw [equivAvg (splitT k d) t, prodAvg]
  unfold t
  simp only [prodAvg (A := S k) (B := T k d), constAvg]

lemma Proot (d : ℕ) (f : F (d+1) → ℚ) :
    P G g (d+1) 0 f =
      unifAvg (fun x => f (joinF (ggmFunc G d (g x).1) (ggmFunc G d (g x).2))) := by
  have he (a : T k (d+1)) (x : A) :
      plugFunc G (d+1) 0 (g x) a =
        joinF (ggmFunc G d (g x).1) (ggmFunc G d (g x).2) := by
    funext y
    simp only [plugFunc, ggmPlug, joinF, ggmFunc]
    split <;> rfl
  simp only [P, he, constAvg]

lemma Pind (b : ℕ) (hb : b ≤ 1)
    (base : ∀ d (f : F (d+1) → ℚ), P G g (d+1) 0 f = H G (d+1) b f)
    (d i : ℕ) (hi : i < 2^d-1) (f : F d → ℚ) :
    P G g d i f = H G d (i+b) f := by
  induction d generalizing i with
  | zero => simp at hi
  | succ d ih =>
    rw [count] at hi
    cases i with
    | zero => simpa only [zero_add] using base d f
    | succ c =>
      rw [Nat.succ_add, Hstep]
      by_cases hc : c < 2^d-1
      · rw [Pleft G g d c hc, ih c hc, min_eq_left (by omega),
          Nat.sub_eq_zero_of_le (by omega)]
      · rw [Pright G g d c hc, min_eq_right (by omega),
          show c+b-(2^d-1) = c-(2^d-1)+b by omega]
        simp only [ih _ (show c-(2^d-1) < 2^d-1 by omega)]

lemma Pgen (d i : ℕ) (hi : i < 2^d-1) (f : F d → ℚ) :
    P G G d i f = H G d i f := by
  apply Pind G G 0 (by decide) _ d i hi f
  intro n t
  rw [Proot, Hzero]
  congr 1
  funext s
  congr 1
  funext x
  simp only [ggmFunc, ggmEval, joinF]
  split <;> rfl

lemma Punif (d i : ℕ) (hi : i < 2^d-1) (f : F d → ℚ) :
    P G (id : Z k → Z k) d i f = H G d (i+1) f := by
  apply Pind G id 1 (by decide) _ d i hi f
  intro n t
  rw [Proot, prodAvg, Hstep G n 0]
  simp only [Nat.zero_min, Nat.zero_sub, Hzero, id_eq]

lemma extractAvg [Nonempty A] (u v : A → ℚ) :
    ∃ a, |unifAvg u - unifAvg v| ≤ |u a - v a| := by
  have hn : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  suffices h : ∑ _ : A, |unifAvg u - unifAvg v| ≤ ∑ a : A, |u a - v a| by
    obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
    exact ⟨a, ha⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unifAvg,
    ← sub_div, abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne', ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

lemma extractStep (n : ℕ) (hn : 0 < n) (h : ℕ → ℚ) :
    ∃ i : Fin n, |h n - h 0| / (n : ℚ) ≤ |h (i.val+1) - h i.val| := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hl : ∑ _ ∈ Finset.range n, |h n - h 0| / (n : ℚ) ≤
      ∑ i ∈ Finset.range n, |h (i+1) - h i| := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne',
      ← Finset.sum_range_sub h n]
    exact Finset.abs_sum_le_sum_abs _ _
  obtain ⟨i, hi, hi'⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hn.ne') hl
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, hi'⟩

end OMA.Aux_mo_151848

open OMA.S_mo_151848 OMA.Aux_mo_151848

theorem OMA.solution : type_of% @OMA.S_mo_151848.main := by
  intro k m hm G C
  let f : F m → ℚ := fun y => if C y then 1 else 0
  let n := 2^m-1
  have hn : 0 < n := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hz : H G m 0 f = boolProb (fun s => C (ggmFunc G m s)) := Hzero G m f
  have hu : H G m n f = boolProb C := Hfull G m f
  refine ⟨hz, hu, fun i hi => ⟨Pgen G m i hi f, Punif G m i hi f⟩, ?_⟩
  obtain ⟨i, hi⟩ := extractStep n hn (fun j => H G m j f)
  change |H G m n f - H G m 0 f| / (n : ℚ) ≤
    |H G m (i.val+1) f - H G m i.val f| at hi
  rw [hu, hz, ← Punif G m i.val i.isLt f, ← Pgen G m i.val i.isLt f] at hi
  obtain ⟨a, ha⟩ := extractAvg
    (fun a : T k m => boolProb (fun z => C (plugFunc G m i.val z a)))
    (fun a : T k m => boolProb (fun s => C (plugFunc G m i.val (G s) a)))
  have hb := hi.trans ha
  refine ⟨⟨i, a, hb⟩, ?_⟩
  intro δ hC hδ
  refine ⟨i, a, le_trans ?_ hb⟩
  have hzero : boolProb (fun s => C (ggmFunc G m s)) = 0 := by
    simp [boolProb, hC, constAvg]
  rw [hzero, sub_zero]
  exact div_le_div_of_nonneg_right (hδ.trans (le_abs_self _)) (by positivity)
