import OMAStatements.S_hao_zhu_oriented_path_cnsf
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

-- ID: hao-zhu-oriented-path-cnsf
-- UTC: 2026-12-23T19:32:34Z
-- SHA: 926d1343a0dac208b58f32b805b2423f7e87d7cd
-- Model: GPT-6

open OMA.S_hao_zhu_oriented_path_cnsf

theorem OMA.partial_1 {n : ℕ} (o k : Fin n → Bool) :
    (composition o k).length + (Finset.univ.filter (fun i => k i = true)).card = n + 1 := by
  classical
  have hz : IsStart k 0 := fun _ _ => Nat.zero_le _
  have hs (i : Fin n) : IsStart k i.succ ↔ k i ≠ true := by
    constructor
    · intro h hi
      have hh := h i.castSucc (by
        intro j hj hj'
        have : j = i := Fin.ext (by simp at hj hj'; omega)
        exact this.symm ▸ hi)
      simp at hh
    · intro h v hv
      by_contra ht
      exact h (hv i (by simp at ht ⊢; omega) (by simp))
  let l := List.ofFn (fun i : Fin n => i)
  have hn : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hu : l.toFinset = Finset.univ := by ext; simp [l, List.mem_ofFn]
  have he : List.ofFn (fun i : Fin n => i.succ) = l.map Fin.succ := by
    simp [l, List.map_ofFn, Function.comp_def]
  simp only [composition, List.length_map, List.length_mergeSort]
  rw [List.ofFn_succ, he, List.filter_cons, if_pos (decide_eq_true hz),
    List.filter_map, List.length_cons, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter, hu]
  simp only [Function.comp_apply, decide_eq_true_eq, hs]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => k i = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [ne_eq]
  omega

theorem OMA.partial_2 {n : ℕ} (o : Fin n → Bool) (p : List ℕ) :
    coeff o p = (-1 : ℤ) ^ (n + 1 - p.length) *
      (Finset.univ.filter (fun k => composition o k = p)).card := by
  classical
  unfold coeff
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr (s₂ := Finset.univ.filter (fun k => composition o k = p))
    (g := fun _ => (-1 : ℤ) ^ (n + 1 - p.length)) rfl (by
      intro k hk
      have h := OMA.partial_1 o k
      rw [(Finset.mem_filter.mp hk).2] at h
      congr 1
      omega)]
  simp [mul_comm]

theorem OMA.partial_3 {n m : ℕ} (a : Fin n → Bool) (b : Fin m → Bool)
    (h : ∀ p, coeff a p = coeff b p) :
    n = m ∧ ∀ p : List ℕ,
      (Finset.univ.filter (fun k => composition a k = p)).card =
      (Finset.univ.filter (fun k => composition b k = p)).card := by
  classical
  have bound {r s : ℕ} (x : Fin r → Bool) (y : Fin s → Bool)
      (e : ∀ p, coeff x p = coeff y p) : r ≤ s := by
    let k : Fin r → Bool := fun _ => false
    let p := composition x k
    have hl : p.length = r + 1 := by simpa [k, p] using OMA.partial_1 x k
    have hx : coeff x p ≠ 0 := by
      rw [OMA.partial_2]
      have hp : 0 < (Finset.univ.filter (fun t => composition x t = p)).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
    rw [e, OMA.partial_2] at hx
    have hy : 0 < (Finset.univ.filter (fun t => composition y t = p)).card := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz] at hx
      simp at hx
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hy
    have ht' := OMA.partial_1 y t
    rw [(Finset.mem_filter.mp ht).2] at ht'
    omega
  have eq := Nat.le_antisymm (bound a b h) (bound b a (fun p => (h p).symm))
  subst m
  refine ⟨rfl, fun p => ?_⟩
  have ep := h p
  rw [OMA.partial_2, OMA.partial_2] at ep
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) ep

/- At cut i, x i records a forward arrow and y i records a backward
arrow at the reflected cut. L counts one-cut outputs. For two cuts,
the middle block can have degree 0, 2 or -2. These give respectively
the three terms of T. An equal pair of outer sizes occurs just once. -/
theorem OMA.partial_4 (N : ℕ) (x y u v : ℕ → ℤ)
    (bits : ∀ i, x i ^ 2 = x i ∧ y i ^ 2 = y i ∧ u i ^ 2 = u i ∧ v i ^ 2 = v i) :
    let L := fun (f g : ℕ → ℤ) i => f i + g i
    let P := fun (f g : ℕ → ℤ) i j => f i * g j + g i * f j
    let T := fun (f g : ℕ → ℤ) (a b c : ℕ) =>
      L f g a - P f g a c +
      (if b > c then P f g b c else if b = c then f b * g b else 0) +
      (if a > b then 2 - L f g a - L f g b + P f g a b
       else if a = b then (1 - f a) * (1 - g a) else 0)
    (∀ i, 0 < i → i < N → L x y i = L u v i) →
    (∀ a b c, 0 < a → 0 < b → 0 < c → a + b + c = N → T x y a b c = T u v a b c) →
    (∀ i, 0 < i → 2*i ≤ N → x i = u i ∧ y i = v i) ∨
    (∀ i, 0 < i → 2*i ≤ N → x i = v i ∧ y i = u i) := by
  intro L P T hL hT
  have diag (i : ℕ) (hi : 0 < i) (hi' : i < N) : x i * y i = u i * v i := by
    obtain ⟨a,b,c,d⟩ := bits i
    have e := congrArg (fun z : ℤ => z^2) (hL i hi hi')
    dsimp [L] at e
    nlinarith
  have sorted (a b c : ℕ) (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
      (hs : a + b + c = N) :
      P x y a c = P u v a c ∧ P x y a b = P u v a b ∧ P x y b c = P u v b c := by
    have A := hL a ha (by omega)
    have B := hL b (by omega) (by omega)
    have C := hL c (by omega) (by omega)
    have da := diag a ha (by omega)
    have db := diag b (by omega) (by omega)
    have dc := diag c (by omega) (by omega)
    have e := hT a b c ha (by omega) (by omega) hs
    have f := hT b c a (by omega) (by omega) ha (by omega)
    have g := hT b a c (by omega) ha (by omega) (by omega)
    rcases ab.eq_or_lt with rfl | ab <;> rcases bc.eq_or_lt with rfl | bc <;>
      simp only [T, L, P, gt_iff_lt, lt_self_iff_false, if_false, if_true] at * <;>
      (repeat' first | rw [if_pos (by omega)] at e | rw [if_neg (by omega)] at e |
                       rw [if_pos (by omega)] at f | rw [if_neg (by omega)] at f |
                       rw [if_pos (by omega)] at g | rw [if_neg (by omega)] at g) <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [A,B,C,da,db,dc,e,f,g]
  have pair (i j : ℕ) (hi : 0 < i) (hi' : 2*i ≤ N) (hj : 0 < j) (hj' : 2*j ≤ N) :
      P x y i j = P u v i j := by
    wlog ij : i ≤ j generalizing i j
    · have h := this j i hj hj' hi hi' (by omega)
      dsimp [P] at *
      linarith
    by_cases h : i = j
    · subst j
      dsimp [P]
      linarith [diag i hi (by omega)]
    let k := N - (i+j)
    by_cases hk : k ≤ i
    · exact (sorted k i j (by omega) hk ij (by omega)).2.2
    by_cases hk' : k ≤ j
    · exact (sorted i k j hi (by omega) hk' (by omega)).1
    exact (sorted i j k hi ij (by omega) (by omega)).2.1
  have either (i : ℕ) (hi : 0 < i) (hi' : 2*i ≤ N) :
      (x i = u i ∧ y i = v i) ∨ (x i = v i ∧ y i = u i) := by
    have h := hL i hi (by omega)
    dsimp [L] at h
    have p : (x i - u i) * (x i - v i) = 0 := by
      linear_combination x i * h - diag i hi (by omega)
    rcases mul_eq_zero.mp p with e | e
    · left; omega
    · right; omega
  by_cases hh : ∀ i, 0 < i → 2*i ≤ N → x i = u i ∧ y i = v i
  · exact Or.inl hh
  push Not at hh
  obtain ⟨i,hi,hi',hne⟩ := hh
  obtain ⟨ei,fi⟩ := (either i hi hi').resolve_left (by tauto)
  right
  intro j hj hj'
  rcases either j hj hj' with ⟨ej,fj⟩ | he
  · have h := pair i j hi hi' hj hj'
    dsimp [P] at h
    rw [ei,fi,ej,fj] at h
    have p : (u i - v i) * (u j - v j) = 0 := by linarith
    rcases mul_eq_zero.mp p with h | h <;> omega
  · exact he

/- This reduces the conjecture to counting compositions obtained by
deleting one and two edges. Still needed: prove the two counting
identities below from the component degrees and mergeSort ordering. -/
theorem OMA.partial_5
    (counts : ∀ (n : ℕ) (o : Fin n → Bool),
      let N := n + 1
      let x := fun i : ℕ => if h : i-1 < n then (if o ⟨i-1,h⟩ then (1:ℤ) else 0) else 0
      let y := fun i : ℕ => 1 - x (N-i)
      let M := fun p : List ℕ => ((Finset.univ.filter (fun k => composition o k = p)).card : ℤ)
      let L := fun i => x i + y i
      let P := fun i j => x i * y j + y i * x j
      (∀ i, 0 < i → i < N → M [i,N-i] = L i) ∧
      (∀ a b c, 0 < a → 0 < b → 0 < c → a+b+c=N →
        M [a,b,c] = L a - P a c +
          (if b > c then P b c else if b = c then x b * y b else 0) +
          (if a > b then 2 - L a - L b + P a b
           else if a = b then (1 - x a) * (1 - y a) else 0))) :
    type_of% @OMA.S_hao_zhu_oriented_path_cnsf.main := by
  intro n m l r h
  obtain ⟨he,hc⟩ := OMA.partial_3 l r h
  subst m
  let N := n+1
  let X := fun (o : Fin n → Bool) (i : ℕ) =>
    if h : i-1 < n then (if o ⟨i-1,h⟩ then (1:ℤ) else 0) else 0
  let Y := fun (o : Fin n → Bool) (i : ℕ) => 1 - X o (N-i)
  have bit (o : Fin n → Bool) (i : ℕ) : X o i ^ 2 = X o i := by
    unfold X
    split_ifs <;> norm_num
  have bit' (o : Fin n → Bool) (i : ℕ) : Y o i ^ 2 = Y o i := by
    unfold Y
    linear_combination bit o (N-i)
  have recov := OMA.partial_4 N (X l) (Y l) (X r) (Y r)
    (fun i => ⟨bit l i, bit' l i, bit r i, bit' r i⟩)
    (fun i hi hi' => ((counts n l).1 i hi hi').symm.trans <|
      (congrArg (Nat.cast : ℕ → ℤ) (hc [i,N-i])).trans ((counts n r).1 i hi hi'))
    (fun a b c ha hb hc' hs => ((counts n l).2 a b c ha hb hc' hs).symm.trans <|
      (congrArg (Nat.cast : ℕ → ℤ) (hc [a,b,c])).trans ((counts n r).2 a b c ha hb hc' hs))
  have evalX (o : Fin n → Bool) (i : Fin n) : X o (i.val+1) = if o i then 1 else 0 := by
    simp [X, i.isLt]
  rcases recov with same | flip
  · have eq : l = r := by
      funext i
      have e : X l (i.val+1) = X r (i.val+1) := by
        by_cases hi : 2*(i.val+1) ≤ N
        · exact (same _ (by omega) hi).1
        have h' := (same (N-(i.val+1)) (by omega) (by omega)).2
        unfold Y at h'
        rw [show N-(N-(i.val+1)) = i.val+1 by omega] at h'
        omega
      rw [evalX,evalX] at e
      cases hl : l i <;> cases hr : r i <;> simp_all only [Bool.false_eq_true, if_true, if_false, zero_ne_one, one_ne_zero]
    subst r
    exact ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  · have eq (i : Fin n) : l i = !(r i.rev) := by
      have er : i.rev.val+1 = N-(i.val+1) := by simp [Fin.val_rev, N]; omega
      have e : X l (i.val+1) = 1 - X r (i.rev.val+1) := by
        rw [er]
        by_cases hi : 2*(i.val+1) ≤ N
        · exact (flip _ (by omega) hi).1
        have h' := (flip (N-(i.val+1)) (by omega) (by omega)).2
        unfold Y at h'
        rw [show N-(N-(i.val+1)) = i.val+1 by omega] at h'
        omega
      rw [evalX,evalX] at e
      cases hl : l i <;> cases hr : r i.rev <;> simp [hl,hr] at e ⊢
    refine ⟨Fin.revPerm, fun u v => ?_⟩
    change Arrow l u v ↔ Arrow r u.rev v.rev
    have step (i : Fin n) :
        (if l i then u.val = i.val ∧ v.val = i.val + 1 else v.val = i.val ∧ u.val = i.val + 1) ↔
        (if r i.rev then u.rev.val = i.rev.val ∧ v.rev.val = i.rev.val + 1
        else v.rev.val = i.rev.val ∧ u.rev.val = i.rev.val + 1) := by
      rw [eq]
      cases r i.rev <;> simp [Fin.val_rev] <;> omega
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.rev,(step i).mp hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.rev,(step i.rev).mpr (by simpa only [Fin.rev_rev] using hi)⟩
