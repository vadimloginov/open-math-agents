import OMAStatements.S_mo_448515
import Mathlib

-- Problem: mo-448515
-- Upstream: https://mathoverflow.net/questions/448515
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_448515
open OMA.S_mo_448515

lemma finSum_eq {n : Nat} (f : Fin n → Int) : finSumInt f = ∑ k, f k := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]

abbrev d {r m : Nat} (Φ : FiniteRootSystem r m) (a : Fin r → Int) (i : Fin m) :=
  intDot a (Φ.root i)

lemma d_lin {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (A B : Int) (i : Fin m) :
    d Φ (fun k => A * a k + B * b k) i = A * d Φ a i + B * d Φ b i := by
  simp only [d, intDot, finSum_eq, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

lemma d_neg_root {r m : Nat} (Φ : FiniteRootSystem r m) (a : Fin r → Int)
    {i j : Fin m} (h : ∀ k, Φ.root j k = - Φ.root i k) :
    d Φ a j = - d Φ a i := by
  simp [d, intDot, finSum_eq, h, Finset.sum_neg_distrib]

lemma same_assoc {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : SameParabolic Φ a b) : Associate Φ a b := by
  intro i
  obtain ⟨j, hj⟩ := Φ.negClosed i
  have h1 := h i
  have h2 := h j
  change (0 ≤ d Φ a i ↔ 0 ≤ d Φ b i) at h1
  change (0 ≤ d Φ a j ↔ 0 ≤ d Φ b j) at h2
  rw [d_neg_root Φ a hj, d_neg_root Φ b hj] at h2
  change d Φ a i = 0 ↔ d Φ b i = 0
  omega

lemma reverse_cross {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) (hn : ¬ SameParabolic Φ a b) :
    ∃ i, 0 < d Φ a i ∧ d Φ b i < 0 := by
  classical
  unfold SameParabolic at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  change (0 ≤ d Φ a i ∧ ¬ 0 ≤ d Φ b i) ∨ (¬ 0 ≤ d Φ a i ∧ 0 ≤ d Φ b i) at hi
  have hz := h i
  change d Φ a i = 0 ↔ d Φ b i = 0 at hz
  by_cases hp : 0 < d Φ a i
  · exact ⟨i, hp, by omega⟩
  · obtain ⟨j, hj⟩ := Φ.negClosed i
    refine ⟨j, ?_, ?_⟩
    · rw [d_neg_root Φ a hj]; omega
    · rw [d_neg_root Φ b hj]; omega

lemma crossing {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) (hn : ¬ SameParabolic Φ a b) :
    ∃ (q : Fin r → Int) (A B : Int), 0 < A ∧ 0 < B ∧
      (∀ i, d Φ q i = A * d Φ a i + B * d Φ b i) ∧
      (∀ i, 0 ≤ d Φ a i → 0 ≤ d Φ q i) ∧
      (∀ i, d Φ a i ≤ 0 → d Φ q i ≤ 0) ∧
      ∃ i, 0 < d Φ a i ∧ d Φ b i < 0 ∧ d Φ q i = 0 := by
  classical
  obtain ⟨i, hi₁, hi₂⟩ := reverse_cross Φ a b h hn
  let s := Finset.univ.filter (fun j => 0 < d Φ a j ∧ d Φ b j < 0)
  have hs : s.Nonempty := ⟨i, by simp [s, hi₁, hi₂]⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s
    (fun k => (d Φ a k : Rat) / (-(d Φ b k : Rat))) hs
  have hj' : 0 < d Φ a j ∧ d Φ b j < 0 := by simpa [s] using hj
  let A := - d Φ b j
  let B := d Φ a j
  let q := fun k => A * a k + B * b k
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := hj'.1
  have hq (k : Fin m) : d Φ q k = A * d Φ a k + B * d Φ b k :=
    d_lin Φ a b A B k
  have hp (k : Fin m) (hk : 0 ≤ d Φ a k) : 0 ≤ d Φ q k := by
    rw [hq]
    by_cases hz : d Φ a k = 0
    · have hk' : d Φ b k = 0 := (h k).mp hz
      simp [hz, hk']
    by_cases hb : 0 ≤ d Φ b k
    · exact add_nonneg (mul_nonneg hA.le hk) (mul_nonneg hB.le hb)
    · have hb' : d Φ b k < 0 := lt_of_not_ge hb
      have hk' : 0 < d Φ a k := lt_of_le_of_ne hk (Ne.symm hz)
      have hm := hmin k (by simp [s, hk', hb'])
      have hjq : (0 : Rat) < -(d Φ b j : Rat) := by exact_mod_cast (show 0 < - d Φ b j by omega)
      have hkq : (0 : Rat) < -(d Φ b k : Rat) := by exact_mod_cast (show 0 < - d Φ b k by omega)
      have hm' := (div_le_div_iff₀ hjq hkq).mp hm
      have hm'' : d Φ a j * (- d Φ b k) ≤ d Φ a k * (- d Φ b j) := by exact_mod_cast hm'
      dsimp [A, B]
      linarith only [hm'']
  refine ⟨q, A, B, hA, hB, hq, hp, ?_, j, hj'.1, hj'.2, ?_⟩
  · intro k hk
    obtain ⟨l, hl⟩ := Φ.negClosed k
    have hl' := hp l (by rw [d_neg_root Φ a hl]; omega)
    rw [d_neg_root Φ q hl] at hl'
    omega
  · rw [hq]
    dsimp [A, B]
    ring


lemma assoc_symm {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) : Associate Φ b a := fun i => (h i).symm

lemma assoc_trans {r m : Nat} (Φ : FiniteRootSystem r m) (a b c : Fin r → Int)
    (h : Associate Φ a b) (h' : Associate Φ b c) : Associate Φ a c :=
  fun i => (h i).trans (h' i)

lemma common_borel {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) (rho : Fin r → Int) (hr : IsBorel Φ rho)
    (ha : ParabolicSub Φ rho a) (hb : ParabolicSub Φ rho b) : SameParabolic Φ a b := by
  by_contra hn
  obtain ⟨i, hi, hj⟩ := reverse_cross Φ a b h hn
  have hri := hr i
  change d Φ rho i ≠ 0 at hri
  by_cases hh : 0 ≤ d Φ rho i
  · have := hb i hh
    change 0 ≤ d Φ b i at this
    omega
  · obtain ⟨j, hj'⟩ := Φ.negClosed i
    have hneg := d_neg_root Φ rho hj'
    have hjj : 0 ≤ d Φ rho j := by omega
    have := ha j hjj
    change 0 ≤ d Φ a j at this
    rw [d_neg_root Φ a hj'] at this
    omega

lemma submaximal {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) (ha : IsSubmaximal Φ a) :
    SameParabolic Φ a b ∨ Opposite Φ a b := by
  by_cases hn : SameParabolic Φ a b
  · exact Or.inl hn
  right
  obtain ⟨q, A, B, hA, hB, hq, hp, hm, i, hi, hib, hiq⟩ := crossing Φ a b h hn
  have hs : ParabolicSub Φ a q := hp
  have hnot : ¬ SameParabolic Φ a q := by
    intro he
    obtain ⟨j, hj⟩ := Φ.negClosed i
    have hjq : 0 ≤ d Φ q j := by rw [d_neg_root Φ q hj, hiq]; omega
    have hja := (he j).mpr hjq
    change 0 ≤ d Φ a j at hja
    rw [d_neg_root Φ a hj] at hja
    omega
  have hall := (ha.2 q hs).resolve_left hnot
  have hz (j : Fin m) : d Φ q j = 0 := by
    obtain ⟨k, hk⟩ := Φ.negClosed j
    have h1 : 0 ≤ d Φ q j := hall j
    have h2 : 0 ≤ d Φ q k := hall k
    rw [d_neg_root Φ q hk] at h2
    omega
  refine ⟨h, ?_⟩
  intro j
  change (0 ≤ d Φ a j ∧ 0 ≤ d Φ b j) ↔ d Φ a j = 0
  have he := hq j
  rw [hz j] at he
  constructor
  · rintro ⟨ha', hb'⟩
    have h1 := mul_nonneg hB.le hb'
    by_contra hn'
    have h2 := mul_pos hA (lt_of_le_of_ne ha' (Ne.symm hn'))
    omega
  · intro ha'
    have hb' : d Φ b j = 0 := (h j).mp ha'
    omega

lemma levi_test {r m : Nat} (Φ : FiniteRootSystem r m) (a : Fin r → Int)
    (i : Fin m) :
    (parabolicSet Φ a i ∧ ∃ j, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ a j)
      ↔ leviSet Φ a i := by
  constructor
  · rintro ⟨hi, j, hj, hja⟩
    change 0 ≤ d Φ a i at hi
    change 0 ≤ d Φ a j at hja
    rw [d_neg_root Φ a hj] at hja
    change d Φ a i = 0
    omega
  · intro hi
    change d Φ a i = 0 at hi
    obtain ⟨j, hj⟩ := Φ.negClosed i
    refine ⟨?_, j, hj, ?_⟩
    · change 0 ≤ d Φ a i
      omega
    · change 0 ≤ d Φ a j
      rw [d_neg_root Φ a hj]
      omega

lemma step {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) (hn : ¬ SameParabolic Φ a b) :
    ∃ c, SomewhatOpposite Φ a c ∧ StrictIntersectionGrow Φ b a c := by
  classical
  obtain ⟨q, A, B, hA, hB, hq, hp, hm, i, hi, hib, hiq⟩ := crossing Φ a b h hn
  let N : Int := 1 + ∑ j : Fin m, |d Φ b j|
  have hN (j : Fin m) : |d Φ b j| < N := by
    have hs : |d Φ b j| ≤ ∑ k : Fin m, |d Φ b k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (d Φ b k)) (Finset.mem_univ j)
    dsimp [N]
    omega
  have hNp : 0 < N := lt_of_le_of_lt (abs_nonneg _) (hN i)
  let c : Fin r → Int := fun k => N * q k + 1 * b k
  have hc (j : Fin m) : d Φ c j = N * d Φ q j + d Φ b j := by
    rw [show d Φ c j = N * d Φ q j + 1 * d Φ b j from d_lin Φ q b N 1 j]
    ring
  have hcpos (j : Fin m) (hj : 0 < d Φ q j) : 0 < d Φ c j := by
    have hh : N ≤ N * d Φ q j := by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ d Φ q j by omega) hNp.le
    have hab := neg_abs_le (d Φ b j)
    have hn' := hN j
    rw [hc j]
    omega
  have hcneg (j : Fin m) (hj : d Φ q j < 0) : d Φ c j < 0 := by
    have hh : N * d Φ q j ≤ -N := by
      simpa using mul_le_mul_of_nonneg_left (show d Φ q j ≤ -1 by omega) hNp.le
    have hab := le_abs_self (d Φ b j)
    have hn' := hN j
    rw [hc j]
    omega
  have hcz (j : Fin m) (hj : d Φ q j = 0) : d Φ c j = d Φ b j := by simp [hc, hj]
  have hzero (j : Fin m) : d Φ a j = 0 ↔ d Φ b j = 0 := h j
  have hassoc : Associate Φ a c := by
    intro j
    change d Φ a j = 0 ↔ d Φ c j = 0
    have he := hzero j
    constructor
    · intro hj
      have hb := he.mp hj
      simp [hc, hq, hj, hb]
    · intro hj
      have hqz : d Φ q j = 0 := by
        rcases lt_trichotomy (d Φ q j) 0 with hh | hh | hh
        · have := hcneg j hh
          omega
        · exact hh
        · have := hcpos j hh
          omega
      exact he.mpr ((hcz j hqz).symm.trans hj)
  refine ⟨c, ⟨hassoc, q, hp, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    change 0 ≤ d Φ c j at hj
    change 0 ≤ d Φ q j
    by_contra hneg
    have := hcneg j (by omega)
    omega
  · intro j hj
    change d Φ q j = 0 at hj
    change (0 ≤ d Φ a j ∧ 0 ≤ d Φ c j) ↔ d Φ a j = 0
    have he := hq j
    rw [hj] at he
    rw [hcz j hj]
    constructor
    · rintro ⟨ha', hb'⟩
      have h1 := mul_nonneg hB.le hb'
      by_contra hn'
      have h2 := mul_pos hA (lt_of_le_of_ne ha' (Ne.symm hn'))
      omega
    · intro hz
      have hb := (hzero j).mp hz
      omega
  · intro j hj
    change (0 ≤ d Φ a j ∧ 0 ≤ d Φ b j) at hj
    change (0 ≤ d Φ c j ∧ 0 ≤ d Φ b j)
    have hqj := hp j hj.1
    refine ⟨?_, hj.2⟩
    rcases hqj.eq_or_lt with hqj | hqj
    · rw [hcz j hqj.symm]
      exact hj.2
    · exact (hcpos j hqj).le
  · obtain ⟨j, hj⟩ := Φ.negClosed i
    have ha' := d_neg_root Φ a hj
    have hb' := d_neg_root Φ b hj
    have hq' := d_neg_root Φ q hj
    have hqz : d Φ q j = 0 := by omega
    have hc' := hcz j hqz
    refine ⟨j, ?_⟩
    change ¬ (0 ≤ d Φ a j ∧ 0 ≤ d Φ b j) ∧ (0 ≤ d Φ c j ∧ 0 ≤ d Φ b j)
    omega


lemma chain_exists {r m : Nat} (Φ : FiniteRootSystem r m) (a b : Fin r → Int)
    (h : Associate Φ a b) :
    ∃ chain : List (Fin r → Int),
      chain.head? = some a ∧
      (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last b) ∧
      (∀ lam ∈ chain, Associate Φ a lam) ∧
      SomewhatOppositeChain Φ b chain := by
  classical
  let rem (x : Fin r → Int) := Finset.univ.filter
    (fun i : Fin m => ¬ (parabolicSet Φ x i ∧ parabolicSet Φ b i))
  have aux (n : Nat) : ∀ x : Fin r → Int, Associate Φ x b → (rem x).card = n →
      ∃ chain : List (Fin r → Int),
        chain.head? = some x ∧
        (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last b) ∧
        (∀ lam ∈ chain, Associate Φ x lam) ∧
        SomewhatOppositeChain Φ b chain := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases he : SameParabolic Φ x b
      · refine ⟨[x], rfl, ⟨x, rfl, he⟩, ?_, trivial⟩
        intro lam hlam
        simp only [List.mem_singleton] at hlam
        subst lam
        exact fun _ => Iff.rfl
      obtain ⟨c, hOpp, hg⟩ := step Φ x b hx he
      have hs : rem c ⊂ rem x := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro i hi
          simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact fun hh => hi (hg.1 i hh)
        · obtain ⟨i, hix, hic⟩ := hg.2
          intro heq
          have him : i ∈ rem x := by
            simpa only [rem, Finset.mem_filter, Finset.mem_univ, true_and] using hix
          rw [← heq] at him
          simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at him
          exact him hic
      have hlt : (rem c).card < n := hn ▸ Finset.card_lt_card hs
      have hcb := assoc_trans Φ c x b (assoc_symm Φ x c hOpp.1) hx
      obtain ⟨chain, hh, hl, hmem, hc⟩ := ih (rem c).card hlt c hcb rfl
      obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp hh
      refine ⟨x :: c :: rest, rfl, ?_, ?_, ?_⟩
      · simpa only [List.getLast?_cons_cons] using hl
      · intro lam hlam
        rcases List.mem_cons.mp hlam with rfl | hm
        · exact fun _ => Iff.rfl
        · exact assoc_trans Φ x c lam hOpp.1 (hmem lam hm)
      · exact ⟨hOpp, hg, hc⟩
  exact aux (rem a).card a h rfl

lemma chain_assoc {r m : Nat} (Φ : FiniteRootSystem r m)
    (chain : List (Fin r → Int)) (a b : Fin r → Int)
    (hh : chain.head? = some a) (hl : chain.getLast? = some b)
    (hc : AnySomewhatOppositeChain Φ chain) : Associate Φ a b := by
  induction chain generalizing a b with
  | nil => simp at hh
  | cons x xs ih =>
    have hax : x = a := by simpa using hh
    subst x
    cases xs with
    | nil =>
      have hab : a = b := by simpa using hl
      subst b
      exact fun _ => Iff.rfl
    | cons y ys =>
      change SomewhatOpposite Φ a y ∧ AnySomewhatOppositeChain Φ (y :: ys) at hc
      rw [List.getLast?_cons_cons] at hl
      exact assoc_trans Φ a y b hc.1.1 (ih y b rfl hl hc.2)

def sys : FiniteRootSystem 3 6 where
  root := a2Root
  nonzero := by decide
  negClosed := by decide

lemma d_sys (a : Fin 3 → Int) :
    d sys a 0 = a 0 - a 1 ∧
    d sys a 1 = a 0 - a 2 ∧
    d sys a 2 = a 1 - a 2 ∧
    d sys a 3 = a 1 - a 0 ∧
    d sys a 4 = a 2 - a 0 ∧
    d sys a 5 = a 2 - a 1 := by
  simp [d, sys, intDot, finSumInt, a2Root, Fin.last, Fin.castSucc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring


lemma not_somewhat : ¬ SomewhatOpposite sys a2Borel1 a2Borel2 := by
  rintro ⟨_, q, h1, h2, h3⟩
  have h0 := h1 0 (by unfold parabolicSet; decide)
  have h3' := h2 3 (by unfold parabolicSet; decide)
  have h1' := h1 1 (by unfold parabolicSet; decide)
  have h4 := h2 4 (by unfold parabolicSet; decide)
  change 0 ≤ d sys q 0 at h0
  change 0 ≤ d sys q 3 at h3'
  change 0 ≤ d sys q 1 at h1'
  change 0 ≤ d sys q 4 at h4
  obtain ⟨e0,e1,e2,e3,e4,_⟩ := d_sys q
  have hz : leviSet sys q 2 := by
    change d sys q 2 = 0
    omega
  have hc := (h3 2 hz).mp ⟨by unfold parabolicSet; decide, by unfold parabolicSet; decide⟩
  exact (show ¬ leviSet sys a2Borel1 2 by unfold leviSet; decide) hc

def mid : Fin 3 → Int := fun k => if k = 0 then 1 else if k = 1 then 2 else 0
def qmid : Fin 3 → Int := fun k => if k = 1 then 1 else 0

lemma concrete_assoc : Associate sys a2Borel1 a2Borel2 := by
  unfold Associate leviSet
  decide

lemma concrete_ne : ¬ SameParabolic sys a2Borel1 a2Borel2 := by
  unfold SameParabolic parabolicSet
  decide

lemma concrete_not_opp : ¬ Opposite sys a2Borel1 a2Borel2 := by
  unfold OMA.S_mo_448515.Opposite Associate leviSet parabolicSet
  decide

lemma concrete_step1 : SomewhatOpposite sys a2Borel1 mid := by
  refine ⟨?_, a2MaxParabolic, ?_, ?_, ?_⟩
  · unfold Associate leviSet
    decide
  · unfold ParabolicSub parabolicSet
    decide
  · unfold ParabolicSub parabolicSet
    decide
  · unfold leviSet parabolicSet
    decide

lemma concrete_step2 : SomewhatOpposite sys mid a2Borel2 := by
  refine ⟨?_, qmid, ?_, ?_, ?_⟩
  · unfold Associate leviSet
    decide
  · unfold ParabolicSub parabolicSet
    decide
  · unfold ParabolicSub parabolicSet
    decide
  · unfold leviSet parabolicSet
    decide

lemma concrete_not_assoc : ¬ Associate sys a2Borel1 a2MaxParabolic := by
  unfold Associate leviSet
  decide

end OMA.Aux_mo_448515

open OMA.S_mo_448515 OMA.Aux_mo_448515 in
theorem OMA.solution : type_of% @OMA.S_mo_448515.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r m Φ a b h
    refine ⟨common_borel Φ a b h, submaximal Φ a b h, ?_⟩
    intro q _ i _
    rw [levi_test Φ a i, levi_test Φ b i]
    exact h i
  · exact fun Φ a b h => chain_exists Φ a b h
  · refine ⟨sys, rfl, concrete_assoc, concrete_ne, concrete_not_opp,
      not_somewhat, mid, concrete_step1, concrete_step2, concrete_not_assoc, ?_⟩
    intro chain hh hl hc
    obtain ⟨last, hl, he⟩ := hl
    exact concrete_not_assoc (assoc_trans sys a2Borel1 last a2MaxParabolic
      (chain_assoc sys chain a2Borel1 last hh hl hc)
      (same_assoc sys last a2MaxParabolic he))
