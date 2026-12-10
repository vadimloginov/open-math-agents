import OMAStatements.S_mo_44555
import Mathlib

-- Problem: mo-44555
-- Upstream: https://mathoverflow.net/questions/44555
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_44555
open OMA.S_mo_44555

theorem sumNat_eq (f : Nat → Int) : ∀ n, sumNat f n = ∑ i ∈ Finset.range n, f i
  | 0 => by simp [sumNat]
  | n + 1 => by rw [sumNat, sumNat_eq f n, Finset.sum_range_succ]

theorem powInt_eq (a : Int) : ∀ n, powInt a n = a ^ n
  | 0 => by simp [powInt]
  | n + 1 => by rw [powInt, powInt_eq a n, pow_succ, mul_comm]

theorem ev (N : Nat) (p : Poly2) (c d : Int) :
    evalBound N p c d = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, p i j * c ^ i * d ^ j := by
  simp only [evalBound, sumNat_eq, powInt_eq]

theorem bmono {N M : Nat} {p : Poly2} (h : Bounded N p) (hNM : N ≤ M) : Bounded M p :=
  fun i j hij => h i j (by omega)

theorem ev_mono {N M : Nat} {p : Poly2} (h : Bounded N p) (hNM : N ≤ M) (c d : Int) :
    evalBound M p c d = evalBound N p c d := by
  rw [ev, ev]
  symm
  rw [Finset.sum_subset (Finset.range_mono hNM)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_subset (Finset.range_mono hNM)]
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [h i j (Or.inr hj)]; ring
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    apply Finset.sum_eq_zero
    intro j _
    rw [h i j (Or.inl hi)]; ring

theorem ev_indep {N M : Nat} {p : Poly2} (h : Bounded N p) (h' : Bounded M p) (c d : Int) :
    evalBound M p c d = evalBound N p c d := by
  rw [← ev_mono h (le_max_left N M), ← ev_mono h' (le_max_right N M)]

theorem bX {N : Nat} {p : Poly2} (h : Bounded N p) : Bounded (N + 1) (mulX p) := by
  intro i j hij
  cases i with
  | zero => rfl
  | succ i => simp only [mulX]; exact h i j (by omega)

theorem bY {N : Nat} {p : Poly2} (h : Bounded N p) : Bounded (N + 1) (mulY p) := by
  intro i j hij
  cases j with
  | zero => rfl
  | succ j => simp only [mulY]; exact h i j (by omega)

theorem bNeg {N : Nat} {p : Poly2} (h : Bounded N p) : Bounded N (pNeg p) := by
  intro i j hij; simp [pNeg, h i j hij]

theorem ev_neg (N : Nat) (p : Poly2) (c d : Int) :
    evalBound N (pNeg p) c d = - evalBound N p c d := by
  rw [ev, ev]; simp [pNeg, Finset.sum_neg_distrib]

theorem ev_X {N : Nat} {p : Poly2} (h : Bounded N p) (c d : Int) :
    evalBound (N + 1) (mulX p) c d = c * evalBound N p c d := by
  rw [ev, ev, Finset.sum_range_succ', Finset.mul_sum]
  simp only [mulX, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_range_succ, h i N (Or.inr le_rfl), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ev_Y {N : Nat} {p : Poly2} (h : Bounded N p) (c d : Int) :
    evalBound (N + 1) (mulY p) c d = d * evalBound N p c d := by
  rw [ev, ev, Finset.sum_range_succ, Finset.mul_sum]
  have hlast : ∑ j ∈ Finset.range (N + 1), mulY p N j * c ^ N * d ^ j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    cases j with
    | zero => simp [mulY]
    | succ j => simp only [mulY]; rw [h N j (Or.inl le_rfl)]; ring
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [mulY, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ev00 {N : Nat} (p : Poly2) (hN : 1 ≤ N) : evalBound N p 0 0 = p 0 0 := by
  rw [ev, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; simp at h; omega
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
  · intro h; simp at h; omega

theorem mem_iff (c d : Int) (p : Poly2) {N : Nat} (h : Bounded N p) :
    inPointIdeal c d p ↔ evalBound N p c d = 0 := by
  constructor
  · rintro ⟨M, hM, he⟩; rw [ev_indep hM h]; exact he
  · intro he; exact ⟨N, h, he⟩

theorem mem00 (p : Poly2) : inPointIdeal 0 0 p ↔ FinSupp2 p ∧ p 0 0 = 0 := by
  constructor
  · rintro ⟨N, hN, he⟩
    refine ⟨⟨N, hN⟩, ?_⟩
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; exact hN 0 0 (Or.inl le_rfl)
    · rw [ev00 p h0] at he; exact he
  · rintro ⟨⟨N, hN⟩, h0⟩
    refine ⟨N + 1, bmono hN (by omega), ?_⟩
    rw [ev00 p (by omega)]; exact h0

theorem d1d0 (f : Poly2) : koszulD0 (koszulD1 f) = pZero := by
  funext i j
  cases i <;> cases j <;> simp [koszulD0, koszulD1, pAdd, pNeg, mulX, mulY, pZero]

theorem ker_eq (g h : Poly2) (hd : koszulD0 (g, h) = pZero) :
    koszulD1 (fun i j => h (i + 1) j) = (g, h) := by
  have hr : ∀ i j, pAdd (mulX g) (mulY h) i j = 0 := fun i j => congrFun (congrFun hd i) j
  simp only [koszulD1, Prod.mk.injEq]
  constructor
  · funext i j
    cases j with
    | zero =>
      have := hr (i + 1) 0
      simp [pAdd, mulX, mulY] at this
      simp [pNeg, mulY, this]
    | succ j =>
      have := hr (i + 1) (j + 1)
      simp [pAdd, mulX, mulY] at this
      simp [pNeg, mulY]
      omega
  · funext i j
    cases i with
    | zero =>
      have := hr 0 (j + 1)
      simp [pAdd, mulX, mulY] at this
      simp [mulX, this]
    | succ i => simp [mulX]

theorem inj (f : Poly2) (hz : koszulD1 f = (pZero, pZero)) : f = pZero := by
  have h2 : mulX f = pZero := congrArg Prod.snd hz
  funext i j
  have := congrFun (congrFun h2 (i + 1)) j
  simpa [mulX, pZero] using this

theorem bC (c : Int) : Bounded 1 (pConst c) := by
  intro i j h
  cases i <;> cases j <;> simp [pConst]
  all_goals omega

end OMA.Aux_mo_44555

theorem OMA.solution : type_of% @OMA.S_mo_44555.main := by
  open OMA.S_mo_44555 OMA.Aux_mo_44555 in
  refine ⟨⟨?_, fun f hz => inj f hz, d1d0, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro f ⟨N, hN⟩
    exact ⟨⟨N + 1, bNeg (bY hN)⟩, ⟨N + 1, bX hN⟩⟩
  · intro g h _ hh
    constructor
    · intro hd
      obtain ⟨N, hN⟩ := hh
      exact ⟨fun i j => h (i + 1) j, ⟨N, fun i j hij => hN _ _ (by omega)⟩, ker_eq g h hd⟩
    · rintro ⟨f, _, hf⟩
      rw [← hf]
      exact d1d0 f
  · intro p
    rw [mem00]
    constructor
    · rintro ⟨⟨N, hN⟩, h0⟩
      refine ⟨fun i j => p (i + 1) j, fun i j => if i = 0 then p 0 (j + 1) else 0,
        ⟨N, fun i j hij => hN _ _ (by omega)⟩, ⟨N, fun i j hij => ?_⟩, ?_⟩
      · simp only
        split_ifs with hi
        · exact hN _ _ (by omega)
        · rfl
      · funext i j
        cases i <;> cases j <;> simp [koszulD0, pAdd, mulX, mulY, h0]
    · rintro ⟨g, h, ⟨N, hg⟩, ⟨M, hh⟩, rfl⟩
      refine ⟨⟨max N M + 1, fun i j hij => ?_⟩, ?_⟩
      · have b1 := bX (bmono hg (le_max_left N M))
        have b2 := bY (bmono hh (le_max_right N M))
        simp only [koszulD0, pAdd]
        rw [b1 i j hij, b2 i j hij]; rfl
      · simp [koszulD0, pAdd, mulX, mulY]
  · intro c d
    refine ⟨fun f hf => ?_, fun f _ hz => inj f hz⟩
    obtain ⟨N, hN, he⟩ := hf
    constructor
    · refine ⟨N + 1, bNeg (bY hN), ?_⟩
      show evalBound (N + 1) (pNeg (mulY f)) c d = 0
      rw [ev_neg, ev_Y hN, he]; ring
    · refine ⟨N + 1, bX hN, ?_⟩
      show evalBound (N + 1) (mulX f) c d = 0
      rw [ev_X hN, he]; ring
  · intro c d hcd g h hg hh hd
    have hk := ker_eq g h hd
    have hk1 : pNeg (mulY (fun i j => h (i + 1) j)) = g := congrArg Prod.fst hk
    have hk2 : mulX (fun i j => h (i + 1) j) = h := congrArg Prod.snd hk
    obtain ⟨M, hM, _⟩ := id hh
    have hfM : Bounded M (fun i j => h (i + 1) j) := fun i j hij => hM _ _ (by omega)
    have eh : evalBound (M + 1) h c d = 0 := (mem_iff c d h (bmono hM (Nat.le_succ M))).mp hh
    have eg : evalBound (M + 1) g c d = 0 :=
      (mem_iff c d g (by rw [← hk1]; exact bNeg (bY hfM))).mp hg
    have e1 : c * evalBound M (fun i j => h (i + 1) j) c d = 0 := by
      rw [← ev_X hfM c d, hk2]; exact eh
    have e2 : -(d * evalBound M (fun i j => h (i + 1) j) c d) = 0 := by
      rw [← ev_Y hfM c d, ← ev_neg, hk1]; exact eg
    have hE : evalBound M (fun i j => h (i + 1) j) c d = 0 := by
      by_contra hE
      apply hcd
      have hc : c = 0 := (mul_eq_zero.mp e1).resolve_right hE
      have hd' : d = 0 := (mul_eq_zero.mp (neg_eq_zero.mp e2)).resolve_right hE
      rw [hc, hd']
    exact ⟨_, ⟨M, hfM, hE⟩, hk⟩
  · rw [mem00]
    exact ⟨⟨2, bY (bC 1)⟩, by simp [tauGen, mulY]⟩
  · rw [mem00]
    exact ⟨⟨2, bNeg (bX (bC 1))⟩, by simp [tauGen, mulX, pNeg]⟩
  · funext i j
    cases i <;> cases j <;> simp [koszulD0, tauGen, pAdd, mulX, mulY, pNeg, pZero]
  · rintro ⟨f, hf, hk⟩
    have h2 := congrArg Prod.snd hk
    have := congrFun (congrFun h2 1) 0
    simp [koszulD1, tauGen, mulX, pNeg, pConst] at this
    rw [mem00] at hf
    rw [hf.2] at this
    norm_num at this
  · refine ⟨pNeg (mulX (pConst 1)), ?_, ?_⟩
    · rw [mem00]; exact ⟨⟨2, bNeg (bX (bC 1))⟩, by simp [mulX, pNeg]⟩
    · refine Prod.ext ?_ ?_
      all_goals
        funext i j
        cases i <;> cases j <;> simp [koszulD1, tauGen, mulX, mulY, pNeg]
  · refine ⟨pNeg (mulY (pConst 1)), ?_, ?_⟩
    · rw [mem00]; exact ⟨⟨2, bNeg (bY (bC 1))⟩, by simp [mulY, pNeg]⟩
    · refine Prod.ext ?_ ?_
      all_goals
        funext i j
        cases i <;> cases j <;> simp [koszulD1, tauGen, mulX, mulY, pNeg]
  · intro g h hg hh hd
    have hk := ker_eq g h hd
    have hk1 : pNeg (mulY (fun i j => h (i + 1) j)) = g := congrArg Prod.fst hk
    have hk2 : mulX (fun i j => h (i + 1) j) = h := congrArg Prod.snd hk
    rw [mem00] at hh
    obtain ⟨⟨M, hM⟩, _⟩ := hh
    refine ⟨-(h 1 0), fun i j => if i = 0 ∧ j = 0 then 0 else h (i + 1) j, ?_, ?_, ?_⟩
    · rw [mem00]
      refine ⟨⟨M, fun i j hij => ?_⟩, by simp⟩
      simp only
      split_ifs
      · rfl
      · exact hM _ _ (by omega)
    · rw [← hk1]
      funext i j
      rcases i with _ | i <;> rcases j with _ | _ | j <;>
        simp [koszulD1, tauGen, pAdd, pSmul, pNeg, mulY, pConst]
    · rw [← hk2]
      funext i j
      rcases i with _ | _ | i <;> rcases j with _ | j <;>
        simp [koszulD1, tauGen, pAdd, pSmul, pNeg, mulX, pConst]
  · intro c1 c2 f1 f2 hf1 hf2 _ e2
    have := congrFun (congrFun e2 1) 0
    simp [koszulD1, tauGen, pAdd, pSmul, pNeg, mulX, pConst] at this
    rw [mem00] at hf1 hf2
    rw [hf1.2, hf2.2] at this
    linarith
