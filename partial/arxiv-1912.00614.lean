import OMAStatements.S_arxiv_1912_00614
import Mathlib
-- ID: arxiv-1912.00614
-- UTC: 2026-12-26T16:53:44Z
-- SHA: 08a8d243add660b939dedc5090342d7ef967ac1c
-- Model: GPT-6
-- A counterexample must have exponentially large edges. No uniform bound on k follows.
open OMA.S_arxiv_1912_00614
open Finset

theorem OMA.partial_1 {m : ℕ} {C : Finset (Finset (Fin m))}
    (ne : C.Nonempty) (hi : IsIdealClutter C) (hn : ¬ ∃ e : Fin m, ∀ S ∈ C, e ∈ S)
    (x : Fin m → ℝ) (hx : x ∈ coveringPolyhedron C) : 2 ≤ ∑ e, x e := by
  let f := fun y : Fin m → ℝ => ∑ e, y e
  have hf : Continuous f := by unfold f; fun_prop
  have hc : IsClosed (coveringPolyhedron C) := by
    unfold coveringPolyhedron
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have compact (b : ℝ) : IsCompact (coveringPolyhedron C ∩ {y | f y ≤ b}) := by
    apply (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := fun _ => b)).of_isClosed_subset
      (hc.inter (isClosed_le hf continuous_const))
    intro y hy
    exact ⟨hy.1.1, fun i => le_trans (single_le_sum (f := y) (fun j _ => hy.1.1 j)
      (mem_univ i)) hy.2⟩
  obtain ⟨z,hz,hmin⟩ := (compact (f x)).exists_isMinOn ⟨x,hx,le_refl (f x)⟩ hf.continuousOn
  have low (y) (hy : y ∈ coveringPolyhedron C) : f z ≤ f y := by
    by_cases h : f y ≤ f x
    · exact hmin ⟨hy,h⟩
    exact le_trans hz.2 (le_of_not_ge h)
  obtain ⟨y,hy⟩ := (compact (f z)).extremePoints_nonempty ⟨z,hz.1,le_refl (f z)⟩
  have ext : y ∈ (coveringPolyhedron C).extremePoints ℝ := by
    refine ⟨hy.1.1, ?_⟩
    intro u hu v hv h
    obtain ⟨a,b,ha,hb,hab,he⟩ := h
    have eq : a * f u + b * f v = f y := by
      rw [← he]
      simp [f, sum_add_distrib, mul_sum]
    have bound : f y ≤ f z := hy.1.2
    have scale := congrArg (fun t : ℝ => t * f z) hab
    have hu' : f u ≤ f z := by nlinarith [low v hv]
    have hv' : f v ≤ f z := by nlinarith [low u hu]
    exact hy.2 ⟨hu,hu'⟩ ⟨hv,hv'⟩ ⟨a,b,ha,hb,hab,he⟩
  have pos (i) (h : 0 < y i) : 1 ≤ y i := by
    obtain ⟨n,he⟩ := hi.2 y ext i
    rw [he] at h ⊢
    exact_mod_cast (show (1 : ℤ) ≤ n by exact Int.add_one_le_of_lt (by exact_mod_cast h))
  have missing (i : Fin m) : ∃ S ∈ C, i ∉ S := by
    by_contra! h
    exact hn ⟨i,h⟩
  have hit (S) (hs : S ∈ C) : ∃ i ∈ S, 0 < y i := by
    by_contra! h
    linarith [sum_nonpos h, ext.1.2 S hs]
  change 2 ≤ f x
  apply le_trans _ (le_trans (show f y ≤ f z from hy.1.2) hz.2)
  · obtain ⟨A,hA⟩ := ne
    obtain ⟨i,_,pi⟩ := hit A hA
    obtain ⟨B,hB,ni⟩ := missing i
    obtain ⟨j,hj,pj⟩ := hit B hB
    have ij : i ≠ j := by rintro rfl; contradiction
    have h := sum_le_sum_of_subset_of_nonneg (f := y) (subset_univ ({i,j} : Finset _))
      (fun e _ _ => ext.1.1 e)
    rw [sum_pair ij] at h
    unfold f
    linarith [pos i pi, pos j pj]

theorem OMA.partial_2 {m k : ℕ} {C : Finset (Finset (Fin m))}
    (hi : IsIdealClutter C) (hk : IsKWiseIntersecting (k+1) C)
    (S : Finset (Fin m)) (hs : S ∈ C) : 2^k ≤ S.card := by
  have grow (n : ℕ) (T : Finset (Fin m))
      (h : ∀ F : Fin n → Finset (Fin m), (∀ i, F i ∈ C) →
        ∃ e ∈ T, ∀ i, e ∈ F i) : 2^n ≤ T.card := by
    induction n generalizing T with
    | zero =>
      obtain ⟨e,he,_⟩ := h (fun _ => S) (fun _ => hs)
      simpa using card_pos.mpr (show T.Nonempty from ⟨e,he⟩)
    | succ n ih =>
      have bound (A) (ha : A ∈ C) : 2^n ≤ (A ∩ T).card := by
        apply ih
        intro F hF
        obtain ⟨e,he,p⟩ := h (Fin.cons A F) (Fin.forall_fin_succ.mpr (by simp [ha,hF]))
        exact ⟨e,mem_inter.mpr ⟨by simpa using p 0,he⟩,fun i => by simpa using p i.succ⟩
      let x : Fin m → ℝ := fun e => if e ∈ T then 1 / (2:ℝ)^n else 0
      have total (A : Finset (Fin m)) : ∑ i ∈ A, x i = ((A ∩ T).card : ℝ) / 2^n := by
        simp [x, div_eq_mul_inv]
      have hx : x ∈ coveringPolyhedron C := by
        refine ⟨fun i => by unfold x; split <;> positivity, fun A ha => ?_⟩
        rw [total, le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast bound A ha
      have b := OMA.partial_1 hk.1 hi hk.2.2 x hx
      rw [total, univ_inter, le_div_iff₀ (by positivity)] at b
      rw [pow_succ', mul_comm]
      rw [mul_comm] at b
      exact_mod_cast b
  apply grow
  intro F hF
  obtain ⟨e,p⟩ := hk.2.1 (Fin.cons S F) (Fin.forall_fin_succ.mpr (by simp [hs,hF]))
  exact ⟨e,by simpa using p 0,fun i => by simpa using p i.succ⟩
#print axioms OMA.partial_1
#print axioms OMA.partial_2
