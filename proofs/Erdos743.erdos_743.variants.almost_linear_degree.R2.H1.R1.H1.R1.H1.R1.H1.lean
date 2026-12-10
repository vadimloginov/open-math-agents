import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1.R1 (refuted)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.AuxStep
open Filter Finset SimpleGraph
open scoped Classical

def heap (k r : ℕ) : SimpleGraph (Fin k) where
  Adj x y := (x.val < y.val ∧ x.val = (y.val-1)/r) ∨
    (y.val < x.val ∧ y.val = (x.val-1)/r)
  symm := ⟨by intro x y; exact Or.symm⟩
  loopless := ⟨by intro x; simp⟩

def parent {k : ℕ} (r : ℕ) (x : Fin k) : Fin k :=
  ⟨(x.val-1)/r, lt_of_le_of_lt (le_trans (Nat.div_le_self ..) (Nat.sub_le ..)) x.isLt⟩

theorem parent_lt {k r : ℕ} (x : Fin k) (hx : x.val ≠ 0) :
    (parent r x).val < x.val := by
  have := Nat.div_le_self (x.val-1) r
  change (x.val-1)/r < x.val
  omega

theorem parent_adj {k r : ℕ} (x : Fin k) (hx : x.val ≠ 0) :
    (heap k r).Adj (parent r x) x :=
  Or.inl ⟨parent_lt x hx, rfl⟩

theorem heap_tree {k r : ℕ} (hk : 0 < k) : (heap k r).IsTree := by
  let z : Fin k := ⟨0,hk⟩
  have hc : (heap k r).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨z, ?_⟩
    have aux (m : ℕ) : ∀ x : Fin k, x.val = m → (heap k r).Reachable z x := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro x hx
        by_cases hm : m = 0
        · have he : x = z := Fin.ext (hx.trans hm)
          subst x
          exact Reachable.refl _
        · have hx0 : x.val ≠ 0 := by omega
          exact (ih _ (by rw [← hx]; exact parent_lt x hx0) _ rfl).trans (parent_adj x hx0).reachable
    exact fun x => aux x.val x rfl
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have hlow := hc.card_vert_le_card_edgeSet_add_one
  have hsub : (heap k r).edgeFinset ⊆
      (univ.erase z).image (fun x => s(x, parent r x)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases he with ⟨hxy,hp⟩ | ⟨hyx,hp⟩
      · have hp' : x = parent r y := Fin.ext hp
        apply mem_image.mpr
        refine ⟨y, mem_erase.mpr ⟨?_,mem_univ _⟩, ?_⟩
        · intro hy
          have hh := congrArg Fin.val hy
          simp [z] at hh
          omega
        · rw [← hp']
          exact Sym2.eq_swap
      · have hp' : y = parent r x := Fin.ext hp
        apply mem_image.mpr
        refine ⟨x, mem_erase.mpr ⟨?_,mem_univ _⟩, ?_⟩
        · intro hx
          have hh := congrArg Fin.val hx
          simp [z] at hh
          omega
        · rw [← hp']
  have hhi := (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hhi
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card] at hlow ⊢
  omega

theorem heap_max {k r : ℕ} (hr : r = 1 ∨ r = 2) : (heap k r).maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le
  intro x
  rw [← card_neighborFinset_eq_degree]
  let S : Finset ℕ := {(x.val-1)/r, r*x.val+1, r*x.val+2}
  have hs : ((heap k r).neighborFinset x).card ≤ S.card := by
    apply card_le_card_of_injOn Fin.val
    · intro y hy
      have hadj := (mem_neighborFinset _ _ _).mp hy
      change _ ∨ _ at hadj
      change y.val ∈ S
      simp only [S, mem_insert, mem_singleton]
      rcases hr with rfl | rfl <;>
        rcases hadj with ⟨h,he⟩ | ⟨h,he⟩ <;> omega
    · intro a _ b _ hab
      exact Fin.ext hab
  have hS : S.card ≤ 3 := by
    dsimp [S]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  exact hs.trans hS

theorem heap_leaves {k : ℕ} (hk : 2 ≤ k) :
    k/2 ≤ (univ.filter fun x : Fin k => (heap k 2).degree x = 1).card := by
  let F : Fin (k/2) → Fin k := fun i => ⟨k - k/2 + i.val, by have := i.isLt; omega⟩
  have h := card_le_card_of_injOn F (s := (univ : Finset (Fin (k/2))))
    (t := univ.filter fun x : Fin k => (heap k 2).degree x = 1) (by
      intro i _
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [degree_eq_one_iff_existsUnique_adj]
      have hi : (F i).val ≠ 0 := by dsimp [F]; omega
      refine ⟨parent 2 (F i), (parent_adj (F i) hi).symm, ?_⟩
      intro y hy
      apply Fin.ext
      change y.val = ((F i).val-1)/2
      change ((F i).val < y.val ∧ (F i).val = (y.val-1)/2) ∨
        (y.val < (F i).val ∧ y.val = ((F i).val-1)/2) at hy
      have hylt := y.isLt
      have hF : k-k/2 ≤ (F i).val := by dsimp [F]; omega
      rcases hy with ⟨h,he⟩ | ⟨h,he⟩ <;> omega) (by
        intro i _ j _ hij
        apply Fin.ext
        have hh := congrArg Fin.val hij
        dsimp [F] at hh
        omega)
  simpa using h

end OMA.AuxStep

namespace OMA.AuxStep
open Filter Finset SimpleGraph
open scoped Classical

theorem degree_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 3 ≤ c*n/Real.log n := by
  have h := (Real.isLittleO_log_id_atTop.def (show 0 < c/3 by positivity))
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  have hpos : (0:ℝ) ≤ n := by positivity
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hl, abs_of_nonneg hpos] at hn
  refine ⟨hn2, (le_div_iff₀ hl).mpr ?_⟩
  linarith

theorem path_core_large {n : ℕ} (hn : 2 ≤ n) (C : Set (Fin n))
    (par : {v : Fin n // v ∉ C} → C)
    (hpar : ∀ (x : {v : Fin n // v ∉ C}) y, (heap n 1).Adj x.val y → y = (par x).val)
    (f : C ↪ Fin n) : (univ \ univ.image f).card ≤ 2 := by
  have hc : ∀ x : Fin n, 0 < x.val → x.val+1 < n → x ∈ C := by
    intro x hx hx'
    by_contra hnC
    let a : Fin n := ⟨x.val-1, by omega⟩
    let b : Fin n := ⟨x.val+1, hx'⟩
    have ha : (heap n 1).Adj x a := by
      change _ ∨ (a.val < x.val ∧ a.val = (x.val-1)/1)
      right
      dsimp [a]
      omega
    have hb : (heap n 1).Adj x b := by
      change (x.val < b.val ∧ x.val = (b.val-1)/1) ∨ _
      left
      dsimp [b]
      omega
    have he := (hpar ⟨x,hnC⟩ a ha).trans (hpar ⟨x,hnC⟩ b hb).symm
    have hv := congrArg Fin.val he
    dsimp [a,b] at hv
    omega
  let F (i : Fin (n-2)) : C := ⟨⟨i.val+1, by have := i.isLt; omega⟩,
    hc _ (by simp) (by have := i.isLt; simp only; omega)⟩
  have hF : Function.Injective F := by
    intro x y he
    apply Fin.ext
    have h := congrArg (fun a : C => a.val.val) he
    dsimp [F] at h
    omega
  have hcard := Fintype.card_le_of_injective F hF
  rw [Fintype.card_fin] at hcard
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ f.injective, card_univ]
  omega

end OMA.AuxStep

open Filter Finset SimpleGraph OMA.AuxStep in
open scoped Classical in
theorem OMA.disproof : ¬ OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro H
  obtain ⟨μ,hμ,_,H⟩ := H
  obtain ⟨p,hp,H⟩ := H 1 (by norm_num)
  obtain ⟨c,hc,H⟩ := H 1 (by norm_num)
  have hp0 := hp.1
  have hp1 := hp.2
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  obtain ⟨L,hL⟩ := eventually_atTop.mp (degree_eventually hc)
  obtain ⟨M,hM⟩ := exists_nat_gt (4/(μ*p))
  let n := max (max N L) (max M 8000000)
  have hnN : N ≤ n := by dsimp [n]; omega
  have hnL : L ≤ n := by dsimp [n]; omega
  have hnM : M ≤ n := by dsimp [n]; omega
  have hnBig : 8000000 ≤ n := by dsimp [n]; omega
  have hn : 2 ≤ n := by omega
  have hnreal : (M:ℝ) ≤ n := by exact_mod_cast hnM
  have hpn : 4 < μ*p*n := by
    have ht := (div_lt_iff₀ (mul_pos hμ hp0)).mp (lt_of_lt_of_le hM hnreal)
    nlinarith
  let T (k : ℕ) : SimpleGraph (Fin k) := heap k (if k=n then 1 else 2)
  let J := Ico ((n+3)/4) ((n+3)/4+n/8000000)
  have hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n := by
    intro k hk
    refine ⟨heap_tree (by have := hk.1; omega), ?_⟩
    have hmax : (T k).maxDegree ≤ 3 := by
      apply heap_max
      split <;> simp
    exact (by exact_mod_cast hmax : ((T k).maxDegree:ℝ) ≤ 3).trans (hL n hnL).2
  have hJ : J ⊆ Icc ((n+3)/4) (n/2) := by
    intro k hk
    simp only [J,mem_Ico] at hk
    rw [mem_Icc]
    omega
  have hJcard : J.card = n/8000000 := by simp [J,Nat.card_Ico]
  have hJleaf : ∀ k ∈ J, n/8000000 ≤ (univ.filter fun x : Fin k => (T k).degree x = 1).card := by
    intro k hk
    have hkc := hJ hk
    rw [mem_Icc] at hkc
    have hkn : k ≠ n := by omega
    have hk2 : 2 ≤ k := by omega
    have hle := heap_leaves hk2
    have hle' (r : ℕ) (hr : r = 2) :
        k/2 ≤ (univ.filter fun x : Fin k => (heap k r).degree x = 1).card := by
      subst r
      exact hle
    have hr : (if k = n then 1 else 2) = 2 := if_neg hkn
    exact (by omega : n/8000000 ≤ k/2).trans (hle' _ hr)
  obtain ⟨C,par,f,hpar,_,_,_,_,_,hP3,_,_,_⟩ := hN n hnN T J hT hJ hJcard hJleaf
  let K : Set.Icc 2 n := ⟨n,hn,le_rfl⟩
  have hpar' : ∀ (x : {v : Fin n // v ∉ C K}) y, (heap n 1).Adj x.val y → y = (par K x).val := by
    intro x y hy
    apply hpar K x y
    simpa [T,K] using hy
  have hsmall := path_core_large hn (C K) (par K) hpar' (f K)
  let u : Fin n := ⟨0,by omega⟩
  have hh := hP3 u K
  dsimp only at hh
  have hbound : ((univ.filter (fun z : Fin n => u ≠ z ∧ ∀ k : Set.Icc 2 n,
      ¬ (((T k).induce (C k)).map (f k)).Adj u z)) \ univ.image (f K)).card ≤ 2 := by
    exact (card_le_card (sdiff_subset_sdiff_left _ (subset_univ _))).trans hsmall
  have hboundR : (((univ.filter (fun z : Fin n => u ≠ z ∧ ∀ k : Set.Icc 2 n,
      ¬ (((T k).induce (C k)).map (f k)).Adj u z)) \ univ.image (f K)).card:ℝ) ≤ 2 := by
    exact_mod_cast hbound
  have hlow := (abs_le.mp hh).1
  nlinarith
