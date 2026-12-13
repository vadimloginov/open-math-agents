import OMAStatements.S_mo_335297
import Mathlib

-- Problem: mo-335297
-- Upstream: https://mathoverflow.net/questions/335297
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_335297 Finset
namespace OMA.Aux_mo_335297

def tri : Finset (Finset (Fin 3)) := ({0,1,2} : Finset (Fin 3)).powerset.erase ∅

theorem triangle :
    (∃ (K : Finset (Finset (Fin 3))) (fStrict fDenoise : Finset (Fin 3) → Int),
      IsSimplicialComplex K ∧
      K.card = 7 ∧
      eulerChar K = 1 ∧
      IsDiscreteMorse K fStrict ∧
      IsDiscreteMorse K fDenoise ∧
      (criticalSimplices K fStrict).card = 7 ∧
      (criticalSimplices K fDenoise).card = 1) := by
  refine ⟨tri, fun s => s.card, fun s => (s.erase 0).card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact fun _ h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
    · intro s hs t ht hn
      exact mem_erase.mpr ⟨hn.ne_empty, mem_powerset.mpr
        (ht.trans (mem_powerset.mp (mem_erase.mp hs).2))⟩
  all_goals try unfold IsDiscreteMorse
  all_goals decide +kernel

variable {n : ℕ} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → ℤ}
  {a b c : Finset (Fin n)}

lemma up (m : IsDiscreteMorse K f) (p : FormanPair K f a b)
    (q : FormanPair K f a c) : b = c :=
  card_le_one.mp (m a p.1).1 b (mem_filter.mpr p.2) c (mem_filter.mpr q.2)

lemma down (m : IsDiscreteMorse K f) (p : FormanPair K f a c)
    (q : FormanPair K f b c) : a = b :=
  card_le_one.mp (m c p.2.1).2 a (mem_filter.mpr ⟨p.1,p.2.2⟩)
    b (mem_filter.mpr ⟨q.1,q.2.2⟩)

lemma exclude (k : IsSimplicialComplex K) (m : IsDiscreteMorse K f)
    (p : FormanPair K f a b) (q : FormanPair K f b c) : False := by
  obtain ⟨ha,hb,⟨ab,h₁⟩,fa⟩ := p
  obtain ⟨_,hc,⟨bc,h₂⟩,fb⟩ := q
  obtain ⟨x,hx,hxb⟩ := exists_of_ssubset (show b ⊂ c from
    ⟨bc, fun h => by have := card_le_card h; omega⟩)
  have hxa : x ∉ a := fun h => hxb (ab h)
  have hd := k.2 c hc (insert x a) (insert_subset hx (ab.trans bc))
    ⟨x, mem_insert_self _ _⟩
  have ne : insert x a ≠ b := fun e => hxb (e ▸ mem_insert_self x a)
  by_cases h : f (insert x a) ≤ f a
  · exact ne (up m ⟨ha,hd,⟨subset_insert _ _,card_insert_of_notMem hxa⟩,h⟩
      ⟨ha,hb,⟨ab,h₁⟩,fa⟩)
  · exact ne (down m ⟨hd,hc,⟨insert_subset hx (ab.trans bc),
      by rw [card_insert_of_notMem hxa,h₂,h₁]⟩,by omega⟩ ⟨hb,hc,⟨bc,h₂⟩,fb⟩)

lemma descent (m : IsDiscreteMorse K f) (s : VStep K f a b) : f b < f a := by
  obtain ⟨t,p,hb,bt,ne⟩ := s
  apply lt_of_lt_of_le _ p.2.2.2
  exact lt_of_not_ge fun h => ne (down m ⟨hb,p.2.1,bt,h⟩ p)

def signOf (s : Finset (Fin n)) : ℤ :=
  (if s.card % 2 = 1 then 1 else 0) - (if s.card % 2 = 0 then 1 else 0)

lemma euler (S : Finset (Finset (Fin n))) : eulerChar S = ∑ s ∈ S, signOf s := by
  simp only [signOf, sum_sub_distrib, sum_boole, eulerChar]

lemma cancel (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℤ) :
    (∑ s ∈ K, (cofaceExceptions K f s).card * signOf s) =
    -(∑ t ∈ K, (faceExceptions K f t).card * signOf t) := by
  simp only [cofaceExceptions, faceExceptions, ← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  split
  · next h =>
      have := h.1.2
      unfold signOf
      split_ifs <;> omega
  · simp

lemma invariant (k : IsSimplicialComplex K) (m : IsDiscreteMorse K f) :
    eulerChar (criticalSimplices K f) = eulerChar K := by
  rw [euler,euler,criticalSimplices,sum_filter]
  have z := cancel K f
  conv_rhs =>
    rw [← sub_zero (∑ s ∈ K, signOf s), ← add_neg_cancel (∑ t ∈ K,
      (faceExceptions K f t).card * signOf t), ← z, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hu,hd⟩ := m s hs
  have dis : (cofaceExceptions K f s).card = 0 ∨ (faceExceptions K f s).card = 0 := by
    by_contra! h
    obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
    exact exclude k m ⟨(mem_filter.mp hr).1,hs,(mem_filter.mp hr).2⟩
      ⟨hs,mem_filter.mp ht⟩
  have cases' : ((cofaceExceptions K f s).card = 0 ∧ (faceExceptions K f s).card = 0) ∨
      ((cofaceExceptions K f s).card = 1 ∧ (faceExceptions K f s).card = 0) ∨
      ((cofaceExceptions K f s).card = 0 ∧ (faceExceptions K f s).card = 1) := by omega
  rcases cases' with ⟨u,d⟩ | ⟨u,d⟩ | ⟨u,d⟩ <;> simp [u,d]

lemma monoSubset {a b : Finset (Fin n)} (k : IsSimplicialComplex K) (m : IsMonotoneFiltration K f)
    (ha : a ∈ K) (hb : b ∈ K) (ab : a ⊆ b) : f a ≤ f b := by
  by_cases h : b ⊆ a
  · rw [Subset.antisymm ab h]
  obtain ⟨x,hx,hxa⟩ := exists_of_ssubset (show a ⊂ b from ⟨ab,h⟩)
  have sub := insert_subset hx ab
  have hi := k.2 b hb _ sub ⟨x,mem_insert_self _ _⟩
  exact (m a ha _ hi ⟨subset_insert _ _,card_insert_of_notMem hxa⟩).trans
    (monoSubset k m hi hb sub)
termination_by b.card - a.card
decreasing_by
  have := card_le_card sub
  rw [card_insert_of_notMem hxa] at *
  omega

lemma foldCompare (g h : ℤ → Fin n → ℤ)
    (step : ∀ x y, x ≤ y → ∀ u, g x u ≤ h y u)
    (l : List (Fin n)) (x y : ℤ) (xy : x ≤ y) :
    l.foldl g x ≤ l.foldl h y := by
  induction l generalizing x y with
  | nil => exact xy
  | cons u l ih => exact ih _ _ (step x y xy u)

lemma weights (w : Fin n → Fin n → ℤ) (base : ℤ) (ab : a ⊆ b) :
    cliqueWeight w base a ≤ cliqueWeight w base b := by
  unfold cliqueWeight
  apply foldCompare _ _ _ _ _ _ le_rfl
  intro x y xy u
  by_cases hu : u ∈ a
  · simp only [if_pos hu, if_pos (ab hu)]
    apply foldCompare _ _ _ _ _ _ xy
    intro i j ij v
    by_cases hv : v ∈ a
    · simp only [if_pos hv, if_pos (ab hv)]
      exact max_le_max ij le_rfl
    · simp only [if_neg hv]
      split
      · exact ij.trans (le_max_left _ _)
      · exact ij
  · simp only [if_neg hu]
    split
    · have eq : (List.finRange n).foldl (fun (i : ℤ) _ => i) x = x := by
        generalize List.finRange n = l
        induction l <;> simp_all only [List.foldl_cons, List.foldl_nil]
      apply le_trans (le_of_eq eq.symm)
      apply foldCompare _ _ _ _ _ _ xy
      intro i j ij v
      split
      · exact ij.trans (le_max_left _ _)
      · exact ij
    · exact xy

end OMA.Aux_mo_335297

open OMA.Aux_mo_335297

theorem OMA.solution : type_of% @OMA.S_mo_335297.main := by
  refine ⟨?_,?_,?_,?_,?_,triangle⟩
  · intro n K f k m
    refine ⟨?_,fun _ _ _ => up m,fun _ _ _ => down m⟩
    intro s _
    by_cases h : ∀ t, ¬ FormanPair K f s t
    · exact Or.inl h
    push Not at h
    obtain ⟨t,p⟩ := h
    exact Or.inr fun _ q => exclude k m q p
  · intro n K f _ m a b path
    have d : f b < f a := by
      induction path with
      | single s => exact descent m s
      | step s _ ih => exact ih.trans (descent m s)
    exact ⟨d,fun e => d.ne (congrArg f e)⟩
  · exact fun _ _ _ k m => invariant k m
  · intro n K f k
    constructor
    · intro m t
      refine ⟨fun s hs => k.1 s (mem_filter.mp hs).1, ?_⟩
      intro b hb a ab ne
      obtain ⟨hb,le⟩ := mem_filter.mp hb
      have ha := k.2 b hb a ab ne
      exact mem_filter.mpr ⟨ha,(monoSubset k m ha hb ab).trans le⟩
    · intro m
      have allCrit : criticalSimplices K f = K := by
        apply filter_eq_self.mpr
        intro s hs
        constructor
        · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht h =>
            (m s hs t ht h.1).not_ge h.2)
        · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht h =>
            (m t ht s hs h.1).not_ge h.2)
      refine ⟨?_,allCrit⟩
      intro s hs
      have h := (mem_filter.mp (show s ∈ criticalSimplices K f from allCrit.symm ▸ hs)).2
      exact ⟨h.1.le.trans (Nat.zero_le _),h.2.le.trans (Nat.zero_le _)⟩
  · intro n adj w base
    refine ⟨⟨fun _ h => (mem_filter.mp h).2.1,?_⟩,fun _ _ _ _ h => weights w base h.1⟩
    intro b hb a ab ne
    obtain ⟨sub,_,cl⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_powerset.mpr (ab.trans (mem_powerset.mp sub)),ne,
      fun u hu v hv => cl u (ab hu) v (ab hv)⟩
