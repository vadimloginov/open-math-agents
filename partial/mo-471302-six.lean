import OMAStatements.S_mo_471302_six
import Mathlib
-- ID: mo-471302-six
-- UTC: 2026-12-22T23:54:11Z
-- SHA: c8cd448d479d9b88a748acab30b56b6deeeedac3
-- Model: unknown
-- Strategy stealing rules out White. Ruling out a Black win remains open here.
open OMA.S_mo_471302_six

set_option maxHeartbeats 2000000 in
theorem OMA.partial_1 (k : ℕ) (hk : 0 < k) : ¬ CanForceWin k (fun _ => ∅) false true := by
  classical
  rintro ⟨s, legal, win⟩
  let fresh (l : List Cell) := Classical.choose (Infinite.exists_notMem_finset l.toFinset)
  have hf (l : List Cell) : fresh l ∉ l := by
    simpa [fresh] using Classical.choose_spec (Infinite.exists_notMem_finset l.toFinset)
  let step (n : ℕ) (f : ∀ i, i < n → Cell × Cell) : Cell × Cell :=
    let a := (0 : Cell) :: List.ofFn (fun j : Fin n => (f j.val j.isLt).1)
    let b := List.ofFn (fun j : Fin n => (f j.val j.isLt).2)
    if n % 2 = 0 then (s a, s a) else (if s b ∈ a then fresh a else s b, s b)
  let F (n : ℕ) := Nat.strongRecOn (motive := fun _ => Cell × Cell) n step
  let A : ℕ → Cell := fun i => Nat.casesOn i 0 (fun j => (F j).1)
  let B : ℕ → Cell := fun i => (F i).2
  let hist (f : ℕ → Cell) (n : ℕ) := List.ofFn fun i : Fin n => f i.val
  have eqn (n : ℕ) :
      (A (n+1), B n) = if n % 2 = 0 then (s (hist A (n+1)), s (hist A (n+1)))
        else (if s (hist B n) ∈ hist A (n+1) then fresh (hist A (n+1)) else s (hist B n),
          s (hist B n)) := by
    change F n = _
    unfold F
    rw [Nat.strongRecOn_eq]
    unfold hist
    rw [List.ofFn_succ]
    rfl
  have mem (f : ℕ → Cell) (n : ℕ) (x : Cell) :
      x ∈ hist f n ↔ ∃ i < n, f i = x := by simp [hist, List.mem_ofFn, Fin.exists_iff]
  have ok (l : List Cell) (hn : l.Nodup) (ht : l.length % 2 = 1) : s l ∉ l :=
    (legal l hn (by simp [vacantInOpening]) (by simp [turn, ht])).2
  have inv (n : ℕ) : (hist A (n+1)).Nodup ∧ (hist B n).Nodup ∧
      ∀ x ∈ hist B n, x ∈ hist A (n+1) := by
    induction n with
    | zero => simp [hist, List.ofFn_succ]
    | succ n ih =>
      obtain ⟨ha,hb,sub⟩ := ih
      have e := eqn n
      have h : A (n+1) ∉ hist A (n+1) ∧ B n ∉ hist B n ∧
          (B n = A (n+1) ∨ B n ∈ hist A (n+1)) := by
        split at e
        · rename_i he
          obtain ⟨ea,eb⟩ := Prod.mk.inj e
          rw [ea,eb]
          have na := ok _ ha (by simp [hist, he, Nat.add_mod])
          exact ⟨na, fun h => na (sub _ h), Or.inl rfl⟩
        · rename_i he
          obtain ⟨ea,eb⟩ := Prod.mk.inj e
          rw [ea,eb]
          have nb := ok _ hb (by simp [hist]; omega)
          split
          · exact ⟨hf _,nb,Or.inr (by assumption)⟩
          · exact ⟨by assumption,nb,Or.inl rfl⟩
      have sn (f : ℕ → Cell) (i : ℕ) : hist f (i+1) = hist f i ++ [f i] := by
        unfold hist
        rw [List.ofFn_succ',List.concat_eq_append]
        rfl
      rw [sn A (n+1), sn B n]
      refine ⟨?_,?_,?_⟩
      · exact List.nodup_append.mpr ⟨ha, by simp, by
          intro x hx y hy; obtain rfl := List.mem_singleton.mp hy; rintro rfl; exact h.1 hx⟩
      · exact List.nodup_append.mpr ⟨hb, by simp, by
          intro x hx y hy; obtain rfl := List.mem_singleton.mp hy; rintro rfl; exact h.2.1 hx⟩
      · simp only [List.mem_append, List.mem_singleton]
        rintro x (hx|rfl)
        · exact Or.inl (sub _ hx)
        · exact h.2.2.symm
  have inj (f : ℕ → Cell) (h : ∀ n, (hist f (n+1)).Nodup) : Function.Injective f := by
    intro i j e
    let n := i+j+1
    have hh := h n
    unfold hist at hh
    have hi := List.nodup_ofFn.mp hh
    exact congrArg Fin.val (@hi ⟨i, by omega⟩ ⟨j, by omega⟩ e)
  obtain ⟨a,⟨u,x,y,d,line⟩,na⟩ := win A (inj A fun n => (inv n).1)
    (by simp [vacantInOpening]) (by
      intro i hi
      cases i with
      | zero => simp [turn] at hi
      | succ i =>
        have he : i % 2 = 0 := by simp [turn] at hi; omega
        exact (Prod.mk.inj ((eqn i).trans (if_pos he))).1)
  obtain ⟨b,⟨v,z,w,t,row⟩,nb⟩ := win B (inj B fun n => (inv (n+1)).2.1)
    (by simp [vacantInOpening]) (by
      intro i hi
      have he : i % 2 ≠ 0 := by simpa [turn] using hi
      exact (Prod.mk.inj ((eqn i).trans (if_neg he))).2)
  simp only [stonesAfter, Finset.coe_empty, Set.empty_union, Set.mem_ofPred_eq] at line row
  have apos : 2 ≤ a := by
    obtain ⟨i,hi,ht,_⟩ := line ⟨0,hk⟩
    simp [turn] at ht
    omega
  by_cases h : b+1-b%2 < a
  · apply na (b+1-b%2) h
    refine ⟨v,z,w,t,fun j => Or.inr ?_⟩
    obtain ⟨i,hi,ht,eq⟩ := row j
    have he : i % 2 ≠ 0 := by simpa [turn] using ht
    obtain ⟨ea,eb⟩ := Prod.mk.inj ((eqn i).trans (if_neg he))
    rw [← eq, eb]
    split at ea
    · rename_i hm
      obtain ⟨l,hl,el⟩ := (mem _ _ _).mp hm
      refine ⟨l,by omega,?_,el⟩
      have even : l % 2 = 0 := by
        by_contra hn
        cases l with
        | zero => omega
        | succ l =>
          have ee : l % 2 = 0 := by omega
          obtain ⟨p,q⟩ := Prod.mk.inj ((eqn l).trans (if_pos ee))
          exact (ok _ (inv i).2.1 (by simp [hist]; omega))
            ((mem _ _ _).mpr ⟨l,by omega,q.trans (p.symm.trans el)⟩)
      simp [turn, even]
    · exact ⟨i+1,by omega,by simp [turn, show (i+1)%2 = 0 by omega],ea⟩
  · apply nb (a-1-a%2) (by omega)
    refine ⟨u,x,y,d,fun j => Or.inr ?_⟩
    obtain ⟨i,hi,ht,eq⟩ := line j
    simp [turn] at ht
    cases i with
    | zero => omega
    | succ i =>
      have he : i % 2 = 0 := by omega
      obtain ⟨p,q⟩ := Prod.mk.inj ((eqn i).trans (if_pos he))
      exact ⟨i,by omega,by simp [turn,he],q.trans (p.symm.trans eq)⟩

