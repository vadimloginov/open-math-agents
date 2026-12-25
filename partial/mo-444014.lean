import OMAStatements.S_mo_444014
import Mathlib
-- ID: mo-444014
-- UTC: 2026-12-25T21:05:01Z
-- SHA: 66133fdf2542e894b9f2490854d1f8662e0ff349
-- Model: GPT-6
-- A positive optimal depth can be realized with both children optimal
-- independently. This leaves existence, minimal crossing number at the
-- root, and the specific depth-four diagram for 9n4 unresolved.
open OMA.S_mo_444014

theorem OMA.partial_1 (L : Drawing) (h : ℕ)
    (existsTree : ∃ D, SameLink L D ∧ Tree D (h+1))
    (best : ∀ D k, SameLink L D → Tree D k → h+1 ≤ k) :
    ∃ D E F A B i j, SameLink L D ∧ Resolution D E F ∧
      SameLink E A ∧ Tree A i ∧ (∀ X n, SameLink E X → Tree X n → i ≤ n) ∧
      SameLink F B ∧ Tree B j ∧ (∀ X n, SameLink F X → Tree X n → j ≤ n) ∧
      max i j = h := by
  classical
  have opt (Y X : Drawing) (n : ℕ) (s : SameLink Y X) (t : Tree X n) :
      ∃ Z m, SameLink Y Z ∧ Tree Z m ∧
        (∀ W k, SameLink Y W → Tree W k → m ≤ k) ∧ m ≤ n := by
    have ex : ∃ k, ∃ W, SameLink Y W ∧ Tree W k := ⟨n, X, s, t⟩
    obtain ⟨Z, a, b⟩ := Nat.find_spec ex
    exact ⟨Z, Nat.find ex, a, b, fun W _ u v => Nat.find_min' ex ⟨W,u,v⟩,
      Nat.find_min' ex ⟨X,s,t⟩⟩
  obtain ⟨D, s, t⟩ := existsTree
  generalize eq : h+1 = d at t
  cases t with
  | leaf => omega
  | branch r a b u v =>
    obtain ⟨A,i,sa,ta,oa,ia⟩ := opt _ _ _ a u
    obtain ⟨B,j,sb,tb,ob,jb⟩ := opt _ _ _ b v
    have lo := best D _ s (.branch r sa sb ta tb)
    exact ⟨D,_,_,A,B,i,j,s,r,sa,ta,oa,sb,tb,ob,by omega⟩
