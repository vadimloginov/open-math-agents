import OMAStatements.S_mo_471302_five
import Mathlib
-- ID: mo-471302-five
-- UTC: 2026-12-22T23:59:00Z
-- SHA: e9cd5297885edf4ca2e2d9d00be99a00263fbb26
-- Model: unknown
-- Covers an immediate win or a first move with a winning continuation after
-- every legal reply. Positions requiring longer play remain unresolved.
open OMA.S_mo_471302_five

theorem OMA.partial_1 (o : Opening) (p : Bool)
    (safe : ¬ HasLine 5 (o (!p) : Set Cell))
    (x : Cell) (hx : vacantInOpening o x)
    (plan : HasLine 5 (insert x (o p : Set Cell)) ∨
      ∀ y, vacantInOpening o y → y ≠ x →
        ¬ HasLine 5 (insert y (o (!p) : Set Cell)) ∧
        ∃ z, vacantInOpening o z ∧ z ≠ x ∧ z ≠ y ∧
          HasLine 5 (insert z (insert x (o p : Set Cell)))) :
    CanForceWin 5 o p p := by
  classical
  have spare (l : List Cell) : ∃ c, vacantInOpening o c ∧ c ∉ l := by
    obtain ⟨c,h⟩ := Infinite.exists_notMem_finset (o false ∪ o true ∪ l.toFinset)
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at h
    exact ⟨c,fun b => by cases b; exact h.1.1; exact h.1.2,h.2⟩
  let good (l : List Cell) (z : Cell) :=
    vacantInOpening o z ∧ z ∉ l ∧ HasLine 5 (insert z (insert x (o p : Set Cell)))
  let s (l : List Cell) : Cell :=
    if l = [] then x else
    if h : ∃ z, good l z then h.choose else (spare l).choose
  refine ⟨s, ?_, ?_⟩
  · intro l _ _ _
    unfold s
    split
    · subst l; exact ⟨hx,by simp⟩
    · split
      · rename_i h
        exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
      · exact (spare l).choose_spec
  intro f inj vac follow
  have e : f 0 = x := by simpa [s] using follow 0 (by simp [turn])
  have t0 : turn p 0 = p := by simp [turn]
  have t1 : turn p 1 = !p := by simp [turn]
  have t2 : turn p 2 = p := by simp [turn]
  have mono {u v : Set Cell} (h : u ⊆ v) (hu : HasLine 5 u) : HasLine 5 v := by
    obtain ⟨a,b,c,d,r⟩ := hu
    exact ⟨a,b,c,d,fun i => h (r i)⟩
  have before (m : ℕ) (hm : m < 3) :
      stonesAfter o p f m (!p) ⊆ insert (f 1) (o (!p) : Set Cell) := by
    rintro c (hc|⟨i,hi,ht,rfl⟩)
    · exact Or.inr hc
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl
      · rw [t0] at ht; cases p <;> contradiction
      · exact Or.inl rfl
  rcases plan with now|later
  · refine ⟨1,mono ?_ now,?_⟩
    · rintro c (rfl|hc)
      · exact Or.inr ⟨0,by decide,t0,e⟩
      · exact Or.inl hc
    · intro m hm h
      have : m = 0 := by omega
      subst m
      exact safe (by simpa [stonesAfter] using h)
  · obtain ⟨deny,z,hz,zx,zy,line⟩ := later (f 1) (vac 1)
      (by rw [← e]; exact inj.ne (by decide))
    have existsGood : ∃ c, good [x,f 1] c := ⟨z,hz,by simp [zx,zy],line⟩
    have played : good [x,f 1] (f 2) := by
      rw [follow 2 t2]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, e]
      change good [x,f 1] (s [x,f 1])
      unfold s
      rw [if_neg (by simp), dif_pos existsGood]
      exact existsGood.choose_spec
    refine ⟨3,mono ?_ played.2.2,fun m hm h => deny (mono (before m hm) h)⟩
    rintro c (rfl|rfl|hc)
    · exact Or.inr ⟨2,by decide,t2,rfl⟩
    · exact Or.inr ⟨0,by decide,t0,e⟩
    · exact Or.inl hc

