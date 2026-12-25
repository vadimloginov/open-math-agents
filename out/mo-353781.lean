import OMAStatements.S_mo_353781
import Mathlib
-- ID: mo-353781
-- UTC: 2026-12-25T22:21:59Z
-- SHA: a8f1671ec2cbbed0a5564720bd011c1e57a89257
-- Model: GPT-6
open OMA.S_mo_353781
open Fm Function
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_353781.main := by
  classical
  have inv (p : Fm) {A : Type} (E : A → A → Prop) (v w : ℕ → A)
      (h : ∀ i ∈ p.fv, v i = w i) : p.sat E v ↔ p.sat E w := by
    induction p generalizing v w with
    | eq i j | mem i j => simp [sat, h i (by simp [fv]), h j (by simp [fv])]
    | neg p ih => exact not_congr (ih v w h)
    | and p q ip iq =>
      exact and_congr (ip v w fun i hi => h i (by simp [fv, hi]))
        (iq v w fun i hi => h i (by simp [fv, hi]))
    | ex i p ih =>
      apply exists_congr
      intro a
      apply ih
      intro j hj
      by_cases e : j = i
      · simp [e]
      simp [e, h j (by simp [fv, hj, e])]
  have closed (p : Fm) (hp : p.fv = ∅) {A : Type} (E : A → A → Prop) (v : ℕ → A) :
      Models A E p ↔ p.sat E v :=
    ⟨fun h => h v, fun h w => (inv p E v w (by simp [hp])).mp h⟩
  have upd {A : Type} (v : ℕ → A) (r : ℕ → ℕ) (hr : Injective r) (i : ℕ) (a : A) :
      update v (r i) a ∘ r = update (v ∘ r) i a := by
    funext j
    simp [update_apply, hr.eq_iff]
  have rename (r : ℕ → ℕ) (hr : Injective r) (p : Fm) (hp : IsD0 p) :
      ∃ q : Fm, IsD0 q ∧ (∀ j, j ∈ q.fv ↔ ∃ i ∈ p.fv, r i = j) ∧
        ∀ (A : Type) (E : A → A → Prop) (v : ℕ → A), q.sat E v ↔ p.sat E (v ∘ r) := by
    induction hp with
    | eq i j => exact ⟨eq (r i) (r j), .eq _ _, by simp [fv, eq_comm], by simp [sat]⟩
    | mem i j => exact ⟨mem (r i) (r j), .mem _ _, by simp [fv, eq_comm], by simp [sat]⟩
    | neg _ ih =>
      obtain ⟨q,hq,f,s⟩ := ih
      exact ⟨neg q, .neg hq, f, by simp [sat,s]⟩
    | and _ _ ih ik =>
      obtain ⟨q,hq,f,s⟩ := ih
      obtain ⟨t,ht,g,u⟩ := ik
      refine ⟨and q t, .and hq ht, ?_, by simp [sat,s,u]⟩
      simp only [fv, Finset.mem_union, f, g]
      grind
    | @bex i j p ne _ ih =>
      obtain ⟨q,hq,f,s⟩ := ih
      refine ⟨ex (r i) (and (mem (r i) (r j)) q), .bex (hr.ne ne) hq, ?_, ?_⟩
      · simp only [fv, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, f]
        have hin : ∀ a b, r a = r b → a = b := fun _ _ he => hr he
        grind
      · intro A E v
        simp only [sat, s, upd v r hr, update_self, update_of_ne (hr.ne ne.symm),
          update_of_ne ne.symm, comp_apply]
  have fe (l : List ℕ) (p : Fm) (j : ℕ) :
      j ∈ (exs l p).fv ↔ j ∉ l ∧ j ∈ p.fv := by
    induction l with
    | nil => simp [exs]
    | cons i l ih => simp [exs, fv, ih, not_or, and_assoc]
  have fa (l : List ℕ) (p : Fm) (j : ℕ) :
      j ∈ (alls l p).fv ↔ j ∉ l ∧ j ∈ p.fv := by
    induction l with
    | nil => simp [alls]
    | cons i l ih => simp [alls, fv, ih, not_or, and_assoc]
  let r := fun i : ℕ => 2*i
  let t := fun i : ℕ => 2*i+1
  have hr : Injective r := by intro i j h; unfold r at h; omega
  have ht : Injective t := by intro i j h; unfold t at h; omega
  have sa {A : Type} (E : A → A → Prop) (i : ℕ) (l : List ℕ) (p : Fm) (v : ℕ → A) :
      (alls (i::l) p).sat E v ↔ ∀ a, (alls l p).sat E (update v i a) := by
    simp [alls, sat]
  have se {A : Type} (E : A → A → Prop) (i : ℕ) (l : List ℕ) (p : Fm) (v : ℕ → A) :
      (exs (i::l) p).sat E v ↔ ∃ a, (exs l p).sat E (update v i a) := Iff.rfl
  have mergealls {A : Type} [Nonempty A] (E : A → A → Prop) (p d e : Fm)
      (h : ∀ v, p.sat E v ↔ (d.sat E (v ∘ r) → e.sat E (v ∘ t)))
      (x y : List ℕ) (v : ℕ → A) :
      (alls (x.map r ++ y.map t) p).sat E v ↔
        ((exs x d).sat E (v ∘ r) → (alls y e).sat E (v ∘ t)) := by
    have left (P : A → Prop) (Q : Prop) :
        (∀ a, P a → Q) ↔ ((∃ a, P a) → Q) := by
      by_cases hq : Q <;> simp [hq]
    have right (P : Prop) (Q : A → Prop) :
        (∀ a, P → Q a) ↔ (P → ∀ a, Q a) := by
      by_cases hp : P <;> simp [hp]
    induction x generalizing v with
    | nil =>
      simp only [List.map_nil, List.nil_append, exs]
      induction y generalizing v with
      | nil => exact h v
      | cons i l ih =>
        have same (a : A) : update v (t i) a ∘ r = v ∘ r := by
          funext j
          exact update_of_ne (by unfold r t; omega : r j ≠ t i) _ _
        simp only [List.map_cons, sa, ih, upd v t ht, same, right]
    | cons i l ih =>
      have same (a : A) : update v (r i) a ∘ t = v ∘ t := by
        funext j
        exact update_of_ne (by unfold r t; omega : t j ≠ r i) _ _
      simp only [List.map_cons, List.cons_append, sa, se, ih, upd v r hr, same, left]
  have mergeexs {A : Type} [Nonempty A] (E : A → A → Prop) (p d e : Fm)
      (h : ∀ v, p.sat E v ↔ (d.sat E (v ∘ r) → e.sat E (v ∘ t)))
      (x y : List ℕ) (v : ℕ → A) :
      (exs (x.map r ++ y.map t) p).sat E v ↔
        ((alls x d).sat E (v ∘ r) → (exs y e).sat E (v ∘ t)) := by
    have left (P : A → Prop) (Q : Prop) :
        (∃ a, P a → Q) ↔ ((∀ a, P a) → Q) := by
      by_cases hq : Q <;> simp [hq]
    have right (P : Prop) (Q : A → Prop) :
        (∃ a, P → Q a) ↔ (P → ∃ a, Q a) := by
      by_cases hp : P <;> simp [hp]
    induction x generalizing v with
    | nil =>
      simp only [List.map_nil, List.nil_append, alls]
      induction y generalizing v with
      | nil => exact h v
      | cons i l ih =>
        have same (a : A) : update v (t i) a ∘ r = v ∘ r := by
          funext j
          exact update_of_ne (by unfold r t; omega : r j ≠ t i) _ _
        simp only [List.map_cons, se, ih, upd v t ht, same, right]
    | cons i l ih =>
      have same (a : A) : update v (r i) a ∘ t = v ∘ t := by
        funext j
        exact update_of_ne (by unfold r t; omega : t j ≠ r i) _ _
      simp only [List.map_cons, List.cons_append, sa, se, ih, upd v r hr, same, left]

  constructor
  · intro T S hs σ hσ
    have transfer : SamePi2 (insert σ T) (insert σ S) := by
      intro π hπ
      obtain ⟨fs,x,y,d,hd,rfl⟩ := hσ
      obtain ⟨fp,u,w,e,he,rfl⟩ := hπ
      obtain ⟨D,hD,fD,sD⟩ := rename r hr d hd
      obtain ⟨B,hB,fB,sB⟩ := rename t ht e he
      let p := neg (and D (neg B))
      let q := alls (x.map r ++ u.map t) (exs (y.map r ++ w.map t) p)
      have fq : q.fv = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        simp only [q, fa, fe, p, fv, Finset.mem_union, fD, fB] at hj
        rcases hj with ⟨h1,h2,(⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)⟩
        · have hi' : r i ∉ x.map r ++ u.map t := h1
          have hx : i ∉ x := fun h => hi' (List.mem_append_left _ (List.mem_map_of_mem h))
          have hy : i ∉ y := fun h => h2 (List.mem_append_left _ (List.mem_map_of_mem h))
          have h := (fe x _ i).mpr ⟨hx,(fa y d i).mpr ⟨hy,hi⟩⟩
          rw [fs] at h
          exact Finset.notMem_empty _ h
        · have hu : i ∉ u := fun h => h1 (List.mem_append_right _ (List.mem_map_of_mem h))
          have hw : i ∉ w := fun h => h2 (List.mem_append_right _ (List.mem_map_of_mem h))
          have h := (fa u _ i).mpr ⟨hu,(fe w e i).mpr ⟨hw,hi⟩⟩
          rw [fp] at h
          exact Finset.notMem_empty _ h
      have hq : IsPi2 q := ⟨fq, _, _, p, .neg (.and hD (.neg hB)), rfl⟩
      have sem (A : Type) (E : A → A → Prop) (ha : Nonempty A) :
          Models A E q ↔ (Models A E (exs x (alls y d)) → Models A E (alls u (exs w e))) := by
        let v : ℕ → A := fun _ => Classical.choice ha
        rw [closed _ fq E v, closed _ fs E (v ∘ r), closed _ fp E (v ∘ t)]
        apply mergealls E _ _ _ _ x u v
        intro z
        apply mergeexs E _ _ _ _ y w z
        intro a
        simp [p, sat, sD, sB]
      have red (U : Set Fm) :
          Entails (insert (exs x (alls y d)) U) (alls u (exs w e)) ↔ Entails U q := by
        constructor
        · intro H A E ha hu
          apply (sem A E ha).mpr
          intro h
          apply H A E ha
          simpa using And.intro h hu
        · intro H A E ha hu
          simp only [Set.forall_mem_insert] at hu
          exact (sem A E ha).mp (H A E ha hu.2) hu.1
      exact (red T).trans ((hs q hq).trans (red S).symm)
    refine ⟨transfer, ?_⟩
    let bot := alls [0] (neg (eq 0 0))
    have hb : IsPi2 bot := ⟨by simp [bot, alls, fv], [0], [], _, .neg (.eq 0 0), rfl⟩
    have hc (U : Set Fm) : Consistent U ↔ ¬ Entails U bot := by
      constructor
      · rintro ⟨A,E,⟨a⟩,h⟩ hh
        have bad := hh A E ⟨a⟩ h (fun _ => a)
        simp [bot, alls, sat] at bad
        exact bad.false a
      · intro h
        by_contra hn
        exact h fun A E ha hu => False.elim (hn ⟨A,E,ha,hu⟩)
    exact (hc _).trans ((not_congr (transfer bot hb)).trans (hc _).symm)
  · intro φ hφ
    have rel (p : Fm) : ∃ q : Fm, IsD0 q ∧
        (∀ j ∈ q.fv, j = 0 ∨ ∃ i ∈ p.fv, i+1 = j) ∧
        ∀ (A : Type) (E : A → A → Prop) (s : A) (v : ℕ → A)
          (w : ℕ → {a : A // E a s}), v 0 = s →
          (∀ i ∈ p.fv, v (i+1) = (w i).val) →
          (q.sat E v ↔ p.sat (fun a b : {a : A // E a s} => E a.val b.val) w) := by
      induction p with
      | eq i j =>
        refine ⟨eq (i+1) (j+1), .eq _ _, ?_, ?_⟩
        · simp only [fv, Finset.mem_insert, Finset.mem_singleton]; grind
        · intro A E s v w _ h
          simp [sat, h i (by simp [fv]), h j (by simp [fv]), Subtype.val_inj]
      | mem i j =>
        refine ⟨mem (i+1) (j+1), .mem _ _, ?_, ?_⟩
        · simp only [fv, Finset.mem_insert, Finset.mem_singleton]; grind
        · intro A E s v w _ h
          simp [sat, h i (by simp [fv]), h j (by simp [fv])]
      | neg p ih =>
        obtain ⟨q,hq,f,g⟩ := ih
        exact ⟨neg q, .neg hq, f, fun A E s v w h k => not_congr (g A E s v w h k)⟩
      | and p b ih ik =>
        obtain ⟨q,hq,f,g⟩ := ih
        obtain ⟨a,ha,l,m⟩ := ik
        refine ⟨and q a, .and hq ha, ?_, ?_⟩
        · simp only [fv, Finset.mem_union]; grind
        · intro A E s v w h k
          exact and_congr (g A E s v w h fun i hi => k i (by simp [fv,hi]))
            (m A E s v w h fun i hi => k i (by simp [fv,hi]))
      | ex i p ih =>
        obtain ⟨q,hq,f,g⟩ := ih
        refine ⟨ex (i+1) (and (mem (i+1) 0) q), .bex (by omega) hq, ?_, ?_⟩
        · simp only [fv, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; grind
        · intro A E s v w h k
          have step (a : {x : A // E x s}) :=
            g A E s (update v (i+1) a.val) (update w i a) (by simp [h]) (by
              intro j hj
              by_cases hj' : j = i
              · simp [hj']
              simp [hj', k j (by simp [fv,hj,hj'])])
          simp only [sat, update_self, update_of_ne (Nat.succ_ne_zero i).symm, h]
          constructor
          · rintro ⟨a,ha,hq'⟩
            exact ⟨⟨a,ha⟩,(step ⟨a,ha⟩).mp hq'⟩
          · rintro ⟨a,ha⟩
            exact ⟨a.val,a.property,(step a).mpr ha⟩
    obtain ⟨q,hq,f,g⟩ := rel φ
    have sub (j : ℕ) (hj : j ∈ q.fv) : j = 0 := by
      simpa [hφ] using f j hj
    let d := and (mem 1 0) q
    let σ := exs [0,1] d
    have fs : σ.fv = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      simp only [σ, d, fe, List.mem_cons, List.not_mem_nil, fv, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hj
      grind
    refine ⟨σ, ⟨fs,[0,1],[],d,.and (.mem 1 0) hq,rfl⟩, ?_⟩
    intro A E ha
    let v : ℕ → A := fun _ => Classical.choice ha
    rw [closed σ fs E v]
    simp only [σ, exs, d, sat, update_self, update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    constructor
    · rintro ⟨s,a,ha',h⟩
      refine ⟨s,⟨a,ha'⟩,?_⟩
      intro w
      exact (g A E s (update (update v 0 s) 1 a) w (by simp) (by simp [hφ])).mp h
    · rintro ⟨s,⟨a,ha'⟩,h⟩
      let w : ℕ → {x : A // E x s} := fun _ => ⟨a,ha'⟩
      exact ⟨s,a,ha',(g A E s (update (update v 0 s) 1 a) w (by simp)
        (by simp [hφ])).mpr (h w)⟩
