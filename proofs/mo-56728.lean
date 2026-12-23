import OMAStatements.S_mo_56728
import Mathlib
-- ID: mo-56728
-- UTC: 2026-12-23T13:02:15Z
-- SHA: b9a9360013ce941b0fd52003eca93b6d22314ba9
-- Model: GPT-6

open OMA.S_mo_56728

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  classical
  let path (B : Type) (R : B → B → Prop) : ℕ → B → Prop :=
    Nat.rec (motive := fun _ => B → Prop) (fun x => ¬ R x x ∧ ¬ ∃ y, R x y)
      (fun _ f x => ∃ y, ¬ R y y ∧ R x y ∧ f y)
  have chain (B : Type) (R : B → B → Prop) (n : ℕ) (s : Fin 3 → B)
      (i j : Fin 3) (h : i ≠ j) :
      (chainTo n i j).holds R s ↔ path B R n (s i) := by
    induction n generalizing s i j with
    | zero => simp [chainTo, PureFml.holds, h, path]
    | succ n ih =>
      simp only [chainTo, PureFml.holds, Function.update_self,
        Function.update_of_ne h, ih _ j i h.symm]
      rfl
  have transfer (φ : MixFml) : ∃ N : ℕ, ∀ (A B : Type) (E : A → A → Prop)
      (P : ℕ → A → Prop) (R : B → B → Prop) (f : A → B),
      (∀ y, R y y ↔ ∃ x, f x = y) →
      (∀ x y, E x y ↔ ∃ z, ¬ R z z ∧ R (f x) z ∧ R z (f y)) →
      (∀ k < N, ∀ x, P k x ↔ path B R (k+2) (f x)) →
      ∀ s, φ.holds E P s ↔ (relativize φ).holds R (f ∘ s) := by
    induction φ with
    | atomE i j =>
      refine ⟨0, ?_⟩
      intro A B E P R f hr he hp s
      have h : ∀ a b, a ≠ spareVar a b ∧ b ≠ spareVar a b := by decide
      simp only [MixFml.holds, relativize, viaWitness, PureFml.holds,
        Function.update_self, Function.update_of_ne (h i j).1,
        Function.update_of_ne (h i j).2, Function.comp_apply, he]
    | atomP k i =>
      refine ⟨k+1, ?_⟩
      intro A B E P R f hr he hp s
      have h : ∀ a, a ≠ nextVar a := by decide
      rw [MixFml.holds, relativize, chain _ _ _ _ _ _ (h i)]
      exact hp k (by omega) _
    | neg φ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n, ?_⟩
      intro A B E P R f hr he hp s
      rw [MixFml.holds, relativize, PureFml.holds, hn A B E P R f hr he hp]
    | conj φ ψ ih ih' =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := ih'
      refine ⟨n+m, ?_⟩
      intro A B E P R f hr he hp s
      rw [MixFml.holds, relativize, PureFml.holds]
      exact and_congr (hn A B E P R f hr he (fun k hk => hp k (by omega)) s)
        (hm A B E P R f hr he (fun k hk => hp k (by omega)) s)
    | exi i φ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n, ?_⟩
      intro A B E P R f hr he hp s
      have upd (x : A) : f ∘ Function.update s i x = Function.update (f ∘ s) i (f x) := by
        funext j
        by_cases h : j = i <;> simp [h]
      simp only [MixFml.holds, relativize, PureFml.holds, Function.update_self,
        hn A B E P R f hr he hp, upd, hr]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨f x, ⟨x, rfl⟩, hx⟩
      · rintro ⟨_, ⟨x, rfl⟩, hx⟩
        exact ⟨x, hx⟩
  have encode (φ : MixFml) (A : Type) (E : A → A → Prop) (P : ℕ → A → Prop)
      (s : Fin 3 → A) (hs : φ.holds E P s) :
      ∃ B : Type, (Finite A → Finite B) ∧ ∃ (R : B → B → Prop) (t : Fin 3 → B),
        (toPure φ).holds R t := by
    obtain ⟨N, ht⟩ := transfer φ
    let B := A ⊕ A ⊕ Fin (N+2)
    let f : A → B := Sum.inl
    let g : Fin (N+2) → B := fun i => .inr (.inr i)
    let R : B → B → Prop
      | .inl x, .inl y => x = y
      | .inl x, .inr (.inl y) => x = y
      | .inl x, .inr (.inr i) => P (i.val - 1) x
      | .inr (.inl x), .inl y => E x y
      | .inr (.inr i), .inr (.inr j) => i.val = j.val + 1
      | _, _ => False
    have hr (y : B) : R y y ↔ ∃ x, f x = y := by
      rcases y with x | x | i <;> simp [R, f]
    have he (x y : A) : E x y ↔ ∃ z, ¬ R z z ∧ R (f x) z ∧ R z (f y) := by
      constructor
      · exact fun h => ⟨.inr (.inl x), id, rfl, h⟩
      · rintro ⟨z, hz, hx, hy⟩
        rcases z with a | b | i
        · exact (hz rfl).elim
        · change x = b at hx
          subst b
          exact hy
        · exact False.elim hy
    have step (n : ℕ) (x : B) : path B R (n+1) x ↔
        ∃ y, ¬ R y y ∧ R x y ∧ path B R n y := Iff.rfl
    have irr (i : Fin (N+2)) : ¬ R (g i) (g i) := by simp [R, g]
    have count (n : ℕ) (i : Fin (N+2)) : path B R n (g i) ↔ i.val = n := by
      induction n generalizing i with
      | zero =>
        change (¬ R (g i) (g i) ∧ ¬ ∃ y, R (g i) y) ↔ _
        constructor
        · intro h
          by_contra hn
          exact h.2 ⟨g ⟨i.val-1, by omega⟩, show i.val = i.val-1+1 by omega⟩
        · intro h
          refine ⟨irr i, ?_⟩
          rintro ⟨a | b | j, hj⟩
          · exact hj
          · exact hj
          · change i.val = j.val + 1 at hj
            omega
      | succ n ih =>
        rw [step]
        constructor
        · rintro ⟨a | b | j, _, hj, hp⟩
          · exact False.elim hj
          · exact False.elim hj
          · change i.val = j.val + 1 at hj
            exact hj.trans (congrArg Nat.succ ((ih j).mp hp))
        · intro h
          let j : Fin (N+2) := ⟨n, by omega⟩
          exact ⟨g j, irr j, h, (ih j).mpr rfl⟩
    have hp (k : ℕ) (hk : k < N) (x : A) : P k x ↔ path B R (k+2) (f x) := by
      change P k x ↔ path B R ((k+1)+1) (f x)
      refine Iff.trans ?_ (step (k+1) (f x)).symm
      constructor
      · intro h
        let i : Fin (N+2) := ⟨k+1, by omega⟩
        exact ⟨g i, irr i, h, (count _ i).mpr rfl⟩
      · rintro ⟨a | b | i, hy, hx, hm⟩
        · exact (hy rfl).elim
        · obtain ⟨z, hz, hb, _⟩ := (step k _).mp hm
          rcases z with c | c | j
          · exact (hz rfl).elim
          · exact False.elim hb
          · exact False.elim hb
        · change P (i.val - 1) x at hx
          rw [(count (k+1) i).mp hm] at hx
          exact hx
    refine ⟨B, fun _ => by unfold B; infer_instance, R, f ∘ s, ?_⟩
    simp only [toPure, PureFml.holds]
    exact ⟨rfl, rfl, rfl, (ht A B E P R f hr he hp s).mp hs⟩
  have decode (φ : MixFml) (B : Type) (R : B → B → Prop) (t : Fin 3 → B)
      (h : (toPure φ).holds R t) :
      ∃ A : Type, (Finite B → Finite A) ∧ ∃ (E : A → A → Prop) (P : ℕ → A → Prop)
        (s : Fin 3 → A), φ.holds E P s := by
    simp only [toPure, PureFml.holds] at h
    have hr (i : Fin 3) : R (t i) (t i) := by
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
    let A := {x // R x x}
    let E (x y : A) := ∃ z, ¬ R z z ∧ R x.val z ∧ R z y.val
    let P (k : ℕ) (x : A) := path B R (k+2) x.val
    let s : Fin 3 → A := fun i => ⟨t i, hr i⟩
    obtain ⟨N, ht⟩ := transfer φ
    refine ⟨A, fun _ => by unfold A; infer_instance, E, P, s,
      (ht A B E P R Subtype.val ?_ (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) s).mpr h.2.2.2⟩
    intro y
    exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩
  have sat (φ : MixFml) : φ.Satisfiable ↔ (toPure φ).Satisfiable := by
    constructor
    · rintro ⟨A, _, E, P, s, h⟩
      obtain ⟨B, _, R, t, ht⟩ := encode φ A E P s h
      exact ⟨B, ⟨t 0⟩, R, t, ht⟩
    · rintro ⟨B, _, R, t, h⟩
      obtain ⟨A, _, E, P, s, hs⟩ := decode φ B R t h
      exact ⟨A, ⟨s 0⟩, E, P, s, hs⟩
  refine ⟨sat, ?_, ?_, ?_⟩
  · intro φ
    constructor
    · rintro ⟨A, fa, _, E, P, s, h⟩
      obtain ⟨B, hf, R, t, ht⟩ := encode φ A E P s h
      haveI := hf inferInstance
      exact ⟨B, Fintype.ofFinite B, ⟨t 0⟩, R, t, ht⟩
    · rintro ⟨B, fb, _, R, t, h⟩
      obtain ⟨A, hf, E, P, s, hs⟩ := decode φ B R t h
      haveI := hf inferInstance
      exact ⟨A, Fintype.ofFinite A, ⟨s 0⟩, E, P, s, hs⟩
  · intro φ
    constructor
    · intro hv B hb R t
      rw [toPureValid, PureFml.holds]
      intro h
      obtain ⟨A, ha, E, P, s, hs⟩ := (sat (.neg φ)).mpr ⟨B, hb, R, t, h⟩
      rw [MixFml.holds] at hs
      exact hs (hv A E P s)
    · intro hv A ha E P s
      by_contra h
      obtain ⟨B, hb, R, t, ht⟩ := (sat (.neg φ)).mp
        ⟨A, ha, E, P, s, by rw [MixFml.holds]; exact h⟩
      have hn := hv B R t
      rw [toPureValid, PureFml.holds] at hn
      exact hn ht
  · intro ψ
    have lift (A : Type) (R : A → A → Prop) (P : ℕ → A → Prop) (s : Fin 3 → A) :
        ψ.holds R s ↔ (liftPure ψ).holds R P s := by
      induction ψ generalizing s <;> simp_all only [liftPure, PureFml.holds, MixFml.holds]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨A, ha, R, s, h⟩
      exact ⟨A, ha, R, fun _ _ => False, s, (lift _ _ _ _).mp h⟩
    · rintro ⟨A, ha, R, P, s, h⟩
      exact ⟨A, ha, R, s, (lift _ _ P _).mpr h⟩
    · rintro ⟨A, fa, ha, R, s, h⟩
      exact ⟨A, fa, ha, R, fun _ _ => False, s, (lift _ _ _ _).mp h⟩
    · rintro ⟨A, fa, ha, R, P, s, h⟩
      exact ⟨A, fa, ha, R, s, (lift _ _ P _).mpr h⟩
    · intro h A ha R P s
      exact (lift _ _ P _).mp (h A R s)
    · intro h A ha R s
      exact (lift _ _ (fun _ _ => False) _).mpr (h A R _ s)
