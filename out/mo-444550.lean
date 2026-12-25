import OMAStatements.S_mo_444550
import Mathlib
-- ID: mo-444550
-- UTC: 2026-12-25T14:57:14Z
-- SHA: 740a566f2615d7808e0bfad673911d8b444c71df
-- Model: GPT-6

open OMA.S_mo_444550 ZFSet Function

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_444550.main := by
  classical
  intro p hp
  have rel : ∀ (q : Fm) (a b : Ordinal), b < a →
      ∀ (s t : ℕ → ZFSet) (S T : ℕ → Set ZFSet), t 0 = V_ b →
      (∀ i, t (2*i+1) = s i) → (∀ i x, x ∈ t (2*i+2) ↔ x ∈ S i) →
      (Sat a t T q.rel ↔ Sat b s S q) := by
    intro q a b hab
    have anchor := hp a
    clear anchor
    induction q with
    | mem i j | eq i j | lev i | cls i j =>
      intro s t S T h0 h1 h2
      simp only [Fm.rel, Sat, h1, h2]
    | neg q ih =>
      intro s t S T h0 h1 h2
      simpa only [Fm.rel, Sat] using not_congr (ih s t S T h0 h1 h2)
    | and q r ih jh =>
      intro s t S T h0 h1 h2
      simpa only [Fm.rel, Sat] using and_congr (ih s t S T h0 h1 h2) (jh s t S T h0 h1 h2)
    | all i q ih =>
      intro s t S T h0 h1 h2
      have e (x : ZFSet) := ih (update s i x) (update t (2*i+1) x) S T
        (by simp [h0]) (by
          intro j
          by_cases h : j = i
          · subst j; simp
          · rw [update_of_ne (show 2*j+1 ≠ 2*i+1 by omega), update_of_ne h, h1])
        (by intro j y; rw [update_of_ne (show 2*j+2 ≠ 2*i+1 by omega), h2])
      simp only [Fm.rel, Sat, update_self, update_of_ne (show 0 ≠ 2*i+1 by omega), h0, e,
        not_and, not_not]
      exact ⟨fun h x hx => h x (vonNeumann_subset_of_le hab.le hx) hx, fun h x _ => h x⟩
    | allC i q ih =>
      intro s t S T h0 h1 h2
      have e (x : ZFSet) (X : Set ZFSet) (hx : ∀ y, y ∈ x ↔ y ∈ X) :=
        ih s (update t (2*i+2) x) (update S i X) T (by simp [h0])
          (by intro j; rw [update_of_ne (show 2*j+1 ≠ 2*i+2 by omega), h1])
          (by
            intro j y
            by_cases h : j = i
            · subst j; simp only [update_self, hx]
            · rw [update_of_ne (show 2*j+2 ≠ 2*i+2 by omega), update_of_ne h, h2])
      have sub (x : ZFSet) (hx : x ∈ V_ a) :
          Sat a (update t (2*i+2) x) T (Fm.sub (2*i+2) 0) ↔ x ⊆ V_ b := by
        simp only [Fm.sub, Sat, update_self, Nat.add_zero,
          update_of_ne (show 2*i+2 ≠ 2*i+2+1 by omega),
          update_of_ne (show 0 ≠ 2*i+2+1 by omega), update_of_ne (show 0 ≠ 2*i+2 by omega),
          h0, not_and, not_not]
        exact ⟨fun h _ hy => h _ (isTransitive_vonNeumann a x hx hy) hy, fun h _ _ hy => h hy⟩
      rw [Fm.rel, Sat, Sat]
      simp only [Sat, not_and, not_not]
      constructor
      · intro h X hX
        let x := ZFSet.sep (fun y => y ∈ X) (V_ b)
        have hs : x ⊆ V_ b := fun _ hy => (mem_sep.mp hy).1
        have hx := mem_vonNeumann_of_subset hs (vonNeumann_mem_of_lt hab)
        exact (e x X (fun y => mem_sep.trans ⟨And.right, fun hy => ⟨hX y hy, hy⟩⟩)).mp
          (h x hx ((sub x hx).mpr hs))
      · intro h x hx hs
        exact (e x {y | y ∈ x} (fun _ => Iff.rfl)).mpr (h _ (fun _ hy => (sub x hx).mp hs hy))
  have semantics (q : Fm) (hq : Sentence q) (a : Ordinal) (s : ℕ → ZFSet)
      (S : ℕ → Set ZFSet) :
      Sat a s S q.prime ↔ ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b q := by
    have anchor := hp a
    have e (t : ℕ → ZFSet) (b : Ordinal) (hb : b < a) (ht : t 0 = V_ b) :
        Sat a t S q.rel ↔ Holds b q :=
      (rel q a b hb (fun i => t (2*i+1)) t (fun i => {x | x ∈ t (2*i+2)}) S ht
        (fun _ => rfl) (fun _ _ => Iff.rfl)).trans (hq b _ _ _ _)
    simp only [Fm.prime, Sat, update_self, update_of_ne (show 1 ≠ (0 : ℕ) by decide),
      not_forall, not_not, exists_prop]
    constructor
    · intro h c hc
      obtain ⟨y, hy, ⟨b, rfl⟩, hcb, hq'⟩ := h (V_ c) (vonNeumann_mem_of_lt hc)
      have hb := vonNeumann_mem_vonNeumann_iff.mp hy
      exact ⟨b, vonNeumann_mem_vonNeumann_iff.mp hcb, hb,
        (e _ b hb (update_self ..)).mp hq'⟩
    · intro h x hx
      obtain ⟨b, hxb, hb, hq'⟩ := h _ (mem_vonNeumann.mp hx)
      exact ⟨V_ b, vonNeumann_mem_of_lt hb, ⟨b, rfl⟩, mem_vonNeumann.mpr hxb,
        (e _ b hb (update_self ..)).mpr hq'⟩
  have sent (q : Fm) (hq : Sentence q) : Sentence q.prime :=
    fun a s t S T => (semantics q hq a s S).trans (semantics q hq a t T).symm
  have reflect (q : Fm) (hq : Sentence q) (a : Ordinal) (ha : Refl a)
      (h : Holds a q) (c : Ordinal) (hc : c < a) :
      ∃ b, c < b ∧ b < a ∧ Holds b q := by
    have anchor := hp a
    obtain ⟨b, hb, hcb, hq'⟩ := ha q (V_ c) (vonNeumann_mem_of_lt hc) ∅
      (by simp) ((hq a _ _ _ _).mp h)
    exact ⟨b, vonNeumann_mem_vonNeumann_iff.mp hcb, hb, (hq b _ _ _ _).mp hq'⟩
  have it (n : ℕ) : Sentence (Fm.prime^[n] p) := by
    induction n with
    | zero => exact hp
    | succ n ih => rw [iterate_succ_apply']; exact sent _ ih
  have many (n : ℕ) : ∃ q : Fm, Sentence q ∧
      ∀ a : Ordinal, Holds a q ↔ ∀ m ≤ n, Holds a (Fm.prime^[m] p) := by
    induction n with
    | zero =>
      refine ⟨p, hp, ?_⟩
      intro a
      have anchor := hp a
      simp
    | succ n ih =>
      obtain ⟨q, hq, eq⟩ := ih
      refine ⟨.and q (Fm.prime^[n+1] p), ?_, ?_⟩
      · intro a s t S T
        simp only [Sat]
        exact and_congr (hq a s t S T) (it (n+1) a s t S T)
      · intro a
        change Holds a q ∧ Holds a (Fm.prime^[n+1] p) ↔ _
        rw [eq]
        constructor
        · rintro ⟨h, h'⟩ m hm
          rcases Nat.eq_or_lt_of_le hm with rfl | hl
          · exact h'
          · exact h m (by omega)
        · exact fun h => ⟨fun m hm => h m (by omega), h _ le_rfl⟩
  have iter (a : Ordinal) (ha : Refl a) (h : Holds a p) (n : ℕ) :
      Holds a (Fm.prime^[n] p) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (semantics _ (it n) a _ _).mpr (reflect _ (it n) a ha ih)
  have first (q : Fm) : q.rel.FirstOrder := by
    induction q <;> simp_all only [Fm.rel, Fm.FirstOrder, Fm.sub, and_self]
  refine ⟨⟨sent p hp, ?_, fun a => semantics p hp a _ _⟩, ?_, ?_, ?_⟩
  · simp [Fm.prime, Fm.FirstOrder, first]
  · intro a ha h n
    refine ⟨iter a ha h n, ?_⟩
    obtain ⟨q, hq, eq⟩ := many n
    intro c hc
    obtain ⟨b, hcb, hb, h'⟩ := reflect q hq a ha ((eq a).mpr (fun m _ => iter a ha h m)) c hc
    exact ⟨b, hcb, hb, (eq b).mp h'⟩
  · intro a ha hr h
    have down (d : Ordinal) (hd : 0 < d) (r : Refl d) (v : Holds d p) :
        ∃ b, 0 < b ∧ b < d ∧ Holds b p.prime :=
      reflect _ (sent p hp) d r (iter d r v 1) 0 hd
    obtain ⟨b, hb, hba, hv⟩ := down a ha hr h
    obtain ⟨d, ⟨hd, hd'⟩, hmin⟩ := wellFounded_lt.has_min
      {d : Ordinal | 0 < d ∧ Holds d p.prime} ⟨b, hb, hv⟩
    refine ⟨d, hd, lt_of_le_of_lt (le_of_not_gt (hmin b ⟨hb, hv⟩)) hba, hd', ?_⟩
    rintro ⟨v, r⟩
    obtain ⟨e, he, hed, hev⟩ := down d hd r v
    exact hmin e ⟨he, hev⟩ hed
  · intro hex
    obtain ⟨a, ⟨ha, h⟩, hmin⟩ := wellFounded_lt.has_min
      {a : Ordinal | 0 < a ∧ Holds a p} hex
    have hn : ¬ Holds a p.prime := by
      intro hv
      obtain ⟨b, hb, hba, hv'⟩ := (semantics p hp a _ _).mp hv 0 ha
      exact hmin b ⟨hb, hv'⟩ hba
    exact ⟨a, ha, h, hn, fun r => hn (iter a r h 1)⟩

