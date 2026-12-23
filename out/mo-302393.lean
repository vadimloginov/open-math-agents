import OMAStatements.S_mo_302393
import Mathlib
-- ID: mo-302393
-- UTC: 2026-12-23T03:47:43Z
-- SHA: 24509cd806d36a4003c0d6f9e052f392a423153d
-- Model: GPT-6

open OMA.S_mo_302393

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_302393.main := by
  classical
  intro V O h
  obtain ⟨a,b,c,ab,ac,bc⟩ := h
  constructor
  · rintro ⟨σ,un,ii,nd⟩
    have third (x y : O) : ∃ z, x ≠ z ∧ y ≠ z := by
      by_cases h : x ≠ a ∧ y ≠ a
      · exact ⟨a,h⟩
      by_cases k : x ≠ b ∧ y ≠ b
      · exact ⟨b,k⟩
      exact ⟨c, by grind⟩
    let rank (r : O → ℕ) : Pref O :=
      ⟨fun x y => r x < r y, fun _ _ h => not_lt_of_ge h.le,
        fun x y z h => lt_or_ge (r x) (r z) |>.imp_right fun k => k.trans_lt h⟩
    have make (x y z : O) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
        (i j k : V → ℕ) : ∃ f : V → Pref O, ∀ v,
        ((f v).1 x y ↔ i v < j v) ∧ ((f v).1 y x ↔ j v < i v) ∧
        ((f v).1 x z ↔ i v < k v) ∧ ((f v).1 z x ↔ k v < i v) ∧
        ((f v).1 z y ↔ k v < j v) ∧ ((f v).1 y z ↔ j v < k v) := by
      refine ⟨fun v => rank (fun u => if u = x then i v else if u = y then j v else k v), ?_⟩
      intro v
      simp [rank, xy.symm, xz.symm, yz.symm]
    let W (s : Set V) (x y : O) := ∀ f : V → Pref O,
      (∀ v, ((f v).1 x y ↔ v ∈ s) ∧ ((f v).1 y x ↔ v ∉ s)) → (σ f).1 x y
    let D (s : Set V) (x y : O) := ∀ f : V → Pref O,
      (∀ v ∈ s, (f v).1 x y) → (σ f).1 x y
    have weak {s x y} (h : D s x y) : W s x y :=
      fun f hf => h f fun v hv => (hf v).1.mpr hv
    have tr (p : Pref O) {x y z} (h : p.1 x y) (k : p.1 y z) : p.1 x z :=
      (p.2.2 x y z h).resolve_right (p.2.1 y z k)
    have move {s x y z} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
        (h : W s x y) : D s x z ∧ D s z y := by
      constructor
      · intro f hf
        obtain ⟨g,hg⟩ := make x y z xy xz yz
          (fun v => if (f v).1 x z then 1 else if (f v).1 z x then 3 else 2)
          (fun v => if v ∈ s then 2 else 0)
          (fun v => if v ∈ s then 3 else 2)
        have u := h g (by
          intro v
          rw [(hg v).1, (hg v).2.1]
          by_cases hv : v ∈ s
          · simp [hv,hf v hv]
          · simp [hv]; split_ifs <;> decide)
        have t := un y z g (by
          intro v
          rw [(hg v).2.2.2.2.2]
          split <;> decide)
        apply (ii x z g f ?_).1.mp (tr _ u t)
        intro v
        unfold AgreeOn
        rw [(hg v).2.2.1, (hg v).2.2.2.1]
        have e := (f v).2.1 x z
        specialize hf v
        grind
      · intro f hf
        obtain ⟨g,hg⟩ := make x y z xy xz yz
          (fun v => if v ∈ s then 1 else 4)
          (fun v => if (f v).1 z y then 3 else if (f v).1 y z then 1 else 2)
          (fun v => if v ∈ s then 0 else 2)
        have u := h g (by
          intro v
          rw [(hg v).1, (hg v).2.1]
          by_cases hv : v ∈ s
          · simp [hv,hf v hv]
          · simp [hv]; split_ifs <;> decide)
        have t := un z x g (by
          intro v
          rw [(hg v).2.2.2.1]
          split <;> decide)
        apply (ii z y g f ?_).1.mp (tr _ t u)
        intro v
        unfold AgreeOn
        rw [(hg v).2.2.2.2.1, (hg v).2.2.2.2.2]
        have e := (f v).2.1 z y
        specialize hf v
        grind
    let F (s : Set V) := ∀ x y, x ≠ y → D s x y
    have allPairs {s x y} (xy : x ≠ y) (h : W s x y) : F s := by
      have row (v : O) (xv : x ≠ v) : D s x v := by
        by_cases e : y = v
        · subst v
          obtain ⟨z,xz,yz⟩ := third x y
          exact (move xz xy yz.symm (weak (move xy xz yz h).1)).1
        exact (move xy xv e h).1
      intro u v uv
      by_cases xu : x = u
      · subst u; exact row v uv
      by_cases xv : x = v
      · subst v
        obtain ⟨z,xz,uz⟩ := third x u
        exact (move uz uv xz.symm (weak (move xz xu uz.symm (weak (row z xz))).2)).1
      exact (move xv xu uv.symm (weak (row v xv))).2
    have win {s : Set V} {x y : O} (xy : x ≠ y) (f : V → Pref O)
        (hp : ∀ v, ((f v).1 x y ↔ v ∈ s) ∧ ((f v).1 y x ↔ v ∉ s))
        (h : (σ f).1 x y) : F s := by
      apply allPairs xy
      intro g hg
      exact (ii x y f g (fun v =>
        ⟨(hp v).1.trans (hg v).1.symm, (hp v).2.trans (hg v).2.symm⟩)).1.mp h
    have top : F Set.univ := fun x y _ f hf => un x y f fun v => hf v trivial
    have splitF {s : Set V} (hs : F s) (t : Set V) : F (s ∩ t) ∨ F (s ∩ tᶜ) := by
      obtain ⟨f,hf⟩ := make a b c ab ac bc
        (fun v => if v ∈ s then (if v ∈ t then 0 else 1) else 2)
        (fun v => if v ∈ s then (if v ∈ t then 1 else 2) else 0)
        (fun v => if v ∈ s then (if v ∈ t then 2 else 0) else 1)
      have p := hs a b ab f (by
        intro v hv
        rw [(hf v).1]
        simp only [if_pos hv]
        split <;> decide)
      rcases (σ f).2.2 a b c p with q | q
      · left
        refine win ac f ?_ q
        intro v
        rw [(hf v).2.2.1, (hf v).2.2.2.1]
        by_cases vs : v ∈ s <;> by_cases vt : v ∈ t <;> simp [vs,vt]
      · right
        refine win bc.symm f ?_ q
        intro v
        rw [(hf v).2.2.2.2.1, (hf v).2.2.2.2.2]
        by_cases vs : v ∈ s <;> by_cases vt : v ∈ t <;> simp [vs,vt]
    have mono {s t : Set V} (hs : F s) (st : s ⊆ t) : F t :=
      fun x y xy f hf => hs x y xy f fun v hv => hf v (st hv)
    have excl {s : Set V} (h : F s) : ¬ F sᶜ := by
      intro k
      obtain ⟨f,hf⟩ := make a b c ab ac bc (fun v => if v ∈ s then 0 else 2)
        (fun _ => 1) (fun _ => 3)
      exact (σ f).2.1 a b (h a b ab f fun v hv => (hf v).1.mpr (by simp [hv]))
        (k b a ab.symm f fun v hv => (hf v).2.1.mpr (by simp [show v ∉ s from hv]))
    let L : Filter V := {
      sets := {s | F s}
      univ_sets := top
      sets_of_superset := fun h k => mono h k
      inter_sets := fun {s t} h k =>
        (splitF h t).resolve_right (fun r => excl k (mono r Set.inter_subset_right)) }
    let U := Ultrafilter.ofComplNotMemIff L (fun s => by
      change ¬ F sᶜ ↔ F s
      exact ⟨fun h => (by simpa using splitF top s : F s ∨ F sᶜ).resolve_right h, excl⟩)
    refine ⟨U, fun v e => nd ⟨v, ?_⟩⟩
    intro f x y hv
    have hs : ({v} : Set V) ∈ U := by rw [e]; simp
    have d : F {v} := hs
    have xy : x ≠ y := by
      rintro rfl
      exact (f v).2.1 _ _ hv hv
    exact d x y xy f (by simpa using hv)
  · rintro ⟨U,hu⟩
    let P (f : V → Pref O) (x y : O) := {v | (f v).1 x y}
    have pref (f : V → Pref O) : IsPref (fun x y => P f x y ∈ U) := by
      constructor
      · intro x y h k
        obtain ⟨v,hv,kv⟩ := Ultrafilter.nonempty_of_mem
          (show P f x y ∩ P f y x ∈ U from Filter.inter_mem h k)
        exact (f v).2.1 x y hv kv
      · intro x y z h
        apply Ultrafilter.union_mem_iff.mp
        exact Filter.mem_of_superset h fun v hv => (f v).2.2 x y z hv
    let σ : (V → Pref O) → Pref O := fun f => ⟨_,pref f⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro x y f h
      exact Filter.mem_of_superset (Filter.univ_mem (f := U.toFilter)) fun v _ => h v
    · intro x y f g h
      have e : P f x y = P g x y := Set.ext fun v => (h v).1
      have k : P f y x = P g y x := Set.ext fun v => (h v).2
      change (P f x y ∈ U ↔ P g x y ∈ U) ∧ (P f y x ∈ U ↔ P g y x ∈ U)
      rw [e,k]
      simp
    · rintro ⟨v,hv⟩
      apply hu v
      apply Ultrafilter.eq_of_le
      intro s hs
      have vs : v ∈ s := Ultrafilter.mem_pure.mp hs
      let r (w : V) (x : O) : ℕ := if w ∈ s ∧ x = a then 0 else 1
      let f : V → Pref O := fun w =>
        ⟨fun x y => r w x < r w y, fun _ _ h => not_lt_of_ge h.le,
          fun x y z h => (lt_or_ge (r w x) (r w z)).imp_right fun k => k.trans_lt h⟩
      have p : P f a b ∈ U := hv f a b (by simp [f,r,vs,ab.symm])
      exact Filter.mem_of_superset p (by
        intro w hw
        simpa [P,f,r,ab.symm] using hw)
