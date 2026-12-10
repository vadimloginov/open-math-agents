import OMAStatements.S_mo_286014
import Mathlib

-- Problem: mo-286014
-- Upstream: https://mathoverflow.net/questions/286014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_286014

open OMA.S_mo_286014

def Closed (T : List BLTerm) : Prop :=
  (∀ a b, BLTerm.join a b ∈ T → a ∈ T ∧ b ∈ T) ∧
  (∀ a b, BLTerm.meet a b ∈ T → a ∈ T ∧ b ∈ T)

theorem mem_self (u : BLTerm) : u ∈ termSubterms u := by
  cases u <;> simp [termSubterms]

theorem sub_closed (u : BLTerm) : Closed (termSubterms u) := by
  induction u with
  | var n => simp [Closed, termSubterms]
  | bot => simp [Closed, termSubterms]
  | top => simp [Closed, termSubterms]
  | join x y hx hy =>
    obtain ⟨hxj, hxm⟩ := hx
    obtain ⟨hyj, hym⟩ := hy
    constructor
    · intro a b h
      simp only [termSubterms, List.mem_cons, List.mem_append, BLTerm.join.injEq] at h ⊢
      rcases h with ⟨rfl,rfl⟩ | h | h
      · exact ⟨Or.inr (Or.inl (mem_self _)), Or.inr (Or.inr (mem_self _))⟩
      · exact ⟨Or.inr (Or.inl (hxj _ _ h).1), Or.inr (Or.inl (hxj _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (hyj _ _ h).1), Or.inr (Or.inr (hyj _ _ h).2)⟩
    · intro a b h
      simp only [termSubterms, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
      simp only [termSubterms, List.mem_cons, List.mem_append]
      rcases h with h | h
      · exact ⟨Or.inr (Or.inl (hxm _ _ h).1), Or.inr (Or.inl (hxm _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (hym _ _ h).1), Or.inr (Or.inr (hym _ _ h).2)⟩
  | meet x y hx hy =>
    obtain ⟨hxj, hxm⟩ := hx
    obtain ⟨hyj, hym⟩ := hy
    constructor
    · intro a b h
      simp only [termSubterms, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
      simp only [termSubterms, List.mem_cons, List.mem_append]
      rcases h with h | h
      · exact ⟨Or.inr (Or.inl (hxj _ _ h).1), Or.inr (Or.inl (hxj _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (hyj _ _ h).1), Or.inr (Or.inr (hyj _ _ h).2)⟩
    · intro a b h
      simp only [termSubterms, List.mem_cons, List.mem_append, BLTerm.meet.injEq] at h ⊢
      rcases h with ⟨rfl,rfl⟩ | h | h
      · exact ⟨Or.inr (Or.inl (mem_self _)), Or.inr (Or.inr (mem_self _))⟩
      · exact ⟨Or.inr (Or.inl (hxm _ _ h).1), Or.inr (Or.inl (hxm _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (hym _ _ h).1), Or.inr (Or.inr (hym _ _ h).2)⟩

theorem closed_append {A B : List BLTerm} (ha : Closed A) (hb : Closed B) :
    Closed (A ++ B) := by
  unfold Closed at *
  simp only [List.mem_append]
  constructor <;> intro a b h <;> rcases h with h | h
  · exact ⟨Or.inl (ha.1 a b h).1, Or.inl (ha.1 a b h).2⟩
  · exact ⟨Or.inr (hb.1 a b h).1, Or.inr (hb.1 a b h).2⟩
  · exact ⟨Or.inl (ha.2 a b h).1, Or.inl (ha.2 a b h).2⟩
  · exact ⟨Or.inr (hb.2 a b h).1, Or.inr (hb.2 a b h).2⟩

theorem rel_closed (R : List (BLTerm × BLTerm)) : Closed (relSubterms R) := by
  induction R with
  | nil => simp [Closed, relSubterms]
  | cons p R ih =>
    rcases p with ⟨a,b⟩
    exact closed_append (closed_append (sub_closed a) (sub_closed b)) ih

theorem universe_closed (R : List (BLTerm × BLTerm)) (s t : BLTerm) :
    Closed (subtermUniverse R s t) := by
  change Closed ([BLTerm.bot, BLTerm.top] ++ (termSubterms s ++ termSubterms t ++ relSubterms R))
  exact closed_append (by simp [Closed]) (closed_append
    (closed_append (sub_closed s) (sub_closed t)) (rel_closed R))

theorem rel_mem {R : List (BLTerm × BLTerm)} {p : BLTerm × BLTerm} (hp : p ∈ R) :
    p.1 ∈ relSubterms R ∧ p.2 ∈ relSubterms R := by
  induction R with
  | nil => simp at hp
  | cons q R ih =>
    rcases q with ⟨a,b⟩
    simp only [List.mem_cons] at hp
    simp only [relSubterms, List.mem_append]
    rcases hp with rfl | hp
    · exact ⟨Or.inl (Or.inl (mem_self a)), Or.inl (Or.inr (mem_self b))⟩
    · exact ⟨Or.inr (ih hp).1, Or.inr (ih hp).2⟩

theorem step_spec (T : List BLTerm) (R : List (BLTerm × BLTerm))
    (r : BLTerm → BLTerm → Bool) (u v : BLTerm) :
    stepRel T R r u v = true ↔
    r u v = true ∨ u = v ∨ u = .bot ∨ v = .top ∨
    (∃ p ∈ R, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)) ∨
    (∃ w ∈ T, r u w = true ∧ r w v = true) ∨
    (∃ a b, v = .join a b ∧ (u = a ∨ u = b)) ∨
    (∃ a b, u = .join a b ∧ r a v = true ∧ r b v = true) ∨
    (∃ a b, u = .meet a b ∧ (a = v ∨ b = v)) ∨
    (∃ a b, v = .meet a b ∧ r u a = true ∧ r u b = true) := by
  have h1 : ((match (generalizing := false) v with
      | .join a b => (u == a) || (u == b)
      | _ => false) = true) ↔ (∃ a b, v = .join a b ∧ (u = a ∨ u = b)) := by
    cases v <;> simp
  have h2 : ((match (generalizing := false) u with
      | .join a b => r a v && r b v
      | _ => false) = true) ↔
      (∃ a b, u = .join a b ∧ r a v = true ∧ r b v = true) := by
    cases u <;> simp
  have h3 : ((match (generalizing := false) u with
      | .meet a b => (a == v) || (b == v)
      | _ => false) = true) ↔ (∃ a b, u = .meet a b ∧ (a = v ∨ b = v)) := by
    cases u <;> simp
  have h4 : ((match (generalizing := false) v with
      | .meet a b => r u a && r u b
      | _ => false) = true) ↔
      (∃ a b, v = .meet a b ∧ r u a = true ∧ r u b = true) := by
    cases v <;> simp
  simp only [stepRel, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq, h1, h2, h3, h4, or_assoc]


theorem step_mono {T : List BLTerm} {R : List (BLTerm × BLTerm)}
    {r q : BLTerm → BLTerm → Bool} (hc : Closed T)
    (hm : ∀ a ∈ T, ∀ b ∈ T, r a b = true → q a b = true)
    {u v : BLTerm} (hu : u ∈ T) (hv : v ∈ T) :
    stepRel T R r u v = true → stepRel T R q u v = true := by
  rw [step_spec, step_spec]
  rintro (h | h | h | h | h | h | h | h | h | h)
  · exact Or.inl (hm _ hu _ hv h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · obtain ⟨w, hw, h1, h2⟩ := h
    right; right; right; right; right; left
    exact ⟨w, hw, hm _ hu _ hw h1, hm _ hw _ hv h2⟩
  · right; right; right; right; right; right; left
    exact h
  · obtain ⟨a,b,rfl,h1,h2⟩ := h
    obtain ⟨ha,hb⟩ := hc.1 _ _ hu
    right; right; right; right; right; right; right; left
    exact ⟨a,b,rfl,hm _ ha _ hv h1,hm _ hb _ hv h2⟩
  · right; right; right; right; right; right; right; right; left
    exact h
  · obtain ⟨a,b,rfl,h1,h2⟩ := h
    obtain ⟨ha,hb⟩ := hc.2 _ _ hv
    right; right; right; right; right; right; right; right; right
    exact ⟨a,b,rfl,hm _ hu _ ha h1,hm _ hu _ hb h2⟩

theorem iter_grow (T : List BLTerm) (R : List (BLTerm × BLTerm)) (k : Nat)
    (u v : BLTerm) :
    iterRel T R k u v = true → iterRel T R (k+1) u v = true := by
  intro h
  rw [iterRel, step_spec]
  exact Or.inl h

def stage (T : List BLTerm) (R : List (BLTerm × BLTerm)) (k : Nat) :
    Finset (BLTerm × BLTerm) :=
  (T.toFinset ×ˢ T.toFinset).filter (fun p => iterRel T R k p.1 p.2 = true)

theorem mem_stage {T : List BLTerm} {R : List (BLTerm × BLTerm)}
    {k : Nat} {u v : BLTerm} :
    (u,v) ∈ stage T R k ↔ u ∈ T ∧ v ∈ T ∧ iterRel T R k u v = true := by
  simp [stage, and_assoc]

theorem stage_grow (T : List BLTerm) (R : List (BLTerm × BLTerm)) (k : Nat) :
    stage T R k ⊆ stage T R (k+1) := by
  rintro ⟨u,v⟩ h
  rw [mem_stage] at h ⊢
  exact ⟨h.1,h.2.1,iter_grow T R k u v h.2.2⟩

theorem stage_bound (T : List BLTerm) (R : List (BLTerm × BLTerm)) (k : Nat) :
    (stage T R k).card ≤ T.length * T.length := by
  unfold stage
  calc
    _ ≤ (T.toFinset ×ˢ T.toFinset).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ T.length * T.length := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (List.toFinset_card_le T) (List.toFinset_card_le T)

theorem stage_stable {T : List BLTerm} {R : List (BLTerm × BLTerm)}
    (hc : Closed T) {k : Nat} (hk : stage T R k = stage T R (k+1)) :
    stage T R (k+1) = stage T R (k+1+1) := by
  apply Finset.Subset.antisymm (stage_grow T R (k+1))
  rintro ⟨u,v⟩ h
  rw [mem_stage] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rw [iterRel] at h
  rw [iterRel]
  apply step_mono hc (r := iterRel T R (k+1)) (q := iterRel T R k) _ h.1 h.2.1 h.2.2
  intro a ha b hb hab
  have hm : (a,b) ∈ stage T R (k+1) := mem_stage.mpr ⟨ha,hb,hab⟩
  rw [← hk] at hm
  exact (mem_stage.mp hm).2.2

theorem stage_fixed {T : List BLTerm} {R : List (BLTerm × BLTerm)}
    (hc : Closed T) :
    stage T R (T.length * T.length + 1) =
      stage T R (T.length * T.length + 1 + 1) := by
  let N := T.length * T.length
  have hex : ∃ k ≤ N, stage T R k = stage T R (k+1) := by
    by_contra hn
    push Not at hn
    have hg : ∀ k ≤ N+1, k ≤ (stage T R k).card := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro h
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨stage_grow T R k, hn k (by omega)⟩)
        have hi := ih (by omega)
        omega
    have h := hg (N+1) (by omega)
    have hh := stage_bound T R (N+1)
    change (stage T R (N+1)).card ≤ N at hh
    omega
  obtain ⟨k,hk,he⟩ := hex
  have hj : ∀ j, k ≤ j → stage T R j = stage T R (j+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact he
    | succ j hj ih => exact stage_stable hc ih
  exact hj (N+1) (by omega)

theorem close_step {T : List BLTerm} {R : List (BLTerm × BLTerm)}
    (hc : Closed T) {u v : BLTerm} (hu : u ∈ T) (hv : v ∈ T) :
    stepRel T R (closureRel T R) u v = true → closureRel T R u v = true := by
  intro h
  have hm : (u,v) ∈ stage T R (T.length * T.length + 1 + 1) :=
    mem_stage.mpr ⟨hu,hv,h⟩
  rw [← stage_fixed (R := R) hc] at hm
  exact (mem_stage.mp hm).2.2


def ValueLE (L : BoundedLattice) (a b : L.carrier) : Prop := L.join a b = b

theorem value_refl (L : BoundedLattice) (a : L.carrier) : ValueLE L a a := by
  unfold ValueLE
  simpa only [L.meet_top] using L.join_meet_absorb a L.top

theorem value_meet (L : BoundedLattice) (a b : L.carrier) :
    ValueLE L a b ↔ L.meet a b = a := by
  unfold ValueLE
  constructor
  · intro h
    simpa only [h] using L.meet_join_absorb a b
  · intro h
    have hh := L.join_meet_absorb b a
    rw [L.meet_comm b a, h, L.join_comm b a] at hh
    exact hh

theorem value_trans (L : BoundedLattice) {a b c : L.carrier}
    (h1 : ValueLE L a b) (h2 : ValueLE L b c) : ValueLE L a c := by
  unfold ValueLE at *
  calc
    L.join a c = L.join a (L.join b c) := by rw [h2]
    _ = L.join (L.join a b) c := (L.join_assoc _ _ _).symm
    _ = c := by rw [h1,h2]

theorem value_bot (L : BoundedLattice) (a : L.carrier) : ValueLE L L.bot a := by
  unfold ValueLE
  rw [L.join_comm, L.join_bot]

theorem value_top (L : BoundedLattice) (a : L.carrier) : ValueLE L a L.top :=
  (value_meet L _ _).mpr (L.meet_top a)

theorem value_join_left (L : BoundedLattice) (a b : L.carrier) :
    ValueLE L a (L.join a b) := by
  unfold ValueLE
  rw [← L.join_assoc, value_refl L a]

theorem value_join_right (L : BoundedLattice) (a b : L.carrier) :
    ValueLE L b (L.join a b) := by
  rw [L.join_comm]
  exact value_join_left L b a

theorem value_join (L : BoundedLattice) {a b c : L.carrier}
    (ha : ValueLE L a c) (hb : ValueLE L b c) : ValueLE L (L.join a b) c := by
  unfold ValueLE at *
  rw [L.join_assoc, hb, ha]

theorem value_meet_left (L : BoundedLattice) (a b : L.carrier) :
    ValueLE L (L.meet a b) a := by
  unfold ValueLE
  rw [L.join_comm, L.join_meet_absorb]

theorem value_meet_right (L : BoundedLattice) (a b : L.carrier) :
    ValueLE L (L.meet a b) b := by
  rw [L.meet_comm]
  exact value_meet_left L b a

theorem value_inf (L : BoundedLattice) {a b c : L.carrier}
    (ha : ValueLE L a b) (hb : ValueLE L a c) : ValueLE L a (L.meet b c) := by
  rw [value_meet] at ha hb ⊢
  rw [← L.meet_assoc, ha, hb]

theorem iter_sound {T : List BLTerm} {R : List (BLTerm × BLTerm)}
    (L : BoundedLattice) (v : Nat → L.carrier)
    (hr : ∀ p ∈ R, eval L v p.1 = eval L v p.2) (k : Nat) :
    ∀ u w, iterRel T R k u w = true → ValueLE L (eval L v u) (eval L v w) := by
  induction k with
  | zero => simp [iterRel]
  | succ k ih =>
    intro u w h
    rw [iterRel, step_spec] at h
    rcases h with h | h | h | h | h | h | h | h | h | h
    · exact ih _ _ h
    · subst w
      exact value_refl L _
    · subst u
      exact value_bot L _
    · subst w
      exact value_top L _
    · obtain ⟨p,hp,h | h⟩ := h
      · obtain ⟨rfl,rfl⟩ := h
        rw [hr p hp]
        exact value_refl L _
      · obtain ⟨rfl,rfl⟩ := h
        rw [hr p hp]
        exact value_refl L _
    · obtain ⟨a,_,h1,h2⟩ := h
      exact value_trans L (ih _ _ h1) (ih _ _ h2)
    · obtain ⟨a,b,rfl,rfl | rfl⟩ := h
      · exact value_join_left L _ _
      · exact value_join_right L _ _
    · obtain ⟨a,b,rfl,h1,h2⟩ := h
      exact value_join L (ih _ _ h1) (ih _ _ h2)
    · obtain ⟨a,b,rfl,rfl | rfl⟩ := h
      · exact value_meet_left L _ _
      · exact value_meet_right L _ _
    · obtain ⟨a,b,rfl,h1,h2⟩ := h
      exact value_inf L (ih _ _ h1) (ih _ _ h2)

theorem sound (R : List (BLTerm × BLTerm)) (s t : BLTerm) :
    decideEq R s t = true → EntailsEq R s t := by
  intro h L v hr
  simp only [decideEq, Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have ha := iter_sound L v hr _ _ _ h1
  have hb := iter_sound L v hr _ _ _ h2
  unfold ValueLE at ha hb
  rw [L.join_comm] at hb
  exact hb.symm.trans ha


def TermIn (T : List BLTerm) (_R : List (BLTerm × BLTerm)) (_hc : Closed T) := {u : BLTerm // u ∈ T}

instance termPreorder (T : List BLTerm) (R : List (BLTerm × BLTerm))
    (hc : Closed T) : Preorder (TermIn T R hc) where
  le u v := closureRel T R u.val v.val = true
  le_refl u := close_step hc u.property u.property (by rw [step_spec]; exact Or.inr (Or.inl rfl))
  le_trans u v w huv hvw := close_step hc u.property w.property (by
    rw [step_spec]
    right; right; right; right; right; left
    exact ⟨v.val,v.property,huv,hvw⟩)

section Cuts

variable {α : Type} [Preorder α]

theorem cut_join (a b c : α) (ha : a ≤ c) (hb : b ≤ c)
    (hc : ∀ x, a ≤ x → b ≤ x → c ≤ x) :
    DedekindCut.principal c = DedekindCut.principal a ⊔ DedekindCut.principal b := by
  apply le_antisymm
  · rw [DedekindCut.principal_le_iff, ← DedekindCut.lowerBounds_right]
    intro x hx
    apply hc
    · exact DedekindCut.principal_le_principal.mp
        (le_trans le_sup_left (DedekindCut.le_principal_iff.mpr hx))
    · exact DedekindCut.principal_le_principal.mp
        (le_trans le_sup_right (DedekindCut.le_principal_iff.mpr hx))
  · exact sup_le (DedekindCut.principal_le_principal.mpr ha)
      (DedekindCut.principal_le_principal.mpr hb)

theorem cut_meet (a b c : α) (ha : c ≤ a) (hb : c ≤ b)
    (hc : ∀ x, x ≤ a → x ≤ b → x ≤ c) :
    DedekindCut.principal c = DedekindCut.principal a ⊓ DedekindCut.principal b := by
  apply le_antisymm
  · exact le_inf (DedekindCut.principal_le_principal.mpr ha)
      (DedekindCut.principal_le_principal.mpr hb)
  · rw [DedekindCut.le_principal_iff, ← DedekindCut.upperBounds_left]
    intro x hx
    apply hc
    · exact DedekindCut.principal_le_principal.mp
        (le_trans (DedekindCut.principal_le_iff.mpr hx) inf_le_left)
    · exact DedekindCut.principal_le_principal.mp
        (le_trans (DedekindCut.principal_le_iff.mpr hx) inf_le_right)

theorem cut_bot (a : α) (h : ∀ x, a ≤ x) :
    DedekindCut.principal a = ⊥ := by
  rw [eq_bot_iff, DedekindCut.principal_le_iff, ← DedekindCut.lowerBounds_right]
  intro x _
  exact h x

theorem cut_top (a : α) (h : ∀ x, x ≤ a) :
    DedekindCut.principal a = ⊤ := by
  rw [eq_top_iff, DedekindCut.le_principal_iff, ← DedekindCut.upperBounds_left]
  intro x _
  exact h x

end Cuts

def latticeModel (α : Type) [Lattice α] [BoundedOrder α] : BoundedLattice where
  carrier := α
  bot := ⊥
  top := ⊤
  join := (· ⊔ ·)
  meet := (· ⊓ ·)
  join_assoc := sup_assoc
  join_comm := sup_comm
  meet_assoc := inf_assoc
  meet_comm := inf_comm
  join_meet_absorb _ _ := sup_inf_self
  meet_join_absorb _ _ := inf_sup_self
  join_bot := sup_bot_eq
  meet_top := inf_top_eq

section Model

variable (T : List BLTerm) (R : List (BLTerm × BLTerm)) (hc : Closed T)
 


def principalTerm (u : BLTerm) (h : u ∈ T) : DedekindCut (TermIn T R hc) :=
  @DedekindCut.principal (TermIn T R hc) inferInstance ⟨u,h⟩

noncomputable def chosenModel : BoundedLattice :=
  latticeModel (DedekindCut (TermIn T R hc))

noncomputable def chosenAssignment (n : Nat) :
    (chosenModel T R hc).carrier := by
  classical
  exact if h : BLTerm.var n ∈ T then principalTerm T R hc (.var n) (h)
    else (⊥ : DedekindCut (TermIn T R hc))

theorem principal_join (a b : BLTerm) (hj : BLTerm.join a b ∈ T) :
    principalTerm T R hc (.join a b) (hj) =
      principalTerm T R hc (a) ((hc.1 _ _ hj).1) ⊔
        principalTerm T R hc (b) ((hc.1 _ _ hj).2) := by
  obtain ⟨ha,hb⟩ := hc.1 _ _ hj
  unfold principalTerm
  apply cut_join
  · change closureRel T R a (.join a b) = true
    apply close_step hc ha hj
    rw [step_spec]
    right; right; right; right; right; right; left
    exact ⟨a,b,rfl,Or.inl rfl⟩
  · change closureRel T R b (.join a b) = true
    apply close_step hc hb hj
    rw [step_spec]
    right; right; right; right; right; right; left
    exact ⟨a,b,rfl,Or.inr rfl⟩
  · intro x h1 h2
    change closureRel T R a x.val = true at h1
    change closureRel T R b x.val = true at h2
    change closureRel T R (.join a b) x.val = true
    apply close_step hc hj x.property
    rw [step_spec]
    right; right; right; right; right; right; right; left
    exact ⟨a,b,rfl,h1,h2⟩

theorem principal_meet (a b : BLTerm) (hj : BLTerm.meet a b ∈ T) :
    principalTerm T R hc (.meet a b) (hj) =
      principalTerm T R hc (a) ((hc.2 _ _ hj).1) ⊓
        principalTerm T R hc (b) ((hc.2 _ _ hj).2) := by
  obtain ⟨ha,hb⟩ := hc.2 _ _ hj
  unfold principalTerm
  apply cut_meet
  · change closureRel T R (.meet a b) a = true
    apply close_step hc hj ha
    rw [step_spec]
    right; right; right; right; right; right; right; right; left
    exact ⟨a,b,rfl,Or.inl rfl⟩
  · change closureRel T R (.meet a b) b = true
    apply close_step hc hj hb
    rw [step_spec]
    right; right; right; right; right; right; right; right; left
    exact ⟨a,b,rfl,Or.inr rfl⟩
  · intro x h1 h2
    change closureRel T R x.val a = true at h1
    change closureRel T R x.val b = true at h2
    change closureRel T R x.val (.meet a b) = true
    apply close_step hc x.property hj
    rw [step_spec]
    right; right; right; right; right; right; right; right; right
    exact ⟨a,b,rfl,h1,h2⟩

theorem principal_bot (h : BLTerm.bot ∈ T) :
    principalTerm T R hc (.bot) (h) = ⊥ := by
  unfold principalTerm
  apply cut_bot
  intro x
  change closureRel T R .bot x.val = true
  apply close_step hc h x.property
  rw [step_spec]
  exact Or.inr (Or.inr (Or.inl rfl))

theorem principal_top (h : BLTerm.top ∈ T) :
    principalTerm T R hc (.top) (h) = ⊤ := by
  unfold principalTerm
  apply cut_top
  intro x
  change closureRel T R x.val .top = true
  apply close_step hc x.property h
  rw [step_spec]
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem eval_chosen (u : BLTerm) (hu : u ∈ T) :
    eval (chosenModel T R hc) (chosenAssignment T R hc) u =
      principalTerm T R hc (u) (hu) := by
  induction u with
  | var n =>
    simp [eval, chosenAssignment, hu]
    rfl
  | bot =>
    change (⊥ : DedekindCut (TermIn T R hc)) = _
    exact (principal_bot T R hc hu).symm
  | top =>
    change (⊤ : DedekindCut (TermIn T R hc)) = _
    exact (principal_top T R hc hu).symm
  | join a b iha ihb =>
    change @Max.max (DedekindCut (TermIn T R hc)) inferInstance
      (eval (chosenModel T R hc) (chosenAssignment T R hc) a)
      (eval (chosenModel T R hc) (chosenAssignment T R hc) b) = _
    rw [iha (hc.1 _ _ hu).1, ihb (hc.1 _ _ hu).2]
    exact (principal_join T R hc a b hu).symm
  | meet a b iha ihb =>
    change @Min.min (DedekindCut (TermIn T R hc)) inferInstance
      (eval (chosenModel T R hc) (chosenAssignment T R hc) a)
      (eval (chosenModel T R hc) (chosenAssignment T R hc) b) = _
    rw [iha (hc.2 _ _ hu).1, ihb (hc.2 _ _ hu).2]
    exact (principal_meet T R hc a b hu).symm

end Model


theorem principal_rel (T : List BLTerm) (R : List (BLTerm × BLTerm)) (hc : Closed T)
    (a b : BLTerm) (ha : a ∈ T) (hb : b ∈ T) :
    principalTerm T R hc a ha ≤ principalTerm T R hc b hb ↔
      closureRel T R a b = true := by
  exact @DedekindCut.principal_le_principal (TermIn T R hc) inferInstance ⟨a,ha⟩ ⟨b,hb⟩

theorem complete (R : List (BLTerm × BLTerm)) (s t : BLTerm) :
    EntailsEq R s t → decideEq R s t = true := by
  intro h
  let T := subtermUniverse R s t
  have hc : Closed T := universe_closed R s t
  have hs : s ∈ T := by
    simp only [T, subtermUniverse, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inl (Or.inl (mem_self s))))
  have ht : t ∈ T := by
    simp only [T, subtermUniverse, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inl (Or.inr (mem_self t))))
  have hr : ∀ p ∈ R, eval (chosenModel T R hc) (chosenAssignment T R hc) p.1 =
      eval (chosenModel T R hc) (chosenAssignment T R hc) p.2 := by
    intro p hp
    have hm := rel_mem hp
    have h1 : p.1 ∈ T := by
      simp only [T, subtermUniverse, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inr hm.1))
    have h2 : p.2 ∈ T := by
      simp only [T, subtermUniverse, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inr hm.2))
    rw [eval_chosen T R hc _ h1, eval_chosen T R hc _ h2]
    apply @le_antisymm (DedekindCut (TermIn T R hc)) inferInstance
    · rw [principal_rel]
      apply close_step hc h1 h2
      rw [step_spec]
      right; right; right; right; left
      exact ⟨p,hp,Or.inl ⟨rfl,rfl⟩⟩
    · rw [principal_rel]
      apply close_step hc h2 h1
      rw [step_spec]
      right; right; right; right; left
      exact ⟨p,hp,Or.inr ⟨rfl,rfl⟩⟩
  have he := h (chosenModel T R hc) (chosenAssignment T R hc) hr
  rw [eval_chosen T R hc _ hs, eval_chosen T R hc _ ht] at he
  change (closureRel T R s t && closureRel T R t s) = true
  rw [Bool.and_eq_true, ← principal_rel T R hc s t hs ht,
    ← principal_rel T R hc t s ht hs, he]
  exact ⟨le_rfl,le_rfl⟩

end OMA.Aux_mo_286014

theorem OMA.solution : type_of% @OMA.S_mo_286014.main := by
  intro R s t
  exact ⟨OMA.Aux_mo_286014.sound R s t, OMA.Aux_mo_286014.complete R s t⟩
