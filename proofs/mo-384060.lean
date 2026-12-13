import OMAStatements.S_mo_384060
import Mathlib

-- Problem: mo-384060
-- Upstream: https://mathoverflow.net/questions/384060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_384060
namespace OMA.Aux_mo_384060

variable {T : TriCat} {S : T.Obj → Prop}

lemma shifted (X Y : T.Obj) :
    T.HomZero (T.shift X) Y ↔ T.HomZero X (T.unshift Y) := by
  simpa only [T.shift_unshift] using T.hom_shift X (T.unshift Y)

lemma leftEq (t : TStructure T) {A X B : T.Obj} (a : t.U A) (b : t.V B)
    (d : T.DistTri A X (T.unshift B)) (h : T.HomZero X (T.unshift B)) : A = X := by
  apply T.tri_eq_of_zero_right _ _ _ d
  exact T.tri_hom_left _ _ _ _ (T.tri_rot _ _ _ d) h
    (t.orth _ _ (t.U_shift _ a) b)

lemma rightEq (t : TStructure T) {A X B : T.Obj} (a : t.U A) (b : t.V B)
    (d : T.DistTri A (T.unshift X) (T.unshift B))
    (h : T.HomZero A (T.unshift X)) : X = B := by
  have e := T.tri_eq_of_zero_left _ _ _ d
    (T.tri_hom_right _ _ _ _ (T.tri_rot_inv _ _ _ d)
      (t.orth _ _ a (t.V_unshift _ b)) h)
  simpa only [T.shift_unshift] using congrArg T.shift e

lemma left (t : TStructure T) (X : T.Obj) :
    t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y) := by
  refine ⟨fun a Y b => t.orth _ Y a b, fun h => ?_⟩
  obtain ⟨A,B,a,b,d⟩ := t.trunc X
  exact leftEq t a b d (h B b) ▸ a

lemma right (t : TStructure T) (Y : T.Obj) :
    t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y := by
  refine ⟨fun b X a => (shifted X Y).2 (t.orth _ _ a b), fun h => ?_⟩
  obtain ⟨A,B,a,b,d⟩ := t.trunc (T.unshift Y)
  rw [rightEq t a b d ((shifted A Y).1 (h A a))]
  exact b

lemma compat (t : TStructure T) (s : SubTStructure T S)
    (cl : ∀ C, S C → S (T.unshift C)) :
    Extends t s ↔ ∀ C, S C → ∀ A B, s.U₀ A → s.V₀ B →
      T.DistTri A C (T.unshift B) → t.U A ∧ t.V B := by
  constructor
  · exact fun e _ _ A B a b _ =>
      ⟨(e.1 A (s.U₀_sub A a)).2 a, (e.2 B (s.V₀_sub B b)).2 b⟩
  intro h
  have u (C) (c : S C) (x : t.U C) : s.U₀ C := by
    obtain ⟨A,B,a,b,d⟩ := s.trunc₀ C c
    obtain ⟨p,q⟩ := h C c A B a b d
    exact leftEq t p q d (t.orth _ _ x q) ▸ a
  have v (C) (c : S C) (x : t.V C) : s.V₀ C := by
    obtain ⟨A,B,a,b,d⟩ := s.trunc₀ _ (cl C c)
    obtain ⟨p,q⟩ := h _ (cl C c) A B a b d
    rw [rightEq t p q d (t.orth _ _ p x)]
    exact b
  constructor
  · intro C c
    refine ⟨u C c, fun x => ?_⟩
    obtain ⟨A,B,a,b,d⟩ := s.trunc₀ C c
    obtain ⟨p,q⟩ := h C c A B a b d
    exact leftEq t p q d (s.orth₀ _ _ x b) ▸ p
  · intro C c
    refine ⟨v C c, fun x => ?_⟩
    obtain ⟨A,B,a,b,d⟩ := s.trunc₀ _ (cl C c)
    obtain ⟨p,q⟩ := h _ (cl C c) A B a b d
    rw [rightEq t p q d (s.orth₀ _ _ a x)]
    exact q

variable {s : SubTStructure T S} {t : TStructure T}

lemma upper (e : Extends t s) (Y) (y : t.V Y) : Vcg s Y :=
  fun C c => (right t Y).1 y C ((e.1 C (s.U₀_sub C c)).2 c)

lemma lower (m : IsSmashing t) (e : Extends t s) (Y) (y : Vmin s Y) : t.V Y := by
  induction y with
  | of_base c => exact (e.2 _ (s.V₀_sub _ c)).2 c
  | of_unshift _ ih => exact t.V_unshift _ ih
  | of_ext d _ _ i j =>
    exact (right t _).2 fun X x => T.tri_hom_right _ _ _ _ d
      ((right t _).1 i X x) ((right t _).1 j X x)
  | of_coprod _ ih => exact m _ _ ih

lemma same {a b : TStructure T} (h : ∀ Y, a.V Y ↔ b.V Y) : TStructEq a b := by
  refine ⟨fun X => ?_, h⟩
  simp only [left a, left b, h]

lemma unique (h : ∀ Y, Vcg s Y → Vmin s Y) (a b : TStructure T)
    (m : IsSmashing a) (e : Extends a s) (n : IsSmashing b) (f : Extends b s) :
    TStructEq a b :=
  same fun Y => ⟨fun y => lower n f Y (h Y (upper e Y y)),
    fun y => lower m e Y (h Y (upper f Y y))⟩

inductive O where
  | z | c | x
  deriving DecidableEq
open O

def H (a b : O) := a = z ∨ b = z ∨ a = x ∧ b = c

def D (a b d : O) :=
  (a = z ∧ b = d) ∨ (b = z ∧ d = a) ∨ (d = z ∧ a = b)

noncomputable def sumO (I : Type) (f : I → O) : O := by
  classical
  exact if ∀ i, f i = z then z else if ∀ i, f i ≠ c then x else c

lemma sumZ (I : Type) (f : I → O) : sumO I f = z ↔ ∀ i, f i = z := by
  unfold sumO
  split_ifs <;> simp_all

lemma sumC (I : Type) (f : I → O) : sumO I f ≠ c ↔ ∀ i, f i ≠ c := by
  unfold sumO
  split_ifs <;> simp_all

lemma sumX (I : Type) (f : I → O) (h : ∀ i, f i ≠ x) : sumO I f ≠ x := by
  have k (g : ∀ i, f i ≠ c) : ∀ i, f i = z := by
    intro i
    specialize h i
    specialize g i
    cases e : f i <;> grind
  unfold sumO
  split_ifs <;> grind

noncomputable def model : TriCat where
  Obj := O
  zero := z
  shift := id
  unshift := id
  HomZero := H
  DistTri := D
  Coprod := sumO
  shift_unshift _ := rfl
  unshift_shift _ := rfl
  shift_zero := rfl
  hom_zero_left _ := Or.inl rfl
  hom_zero_right _ := Or.inr (Or.inl rfl)
  hom_shift _ _ := Iff.rfl
  tri_rot := by unfold D; simp only [id_eq]; grind
  tri_rot_inv := by unfold D; simp only [id_eq]; grind
  tri_triv_l _ := Or.inr (Or.inr ⟨rfl,rfl⟩)
  tri_triv_r _ := Or.inl ⟨rfl,rfl⟩
  tri_hom_left := by unfold D H; grind
  tri_hom_right := by unfold D H; grind
  tri_eq_of_zero_right := by unfold D H; grind
  tri_eq_of_zero_left := by unfold D H; grind
  hom_coprod_left := by
    intro I f w
    have hc (a : O) : H a c ↔ a ≠ c := by cases a <;> simp [H]
    cases w
    · simp [H]
    · simp only [hc, sumC]
    · simp [H, sumZ]

def base : model.Obj → Prop := fun a => a ≠ x

lemma gen : IsCompactlyGenerated model base := by
  constructor
  · intro a ha I f
    change a ≠ x at ha
    change H a (sumO I f) ↔ ∀ i, H a (f i)
    cases a
    · simp [H]
    · simpa only [H, reduceCtorEq, false_and, or_false, false_or] using sumZ I f
    · exact (ha rfl).elim
  · intro y h
    have e : H c y := h c (by change c ≠ x; decide)
    change H y y
    simp [H] at e
    exact Or.inl e

def pos : SubTStructure model base where
  U₀ := base
  V₀ := fun a => a = z
  U₀_sub _ h := h
  V₀_sub := by intro a h; change a ≠ x; rw [h]; exact O.noConfusion
  U₀_shift _ h := h
  V₀_unshift _ h := h
  orth₀ _ _ _ h := Or.inr (Or.inl h)
  trunc₀ a h := ⟨a,z,h,rfl,model.tri_triv_l a⟩

def neg : SubTStructure model base where
  U₀ := fun a => a = z
  V₀ := base
  U₀_sub := pos.V₀_sub
  V₀_sub _ h := h
  U₀_shift _ h := h
  V₀_unshift _ h := h
  orth₀ _ _ h _ := Or.inl h
  trunc₀ a h := ⟨z,a,rfl,h,model.tri_triv_r a⟩

def topT : TStructure model where
  U := fun _ => True
  V := fun a => a = z
  U_shift _ h := h
  V_unshift _ h := h
  orth _ _ _ h := Or.inr (Or.inl h)
  trunc a := ⟨a,z,trivial,rfl,model.tri_triv_l a⟩

def botT : TStructure model where
  U := fun a => a = z
  V := fun _ => True
  U_shift _ h := h
  V_unshift _ h := h
  orth _ _ h _ := Or.inl h
  trunc a := ⟨z,a,rfl,trivial,model.tri_triv_r a⟩

def midT : TStructure model where
  U := fun a => a ≠ c
  V := base
  U_shift _ h := h
  V_unshift _ h := h
  orth := by
    change ∀ a b : O, a ≠ c → b ≠ x → H a b
    intro a b
    cases a <;> cases b <;> simp [H]
  trunc := by
    intro a
    by_cases h : base a
    · exact ⟨z,a,by change z ≠ c; decide,h,model.tri_triv_r a⟩
    · have e : a = x := Classical.byContradiction h
      exact ⟨a,z,by rw [e]; change x ≠ c; decide,
        by change z ≠ x; decide,model.tri_triv_l a⟩

end OMA.Aux_mo_384060

open OMA.Aux_mo_384060 OMA.Aux_mo_384060.O

theorem OMA.solution : type_of% @OMA.S_mo_384060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T t
    refine ⟨left t, right t, ?_, fun _ s => compat t s⟩
    exact fun I f h => (left t _).2 fun Y y =>
      (T.hom_coprod_left I f _).2 fun i => t.orth _ _ (h i) y
  · intro T S s k cl
    constructor
    · exact fun I f h C c => (k _ (cl C (s.U₀_sub C c)) I f).2 fun i => h i C c
    intro t m e
    exact ⟨fun X u => (left t X).2 fun Y y => u Y (upper e Y y),
      fun X x Y y => t.orth X Y x (lower m e Y y), lower m e, upper e⟩
  · intro T S s
    refine ⟨fun h => unique h, ?_⟩
    intro a b p q m e n f
    exact ⟨fun h Y => (p Y).symm.trans (((h a b m e n f).2 Y).trans (q Y)),
      fun h => unique (fun Y => (h Y).1)⟩
  · have m : IsSmashing topT := fun I f h => (sumZ I f).2 h
    have e : Extends topT pos :=
      ⟨fun _ h => ⟨fun _ => h, fun _ => trivial⟩, fun _ _ => Iff.rfl⟩
    refine ⟨model, base, pos, topT, gen, m, e, ?_⟩
    intro a n f
    apply unique _ a topT n f m e
    intro Y y
    have h : H c Y := y c (by change c ≠ x; decide)
    simp [H] at h
    exact Vmin.of_base h
  · refine ⟨model, base, neg, botT, midT, gen, fun _ _ _ => trivial,
      ⟨fun _ _ => Iff.rfl, fun _ h => ⟨fun _ => h, fun _ => trivial⟩⟩,
      fun I f => sumX I f, ⟨?_, fun _ _ => Iff.rfl⟩, ?_⟩
    · change ∀ a : O, a ≠ x → (a ≠ c ↔ a = z)
      intro a
      cases a <;> simp
    · intro h
      exact (h.2 x).1 trivial rfl
