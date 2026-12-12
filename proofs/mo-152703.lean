import OMAStatements.S_mo_152703
import Mathlib

-- Problem: mo-152703
-- Upstream: https://mathoverflow.net/questions/152703
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_152703
open OMA.S_mo_152703

variable {X I : Type} {D : I → Type}
abbrev Side (X : Type) {I : Type} (D : I → Type) := Form X D → Prop
abbrev W (X : Type) {I : Type} (D : I → Type) := Side X D × Side X D
def doneAt (w : W X D) := CFProof X D w.1 w.2
def dual (P : W X D → Prop) (w : W X D) :=
  ∀ v, w ≤ v → P v → doneAt v

lemma liftD {P : W X D → Prop} {w v : W X D} (h : dual P w) (e : w ≤ v) :
    dual P v := fun u a => h u (e.trans a)

def raw : Form X D → W X D → Prop
  | .atom p => fun w => w.1 (.atom p)
  | .neg a => dual (raw a)
  | .conj _ f => fun w => ∀ k, dual (dual (raw (f k))) w
  | .disj _ f => fun w => ∃ k, dual (dual (raw (f k))) w

abbrev pos (a : Form X D) := dual (dual (raw a))
abbrev neg (a : Form X D) := dual (raw a)

lemma introP {a : Form X D} {w : W X D} (h : raw a w) : pos a w := by
  intro v e n
  apply n v le_rfl
  cases a <;> simp only [raw] at *
  · exact e.1 _ h
  · exact liftD h e
  · exact fun k => liftD (h k) e
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,liftD hk e⟩

def left (w : W X D) (a : Form X D) : W X D := (seqInsert a w.1,w.2)
def right (w : W X D) (a : Form X D) : W X D := (w.1,seqInsert a w.2)
lemma el (w : W X D) (a : Form X D) : w ≤ left w a :=
  ⟨fun _ h => Or.inr h, le_rfl⟩
lemma er (w : W X D) (a : Form X D) : w ≤ right w a :=
  ⟨le_rfl, fun _ h => Or.inr h⟩

lemma reflectF (a : Form X D) :
    (∀ w : W X D, w.1 a → pos a w) ∧ (∀ w : W X D, w.2 a → neg a w) := by
  induction a with
  | atom p =>
    constructor
    · intro w h
      apply introP
      simpa only [raw] using h
    · intro w h v e r
      rw [raw] at r
      exact CFProof.ax p r (e.2 _ h)
  | neg a ih =>
    constructor
    · intro w h
      apply introP
      rw [raw]
      intro v e r
      apply CFProof.negL a (e.1 _ h)
      exact introP r _ (er v a) (ih.2 _ (.inl rfl))
    · intro w h v e r
      rw [raw] at r
      apply CFProof.negR a (e.2 _ h)
      exact ih.1 (left v a) (.inl rfl) _ le_rfl (liftD r (el v a))
  | conj i f ih =>
    constructor
    · intro w h
      apply introP
      rw [raw]
      intro k v e n
      apply CFProof.conjL i f k (e.1 _ h)
      exact (ih k).1 (left v (f k)) (.inl rfl) _ le_rfl (liftD n (el v _))
    · intro w h v e r
      rw [raw] at r
      apply CFProof.conjR i f (e.2 _ h)
      intro k
      exact r k _ (er v _) ((ih k).2 _ (.inl rfl))
  | disj i f ih =>
    constructor
    · intro w h v e n
      apply CFProof.disjL i f (e.1 _ h)
      intro k
      apply n (left v (f k)) (el v _)
      rw [raw]
      exact ⟨k,(ih k).1 _ (.inl rfl)⟩
    · intro w h v e r
      rw [raw] at r
      obtain ⟨k,hk⟩ := r
      apply CFProof.disjR i f k (e.2 _ h)
      exact hk _ (er v _) ((ih k).2 _ (.inl rfl))

lemma ins {α : Type} {P Q : α → Prop} {a : α} (ha : Q a) (h : ∀ b, P b → Q b) :
    ∀ b, seqInsert a P b → Q b := by
  rintro b (rfl | hb)
  · exact ha
  · exact h b hb

def holdsL (G : Side X D) (w : W X D) := ∀ a, G a → pos a w
def holdsR (G : Side X D) (w : W X D) := ∀ a, G a → neg a w

lemma upL {G : Side X D} {w v : W X D} (h : holdsL G w) (e : w ≤ v) :
    holdsL G v := fun a ha => liftD (h a ha) e
lemma upR {G : Side X D} {w v : W X D} (h : holdsR G w) (e : w ≤ v) :
    holdsR G v := fun a ha => liftD (h a ha) e

lemma sound {G H : Side X D} (p : Proof X D G H) :
    ∀ w, holdsL G w → holdsR H w → doneAt w := by
  induction p with
  | ax a h g =>
    intro w l r
    exact l _ h w le_rfl (r _ g)
  | negL a h _ ih =>
    intro w l r
    apply l _ h w le_rfl
    intro v e t
    rw [raw] at t
    exact ih v (upL l e) (ins (Q := fun b => neg b v) t (upR r e))
  | negR a h _ ih =>
    intro w l r
    have t := r _ h
    unfold neg at t
    rw [raw] at t
    exact ih w (ins (Q := fun b => pos b w) t l) r
  | conjL i f k h _ ih =>
    intro w l r
    apply l _ h w le_rfl
    intro v e t
    rw [raw] at t
    exact ih v (ins (Q := fun b => pos b v) (t k) (upL l e)) (upR r e)
  | conjR i f h _ ih =>
    intro w l r
    apply r _ h w le_rfl
    rw [raw]
    intro k v e t
    exact ih k v (upL l e) (ins (Q := fun b => neg b v) t (upR r e))
  | disjL i f h _ ih =>
    intro w l r
    apply l _ h w le_rfl
    intro v e t
    rw [raw] at t
    obtain ⟨k,hk⟩ := t
    exact ih k v (ins (Q := fun b => pos b v) hk (upL l e)) (upR r e)
  | disjR i f k h _ ih =>
    intro w l r
    apply ih w l
    apply ins (Q := fun b => neg b w) _ r
    intro v e t
    apply r _ h v e
    rw [raw]
    exact ⟨k,introP t⟩
  | simCut A _ _ ih jh =>
    intro w l r
    apply jh w _ (fun b hb => r b (.inr hb))
    rintro b (⟨k,rfl⟩ | hb)
    · intro v e t
      apply ih k v (fun a ha => liftD (l a (.inl ha)) e)
      exact ins (Q := fun a => neg a v) t (fun a ha => liftD (r a (.inl ha)) e)
    · exact l b (.inr hb)

lemma elimCut {G H : Side X D} (p : Proof X D G H) : CFProof X D G H :=
  sound p (G,H) (fun a => (reflectF a).1 (G,H)) (fun a => (reflectF a).2 (G,H))

lemma embed {G H : Side X D} (p : CFProof X D G H) : Proof X D G H := by
  induction p with
  | ax a h g => exact .ax a h g
  | negL a h _ ih => exact .negL a h ih
  | negR a h _ ih => exact .negR a h ih
  | conjL i f k h _ ih => exact .conjL i f k h ih
  | conjR i f h _ ih => exact .conjR i f h ih
  | disjL i f h _ ih => exact .disjL i f h ih
  | disjR i f k h _ ih => exact .disjR i f k h ih

lemma restrictCF {G H : Side X D} (p : CFProof X D G H) (P : Side X D) :
    (∀ a, G a → ∀ b, Subform b a → P b) →
    (∀ a, H a → ∀ b, Subform b a → P b) → CFProofIn X D P G H := by
  induction p with
  | ax a h g =>
    intro l _
    exact .ax a (l _ h _ (.refl _)) h g
  | negL a h _ ih =>
    intro l r
    have t : ∀ b, Subform b a → P b := fun b s => l _ h b (.neg s)
    exact .negL a (l _ h _ (.refl _)) (t _ (.refl _)) h
      (ih l (ins (Q := fun x => ∀ b, Subform b x → P b) t r))
  | negR a h _ ih =>
    intro l r
    have t : ∀ b, Subform b a → P b := fun b s => r _ h b (.neg s)
    exact .negR a (r _ h _ (.refl _)) (t _ (.refl _)) h
      (ih (ins (Q := fun x => ∀ b, Subform b x → P b) t l) r)
  | conjL i f k h _ ih =>
    intro l r
    have t : ∀ b, Subform b (f k) → P b := fun b s => l _ h b (.conj k s)
    exact .conjL i f k (l _ h _ (.refl _)) (t _ (.refl _)) h
      (ih (ins (Q := fun x => ∀ b, Subform b x → P b) t l) r)
  | conjR i f h _ ih =>
    intro l r
    have t : ∀ k b, Subform b (f k) → P b := fun k b s => r _ h b (.conj k s)
    exact .conjR i f (r _ h _ (.refl _)) (fun k => t k _ (.refl _)) h
      (fun k => ih k l (ins (Q := fun x => ∀ b, Subform b x → P b) (t k) r))
  | disjL i f h _ ih =>
    intro l r
    have t : ∀ k b, Subform b (f k) → P b := fun k b s => l _ h b (.disj k s)
    exact .disjL i f (l _ h _ (.refl _)) (fun k => t k _ (.refl _)) h
      (fun k => ih k (ins (Q := fun x => ∀ b, Subform b x → P b) (t k) l) r)
  | disjR i f k h _ ih =>
    intro l r
    have t : ∀ b, Subform b (f k) → P b := fun b s => r _ h b (.disj k s)
    exact .disjR i f k (r _ h _ (.refl _)) (t _ (.refl _)) h
      (ih l (ins (Q := fun x => ∀ b, Subform b x → P b) t r))

end OMA.Aux_mo_152703

open OMA.Aux_mo_152703 OMA.S_mo_152703 in
theorem OMA.solution : type_of% @OMA.S_mo_152703.main := by
  intro X I D
  refine ⟨fun _ _ => ⟨elimCut, embed⟩, ?_, ?_, ?_, ?_⟩
  · intro G H T U J A p q
    exact elimCut (Proof.simCut A (fun k => embed (p k)) (embed q))
  · intro G H a h g
    exact (reflectF a).1 (G,H) h (G,H) le_rfl ((reflectF a).2 (G,H) g)
  · intro G H p
    exact restrictCF (elimCut p) _ (fun a h _ s => ⟨a,.inl h,s⟩)
      (fun a h _ s => ⟨a,.inr h,s⟩)
  · intro p
    cases elimCut p <;> contradiction
