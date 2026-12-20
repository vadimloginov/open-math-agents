import OMAStatements.S_mo_361513
import Mathlib

-- Problem: mo-361513
-- Upstream: https://mathoverflow.net/questions/361513
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361513
open OMA.S_mo_361513
noncomputable section
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {y : Y} {l m n : ℕ}

lemma hit (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (i : Fin m) :
    plug e t s (e i) = s i := by
  have h : ∃ k, e k = e i := ⟨i, rfl⟩
  unfold plug
  rw [dif_pos h, e.injective h.choose_spec]

lemma miss (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (j : Fin n)
    (h : ¬ ∃ k, e k = j) : plug e t s j = t j := by
  unfold plug
  rw [dif_neg h]

lemma restore (e : Fin m ↪ Fin n) (t : Box n) : plug e t (t ∘ e) = t := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨i, rfl⟩ := h
    exact hit _ _ _ _
  exact miss _ _ _ _ h

lemma nested (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (t : Box n) (s : Box l) :
    plug a t (plug e (t ∘ a) s) = plug (e.trans a) t s := by
  funext j
  by_cases h : ∃ k, a k = j
  · obtain ⟨i, rfl⟩ := h
    rw [hit]
    by_cases g : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := g
      rw [hit]
      exact (hit (e.trans a) t s k).symm
    rw [miss _ _ _ _ g, miss (e.trans a) t s (a i) (by
      rintro ⟨k, hk⟩
      exact g ⟨k, a.injective hk⟩)]
    rfl
  rw [miss _ _ _ _ h, miss (e.trans a) t s j (by
    rintro ⟨k, hk⟩
    exact h ⟨e k, hk⟩)]

def family (y : Y) (e : Fin m ↪ Fin n) : C(Pair y n × Box m, Y) :=
  ⟨fun z => z.1.2.val (plug e z.1.1 z.2), by
    apply Continuous.eval
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    apply continuous_pi
    intro j
    unfold plug
    by_cases h : ∃ k, e k = j
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_snd
    simp only [dif_neg h]
    exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)⟩

def restrictPair (e : Fin m ↪ Fin n) (x : Pair y n) : Pair y m :=
  (x.1 ∘ e, ⟨(family y e).curry x, by
    rintro s ⟨i, hi⟩
    change x.2.val (plug e x.1 s) = y
    apply x.2.property
    exact ⟨e i, by rw [hit]; exact hi⟩⟩)

lemma preserves (e : Fin m ↪ Fin n) (x : Pair y n) (h : wedge y x) :
    wedge y (restrictPair e x) := by
  rcases h with ⟨j, hj⟩ | h
  · by_cases g : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := g
      exact Or.inl ⟨k, hj⟩
    right
    intro s
    change x.2.val (plug e x.1 s) = y
    exact x.2.property _ ⟨j, by rw [miss _ _ _ _ g]; exact hj⟩
  exact Or.inr fun s => h (plug e x.1 s)

def diagram (y : Y) : Diagram y := fun _ _ e =>
  ⟨Quot.lift (fun x => point y (restrictPair e x)) (fun x z h =>
    Quot.sound ⟨preserves e x h.1, preserves e z h.2⟩), by
    apply continuous_quot_lift
    apply continuous_quot_mk.comp
    apply Continuous.prodMk
    · exact continuous_pi fun i => (continuous_apply (e i)).comp continuous_fst
    exact (family y e).curry.continuous.subtype_mk _⟩

lemma base (x : Pair y n) (h : wedge y x) : x.2.val x.1 = y :=
  h.elim (x.2.property _) (fun g => g _)

def ev (y : Y) (n : ℕ) : C(Level y n, Y) :=
  ⟨Quot.lift (fun x : Pair y n => x.2.val x.1)
    (fun x z h => (base x h.1).trans (base z h.2).symm), by
    apply continuous_quot_lift
    exact (continuous_subtype_val.comp continuous_snd).eval continuous_fst⟩

def realize (y : Y) : C(Quot (Glue y (diagram y)), Y) :=
  ⟨Quot.lift (fun z : Pieces y => ev y _ z.2.2) (by
    intro x z h
    cases h with
    | face e _ _ _ _ _ w =>
      induction w using Quot.inductionOn with
      | h r =>
        change r.2.val r.1 = r.2.val (plug e r.1 (r.1 ∘ e))
        rw [restore]), by
    apply continuous_quot_lift
    exact continuous_sigma_iff.mpr fun p => (ev y (p+1)).continuous.comp continuous_snd⟩
end
end OMA.Aux_mo_361513

open OMA.S_mo_361513 OMA.Aux_mo_361513

theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro Y inst y
  refine ⟨diagram y, fun m n e x => ⟨(restrictPair e x).2, fun _ => rfl, rfl⟩, ?_, ?_,
    realize y, fun _ _ _ => rfl⟩
  · intro n x
    induction x using Quot.inductionOn with
    | h r =>
      apply congrArg (point y)
      apply Prod.ext
      · rfl
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      change r.2.val (plug (Function.Embedding.refl _) r.1 s) = r.2.val s
      exact congrArg r.2.val (funext fun i => hit (Function.Embedding.refl _) r.1 s i)
  · intro l m n e a x
    induction x using Quot.inductionOn with
    | h r =>
      apply congrArg (point y)
      apply Prod.ext
      · rfl
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      exact congrArg r.2.val (nested e a r.1 s)
