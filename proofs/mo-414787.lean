import OMAStatements.S_mo_414787
import Mathlib

-- Problem: mo-414787
-- Upstream: https://mathoverflow.net/questions/414787
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_414787

open FirstOrder Language OMA.S_mo_414787
open BoundedFormula

variable {L : Language} {I : Type} [Preorder I]
variable (S : DirectedInverseSystem L I)

def proj (i : I) : L.Hom (InvLimit S) (S.obj i) where
  toFun x := x.1 i
  map_fun' _ _ := rfl
  map_rel' _ _ h := h i

theorem proj_comp {i j : I} (h : i ≤ j) (a : InvLimit S) :
    S.map h (proj S j a) = proj S i a := a.2 h

theorem atomic_iff {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsAtomic) (v : α → InvLimit S) (xs : Fin n → InvLimit S) :
    φ.Realize v xs ↔ ∀ i, φ.Realize (proj S i ∘ v) (proj S i ∘ xs) := by
  cases hφ with
  | equal t u =>
    simp only [realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term]
    constructor
    · intro h i
      rw [h]
    · intro h
      apply Subtype.ext
      funext i
      exact h i
  | rel r ts =>
    simp only [realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    rfl

theorem atomic_map {M N : Type*} [L.Structure M] [L.Structure N]
    (f : L.Hom M N) {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsAtomic) (v : α → M) (xs : Fin n → M) :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  cases hφ with
  | equal t u =>
    simp only [realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term]
    exact congrArg f
  | rel r ts =>
    simp only [realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    exact f.map_rel r _

theorem atomic_down {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsAtomic) (v : α → InvLimit S) (xs : Fin n → InvLimit S)
    {i j : I} (h : i ≤ j) :
    φ.Realize (proj S j ∘ v) (proj S j ∘ xs) →
      φ.Realize (proj S i ∘ v) (proj S i ∘ xs) := by
  intro hj
  have hi := atomic_map (S.map h) hφ _ _ hj
  simpa only [Function.comp_def, proj_comp] using hi

variable [Nonempty I] [IsDirected I (· ≤ ·)]

theorem qf_stable {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) (v : α → InvLimit S) (xs : Fin n → InvLimit S) :
    ∃ i, ∀ j, i ≤ j →
      (φ.Realize (proj S j ∘ v) (proj S j ∘ xs) ↔ φ.Realize v xs) := by
  classical
  induction hφ with
  | falsum =>
    exact ⟨Classical.choice inferInstance, fun _ _ => Iff.rfl⟩
  | @of_isAtomic ψ ha =>
    by_cases h : ψ.Realize v xs
    · exact ⟨Classical.choice inferInstance, fun j _ =>
        iff_of_true ((atomic_iff S ha v xs).1 h j) h⟩
    · have hn : ¬ ∀ i, ψ.Realize (proj S i ∘ v) (proj S i ∘ xs) :=
        fun hh => h ((atomic_iff S ha v xs).2 hh)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact ⟨i, fun j hij => iff_of_false (fun hj => hi (atomic_down S ha v xs hij hj)) h⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨i₁, h₁⟩ := ih₁
    obtain ⟨i₂, h₂⟩ := ih₂
    obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) i₁ i₂
    exact ⟨k, fun j hj => by
      simp only [realize_imp, h₁ j (hk₁.trans hj), h₂ j (hk₂.trans hj)]⟩

theorem universal_preserved {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsUniversal) (v : α → InvLimit S) (xs : Fin n → InvLimit S)
    (h : ∀ i, φ.Realize (proj S i ∘ v) (proj S i ∘ xs)) :
    φ.Realize v xs := by
  induction hφ with
  | of_isQF hq =>
    obtain ⟨i, hi⟩ := qf_stable S hq v xs
    exact (hi i le_rfl).1 (h i)
  | all _ ih =>
    rw [realize_all]
    intro a
    apply ih (Fin.snoc xs a)
    intro i
    rw [Fin.comp_snoc]
    exact (realize_all.mp (h i)) (proj S i a)


universe u w

def tailLang : Language.{u,w} :=
  ⟨fun _ => PEmpty, fun _ => PUnit⟩

abbrev tailStruct (i : ℕ) : tailLang.Structure ℕ where
  funMap f _ := PEmpty.elim f
  RelMap _ x := ∀ k, i ≤ x k

def tailSystem : DirectedInverseSystem tailLang ℕ where
  obj _ := ℕ
  instStruct := tailStruct
  map := fun {i j} h =>
    @Hom.mk tailLang ℕ ℕ (tailStruct j) (tailStruct i) id
      (fun f _ => PEmpty.elim f)
      (fun _ _ hx k => h.trans (hx k))
  map_id _ := rfl
  map_comp := by intros; rfl

def tailFormula : tailLang.BoundedFormula Empty 1 :=
  Relations.boundedFormula PUnit.unit (fun k => Term.var (Sum.inr k))

def tailSentence : tailLang.Sentence := tailFormula.ex

theorem tail_existential : tailSentence.IsExistential :=
  (IsAtomic.rel _ _).isQF.isExistential.ex

theorem tail_nonempty : Nonempty (InvLimit tailSystem) :=
  ⟨⟨fun _ => (0 : ℕ), by intros; rfl⟩⟩

theorem tail_each (i : ℕ) : tailSystem.obj i ⊨ tailSentence := by
  change tailFormula.ex.Realize (fun e => Empty.elim e) Fin.elim0
  rw [realize_ex]
  refine ⟨i, ?_⟩
  change ∀ k : Fin 1, i ≤ @Fin.snoc 0 (fun _ => ℕ) Fin.elim0 i k
  intro k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change i ≤ @Fin.snoc 0 (fun _ => ℕ) Fin.elim0 i (Fin.last 0)
  rw [Fin.snoc_last]

theorem tail_not_limit : ¬ ((InvLimit tailSystem) ⊨ tailSentence) := by
  change ¬ tailFormula.ex.Realize (fun e => Empty.elim e) Fin.elim0
  rw [realize_ex]
  rintro ⟨a, ha⟩
  change ∀ i : ℕ, ∀ k : Fin 1, i ≤ (@Fin.snoc 0 (fun _ => InvLimit tailSystem) Fin.elim0 a k).1 i at ha
  let x : ℕ := a.1 0
  have hh := ha (x + 1) (Fin.last 0)
  rw [Fin.snoc_last] at hh
  have he : (a.1 (x + 1) : ℕ) = x := a.2 (Nat.zero_le _)
  rw [he] at hh
  exact Nat.not_succ_le_self _ hh

end OMA.Aux_mo_414787

open FirstOrder Language OMA.S_mo_414787 OMA.Aux_mo_414787 in
theorem OMA.solution : type_of% @OMA.S_mo_414787.main := by
  constructor
  · intro L I _ _ _ S φ hφ h
    change BoundedFormula.Realize φ (default : Empty → InvLimit S) default
    apply universal_preserved S hφ
    intro i
    have he : proj S i ∘ (default : Empty → InvLimit S) = default := Subsingleton.elim _ _
    have hf : proj S i ∘ (default : Fin 0 → InvLimit S) = default := Subsingleton.elim _ _
    rw [he, hf]
    exact h i
  · exact ⟨tailLang, ℕ, inferInstance, inferInstance, inferInstance,
      tailSystem, tailSentence, tail_existential, tail_nonempty, tail_each, tail_not_limit⟩
