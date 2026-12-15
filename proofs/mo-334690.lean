import OMAStatements.S_mo_334690
import Mathlib

-- Problem: mo-334690
-- Upstream: https://mathoverflow.net/questions/334690
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open FirstOrder FirstOrder.Language OMA.S_mo_334690
namespace OMA.Aux_mo_334690
variable {L : FirstOrder.Language.{0,0}} {M α β : Type} [s : L.Structure M]
variable (R : RelAssignment M) (a : α → M) (b : β → M)

lemma tr {n} (x : Fin n → M) (t : (WithPreds L).Term (β ⊕ Fin n)) :
    (translatedTerm t).realize (Sum.elim (Sum.elim a b) x) =
    @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b x) t := by
  induction t with
  | var i => cases i <;> rfl
  | func f ts ih =>
    change s.funMap f (fun i => (translatedTerm (ts i)).realize (Sum.elim (Sum.elim a b) x)) = _
    simp_rw [ih]
    rfl

variable (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k))
lemma sub (h : ∀ k j xs, xs ∈ R k j ↔ (σ k j).Realize (Sum.elim a xs))
    {n} (p : (WithPreds L).BoundedFormula β n) (x : Fin n → M) :
    (replace σ p).Realize (Sum.elim a b) x ↔
    @BoundedFormula.Realize (WithPreds L) M (expand s R) _ _ p b x := by
  let inst := expand s R
  induction p with
  | falsum => rfl
  | equal => simp only [replace, BoundedFormula.Realize, tr R]
  | rel r ts =>
    cases r with
    | inl r => simp only [replace, BoundedFormula.Realize, tr R]; rfl
    | inr j =>
      rw [replace, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
      change _ ↔ (fun i => (ts i).realize (Sum.elim b x)) ∈ R _ j
      rw [h, Formula.Realize]
      simp only [Fin.castAdd_zero, Function.comp_id]
      apply iff_of_eq
      congr 1
      · funext i
        cases i with
        | inl => rfl
        | inr i => exact tr R a b x (ts i)
      · exact Subsingleton.elim _ _
  | imp _ _ i j => simp only [replace, BoundedFormula.realize_imp, i, j]
  | all _ i => simp only [replace, BoundedFormula.realize_all, i]

lemma closure [Nonempty M] (p : L.Formula α) :
    (close p).Realize M ↔ ∀ v : α → M, p.Realize v := by
  classical
  simp only [close, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.elim_comp_inr]
  unfold Formula.Realize
  constructor
  · intro h v
    exact (BoundedFormula.realize_restrictFreeVar (φ := p) (f := id) (v := fun i => v i) v (fun _ => rfl)).1 (h (fun i => v i))
  · intro h v
    let w := fun i => if hi : i ∈ p.freeVarFinset then v ⟨i, hi⟩ else Classical.choice inferInstance
    exact (BoundedFormula.realize_restrictFreeVar w (by simp [w])).2 (h w)

def domains (s : L.Structure M) : RelationDomains M :=
  fun k => {P | ∃ p : L.Formula (M ⊕ Fin k), ∀ x, x ∈ P ↔ p.Realize (Sum.elim id x)}

lemma definable (k : ℕ) (p : L.Formula (α ⊕ Fin k)) :
    {x | p.Realize (Sum.elim a x)} ∈ domains s k := by
  refine ⟨Formula.relabel (Sum.map a id) p, fun x => ?_⟩
  rw [Formula.realize_relabel]
  have e : Sum.elim (id : M → M) x ∘ Sum.map a id = Sum.elim a x := by
    funext i
    cases i <;> rfl
  rw [e]
  rfl

variable {T : L.Theory} {S : (WithPreds L).Theory}
lemma build [Nonempty M] [M ⊨ firstTheory T S] : HenkinModel T S s (domains s) := by
  have H := (Theory.model_iff (M := M) (firstTheory T S)).1 inferInstance
  have pick : ∀ Q, Allowed (domains s) Q →
      ∃ f : ∀ k : ℕ, ℕ → L.Formula (M ⊕ Fin k),
        ∀ k j x, x ∈ Q k j ↔ (f k j).Realize (Sum.elim id x) := by
    intro Q h
    unfold Allowed domains at h
    simp only [Set.mem_ofPred_eq] at h
    choose f hf using h
    exact ⟨f, hf⟩
  refine ⟨fun p hp => H p (Or.inl hp), fun k => ?_, ?_, ?_⟩
  · exact ⟨_, definable (s := s) (id : M → M) k (.falsum)⟩
  · intro Q h A k p v
    obtain ⟨f, hf⟩ := pick Q h
    let g : M ⊕ (A ⊕ Fin k) → (M ⊕ A) ⊕ Fin k := (Equiv.sumAssoc M A (Fin k)).symm
    refine Set.mem_of_eq_of_mem ?_ (definable (s := s) (Sum.elim id v) k
      (Formula.relabel g (replace f p)))
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    have e : Sum.elim (Sum.elim id v) x ∘ g = Sum.elim id (Sum.elim v x) := by
      funext i
      rcases i with i | i | i <;> rfl
    rw [e]
    exact (sub Q id (Sum.elim v x) f hf p default).symm
  · intro Q h p hp
    obtain ⟨f, hf⟩ := pick Q h
    have hc := H (close (replace f p)) (Or.inr ⟨p, hp, M, f, rfl⟩)
    exact (sub Q id default f hf p default).1 ((closure _).1 hc _)

lemma reduct [Nonempty M] {D} (h : HenkinModel T S s D) : M ⊨ firstTheory T S := by
  obtain ⟨ht, hn, hc, hs⟩ := h
  choose P hp using hn
  let Q : RelAssignment M := fun k _ => P k
  let inst := expand s Q
  let i : L →ᴸ WithPreds L := ⟨fun _ f => f, fun _ r => Sum.inl r⟩
  have hi : i.IsExpansionOn M := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  constructor
  rintro p (htp | ⟨φ, hφ, A, f, rfl⟩)
  · exact ht p htp
  apply (closure _).2
  intro v
  let u := v ∘ Sum.inl
  let F : RelAssignment M := fun k j => {x | (f k j).Realize (Sum.elim u x)}
  have hf : Allowed D F := by
    intro k j
    have e := hc Q (fun n _ => hp n) A k (i.onFormula (f k j)) u
    simpa only [LHom.realize_onFormula] using e
  have e : v = Sum.elim u (default : Empty → M) := by
    funext x
    cases x with
    | inl => rfl
    | inr z => cases z
  rw [e]
  exact (sub F u default f (fun _ _ _ => Iff.rfl) φ default).2 (hs F hf φ hφ)

lemma cons : Conservative T S := by
  intro ψ
  rw [Theory.models_sentence_iff]
  constructor
  · intro h N
    exact h N inferInstance inferInstance _ (build (M := N))
  · intro h N ne st D hd
    have hm := reduct hd
    exact h (Theory.ModelType.of (firstTheory T S) N)

lemma general (T : L.Theory) (S : (WithPreds L).Theory) :
    Conservative T S ∧ EffectiveTranslation T S := by
  refine ⟨cons, ?_⟩
  intro sentence check conclusion hc he complete sound
  have search : Partrec (fun c => Nat.rfind (fun n => Part.some (check c n))) :=
    Partrec.rfind hc.partrec.to₂
  refine ⟨_, search.comp (he.option_getD (Computable.const 0)), ?_⟩
  intro p c e
  obtain ⟨n, hn⟩ := (complete c).2 ((cons (T := T) (S := S) _).1 (sound p c e))
  simp only [e, Option.getD_some]
  constructor
  · exact Nat.rfind_dom.2 ⟨n, by simp [hn], fun _ => trivial⟩
  · intro q hq
    simpa using Nat.rfind_spec hq

end OMA.Aux_mo_334690

open OMA.Aux_mo_334690

theorem OMA.solution : type_of% @OMA.S_mo_334690.main := by
  exact ⟨general _ _, general _ _, fun _ => general⟩
