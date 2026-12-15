import OMAStatements.S_mo_40936
import Mathlib

-- Problem: mo-40936
-- Upstream: https://mathoverflow.net/questions/40936
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_40936
open CategoryTheory OMA.S_mo_40936

variable {I : Type} (r s : Setoid I)

inductive Reach : (I → I) → Prop
| start : Reach id
| step {f g : I → I} : Reach f → ((∀ i, r i (g i)) ∨ (∀ i, s i (g i))) →
    Reach (f ∘ g)

lemma collapse [Fintype I] :
    ∃ f, Reach r s f ∧ ∀ i j, (r ⊔ s) i j → f i = f j := by
  classical
  let t := r ⊔ s
  let p := fun i => (Quotient.mk t i).out
  have hp (i j) (h : t i j) : p i = p j := congrArg Quotient.out (Quotient.sound h)
  have ht (i) : t (p i) i := Quotient.exact (Quotient.out_eq (Quotient.mk t i))
  suffices ∀ (u : Finset I) (f : I → I), Reach r s f →
      (∀ i, f (p i) = p i) → (∀ i, i ∉ u → f i = p i) → Reach r s p from
    ⟨p, this Finset.univ id .start (by simp) (by simp), hp⟩
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro f hf hfix hu
    by_cases h : f = p
    · exact h ▸ hf
    let A := fun i => f i = p i
    have edge : ∃ i j, ¬ A i ∧ A j ∧ (r i j ∨ s i j) := by
      by_contra he
      have aux (i j) (e : r i j ∨ s i j) (hj : A j) : A i := by
        by_contra hi
        exact he ⟨i,j,hi,hj,e⟩
      have sub : t ≤ Setoid.ker A := by
        apply sup_le
        · intro i j e
          exact propext ⟨aux j i (.inl (r.symm e)), aux i j (.inl e)⟩
        · intro i j e
          exact propext ⟨aux j i (.inr (s.symm e)), aux i j (.inr e)⟩
      apply h
      funext i
      have eq : A (p i) = A i := sub (ht i)
      exact eq.mp ((hfix i).trans (hp _ _ (ht i)).symm)
    obtain ⟨i,j,hi,hj,e⟩ := edge
    let g := fun k => if k = i then j else k
    have hg (a : Setoid I) (ha : a i j) : ∀ k, a k (g k) := by
      intro k
      unfold g
      split
      · subst k
        exact ha
      · exact a.refl _
    have keep (k) (hk : A k) : (f ∘ g) k = p k := by
      have ne : k ≠ i := by rintro rfl; contradiction
      simpa [g, ne] using (show f k = p k from hk)
    apply ih (u.erase i) (Finset.erase_ssubset (show i ∈ u by
      by_contra hn
      exact hi (hu i hn))) (f ∘ g) (.step hf (e.imp (hg r) (hg s)))
    · intro k
      exact (keep _ ((hfix k).trans (hp _ _ (ht k)).symm)).trans (hp _ _ (ht k))
    · intro k hk
      by_cases he : k = i
      · subst k
        have rel : t i j := e.elim (fun a => (le_sup_left : r ≤ t) a)
          (fun a => (le_sup_right : s ≤ t) a)
        simpa [g] using (show f j = p i from hj.trans (hp i j rel).symm)
      · exact keep k (hu k (fun h => hk (Finset.mem_erase.mpr ⟨he,h⟩)))

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
noncomputable def pull (n : ℕ) (f : C(X,Y)) : H Y n →ₗ[ℤ] H X n :=
  ((cohom n).map (TopCat.ofHom f)).unop.hom

lemma comp (n : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (x : H Z n) :
    pull n f (pull n g x) = pull n (g.comp f) x := by
  unfold pull
  rw [TopCat.ofHom_comp, Functor.map_comp, unop_comp]
  rfl

lemma ident (n : ℕ) (x : H X n) : pull n (ContinuousMap.id X) x = x := by
  unfold pull
  rw [TopCat.ofHom_id, (cohom n).map_id, unop_id]
  rfl

def inc (P : Set X) : C(P,X) := ⟨Subtype.val, continuous_subtype_val⟩

def act (X : Type) [TopologicalSpace X] (g : I → I) : C(I → X,I → X) :=
  ⟨fun x => x ∘ g, continuous_pi fun i => continuous_apply (g i)⟩

lemma fixed {g : I → I} (hg : ∀ i, r i (g i)) (x : I → X)
    (hx : x ∈ diagonal X r) : act X g x = x :=
  funext fun i => (hx i (g i) (hg i)).symm

lemma diff {g : I → I} (hg : ∀ i, r i (g i)) (n : ℕ) (a : H (I → X) n) :
    a - pull n (act X g) a ∈ LinearMap.ker (restrict (diagonal X r) n).hom := by
  let i := inc (diagonal X r)
  have he : (act X g).comp i = i := ContinuousMap.ext fun x => fixed r hg x.val x.property
  change pull n i (a - pull n (act X g) a) = 0
  rw [map_sub, comp, he, sub_self]

lemma total {f : I → I} (hf : Reach r s f) (n : ℕ) (a : H (I → X) n) :
    a - pull n (act X f) a ∈ LinearMap.ker (restrict (diagonal X r) n).hom ⊔
      LinearMap.ker (restrict (diagonal X s) n).hom := by
  induction hf generalizing a with
  | start =>
    have he : act X (id : I → I) = ContinuousMap.id _ := rfl
    rw [he, ident, sub_self]
    exact zero_mem _
  | @step f g _ hg ih =>
    let b := pull n (act X g) a
    have he : act X (f ∘ g) = (act X g).comp (act X f) := rfl
    rw [he, ← comp, ← sub_add_sub_cancel a b]
    refine Submodule.add_mem _ ?_ (ih b)
    rcases hg with h | h
    · exact Submodule.mem_sup_left (diff r h n a)
    · exact Submodule.mem_sup_right (diff s h n a)

lemma subsetKer {P Q : Set X} (h : Q ⊆ P) (n : ℕ) :
    LinearMap.ker (restrict P n).hom ≤ LinearMap.ker (restrict Q n).hom := by
  let i : C(Q,P) := ⟨Set.inclusion h, continuous_inclusion h⟩
  intro a ha
  change pull n (inc P) a = 0 at ha
  change pull n ((inc P).comp i) a = 0
  rw [← comp, ha, map_zero]

noncomputable def addIso {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (h : Function.Surjective f) :
    (M ⧸ LinearMap.ker f) ≃+ N := (f.quotKerEquivOfSurjective h).toAddEquiv

end OMA.Aux_mo_40936

open OMA.Aux_mo_40936 OMA.S_mo_40936

theorem OMA.solution : type_of% @OMA.S_mo_40936.main := by
  intro X _ _ m r s n P Q K
  obtain ⟨f,hf,hc⟩ := collapse r s
  let D := P ∩ Q
  have fixes (x : D) : act X f x.val = x.val := by
    clear hc
    induction hf with
    | start => rfl
    | @step u g _ hg ih =>
      change act X g (act X u x.val) = _
      rw [ih]
      exact hg.elim (fun h => fixed r h _ x.property.1) (fun h => fixed s h _ x.property.2)
  have mem (x : Fin m → X) : act X f x ∈ D :=
    ⟨fun i j h => congrArg x (hc i j ((le_sup_left : r ≤ r ⊔ s) h)),
     fun i j h => congrArg x (hc i j ((le_sup_right : s ≤ r ⊔ s) h))⟩
  let d : C(Fin m → X,D) := ⟨fun x => ⟨act X f x, mem x⟩, (act X f).continuous.subtype_mk _⟩
  have hd : d.comp (inc D) = ContinuousMap.id D :=
    ContinuousMap.ext fun x => Subtype.ext (fixes x)
  have sur : Function.Surjective (pull n (inc D)) := by
    intro a
    exact ⟨pull n d a, by rw [comp, hd, ident]⟩
  have eq : K = LinearMap.ker (pull n (inc D)) := by
    apply le_antisymm
    · exact sup_le (subsetKer (Set.inter_subset_left (s := P) (t := Q)) n)
        (subsetKer (Set.inter_subset_right (s := P) (t := Q)) n)
    · intro a ha
      change pull n (inc D) a = 0 at ha
      have h := total r s hf n a
      have he : act X f = (inc D).comp d := rfl
      rw [he, ← comp, ha, map_zero, sub_zero] at h
      exact h
  rw [eq]
  let e : (H (Fin m → X) n ⧸ LinearMap.ker (pull n (inc D))) ≃+ H D n :=
    addIso _ sur
  exact ⟨e.toIntLinearEquiv, fun a => rfl⟩
