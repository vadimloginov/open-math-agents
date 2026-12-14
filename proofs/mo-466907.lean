import OMAStatements.S_mo_466907
import Mathlib

-- Problem: mo-466907
-- Upstream: https://mathoverflow.net/questions/466907
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_466907

namespace OMA.Aux_mo_466907

variable {P M : Type} [Preorder P] [AddCommGroup M] {n : ℕ}

lemma swapFace (i : Fin (n+3)) (j : Fin (n+2)) (s : Simplex P (n+2)) :
    face (j.predAbove i) (face (i.succAbove j) s) = face j (face i s) := by
  apply Subtype.ext
  funext k
  exact congrArg s.val (Fin.succAbove_succAbove_succAbove_predAbove i j k)

lemma faces (i j : Fin (n+2)) (s : Simplex P (n+2)) (h : i ≤ j) :
    face j (face i.castSucc s) = face i (face j.succ s) := by
  simpa only [Fin.predAbove_castSucc_of_le _ _ h, Fin.succAbove_castSucc_of_le _ _ h]
    using (swapFace i.castSucc j s).symm

lemma square (f : Simplex P n → M) (s : Simplex P (n+2)) :
    coboundary (n+1) (coboundary n f) s = 0 := by
  simp only [coboundary, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i,j⟩ _
    dsimp only
    rw [swapFace]
    have h : (i.succAbove j).val + (j.predAbove i).val = i.val + j.val + 1 ∨
        i.val + j.val = (i.succAbove j).val + (j.predAbove i).val + 1 := by
      simp only [Fin.succAbove, Fin.predAbove, apply_dite Fin.val, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc,
        Fin.val_pred, Fin.coe_castPred, Fin.val_succ]
      split_ifs <;> omega
    rcases h with h | h <;> rw [h, pow_succ] <;> simp
  · intro p _ _ e
    exact Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst e)
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

variable {t : P} (ht : ∀ p : P, p ≤ t)

def cone (ht : ∀ p : P, p ≤ t) (s : Simplex P n) : Simplex P (n+1) :=
  ⟨Fin.snoc (α := fun _ => P) s.val t, by
    intro i j
    induction j using Fin.lastCases with
    | last => intro _; rw [Fin.snoc_last]; exact ht _
    | cast j =>
      induction i using Fin.lastCases with
      | last => intro h; exact False.elim ((Fin.castSucc_lt_last j).not_ge h)
      | cast i =>
        intro h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact s.property (Fin.castSucc_le_castSucc_iff.mp h)⟩

lemma removeTop (s : Simplex P n) : face (Fin.last _) (cone ht s) = s := by
  apply Subtype.ext
  funext k
  simp [face, cone]

lemma coneFace (i : Fin (n+2)) (s : Simplex P (n+1)) :
    face i.castSucc (cone ht s) = cone ht (face i s) := by
  have e := faces i (Fin.last _) (cone ht s) (Fin.le_last i)
  rw [Fin.succ_last, removeTop] at e
  apply Subtype.ext
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp only [face, cone, Function.comp_apply, Fin.succAbove_castSucc_of_le i _ (Fin.le_last i),
      Fin.succ_last, Fin.snoc_last]
  | cast k =>
    have a := congrArg (fun x => x.val k) e
    simp only [face, Function.comp_apply, Fin.succAbove_last] at a
    simp only [cone, Fin.snoc_castSucc]
    exact a

lemma contract (f : Simplex P (n+1) → M)
    (hf : ∀ s, coboundary (n+1) f s = 0) (s : Simplex P (n+1)) :
    coboundary n (fun x => (-1 : ℤ)^(n+1) • f (cone ht x)) s = f s := by
  have h := hf (cone ht s)
  rw [coboundary, Fin.sum_univ_castSucc, removeTop] at h
  simp only [coneFace, Fin.val_castSucc, Fin.val_last, pow_succ (-1 : ℤ) (n+1),
    mul_neg_one, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [coboundary]
  simp_rw [smul_comm _ ((-1 : ℤ)^(n+1)), ← Finset.smul_sum]
  rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

include ht in
lemma constant (f : Simplex P 0 → M) (hf : ∀ s, coboundary 0 f s = 0)
    (s : Simplex P 0) : f s = f ⟨fun _ => t, fun _ _ _ => le_refl t⟩ := by
  have e : face 0 (cone ht s) = (⟨fun _ => t, fun _ _ _ => le_refl t⟩ : Simplex P 0) := by
    apply Subtype.ext
    funext k
    rw [show k = 0 by omega]
    change Fin.snoc (α := fun _ : Fin 2 => P) s.val t (Fin.last 1) = t
    rw [Fin.snoc_last]
  have h := hf (cone ht s)
  rw [coboundary, Fin.sum_univ_castSucc, Fin.sum_univ_one, removeTop] at h
  symm
  simpa [e, ← sub_eq_add_neg, sub_eq_zero] using h

end OMA.Aux_mo_466907

open OMA.Aux_mo_466907

theorem OMA.solution : type_of% @OMA.S_mo_466907.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ M _ n
    exact ⟨faces, square⟩
  · intro G _ F M _ n f hf g s
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x => (-1 : ℤ)^i.val • x) (hf g (face i s))
  · intro P _ M _ t ht
    exact ⟨fun _ f hf => ⟨_, contract ht f hf⟩, constant ht⟩
  · rintro G _ F M _ ⟨H,hH,hU⟩ n f hi hf
    let t : { S : Set G // S ∈ CosetPoset G F } :=
      ⟨Set.univ, 1, H, hH, by simp [hU]⟩
    have ht : ∀ p, p ≤ t := fun p => Set.subset_univ p.val
    refine ⟨_, ?_, contract ht f hf⟩
    intro g s
    have e : cone ht (actSimplex g s) = actSimplex g (cone ht s) := by
      apply Subtype.ext
      funext k
      induction k using Fin.lastCases with
      | cast k => simp only [cone, actSimplex, Fin.snoc_castSucc]
      | last =>
        apply Subtype.ext
        simp only [cone, actSimplex, Fin.snoc_last]
        change (Set.univ : Set G) = leftTranslate g Set.univ
        symm
        apply Set.eq_univ_of_forall
        exact fun x => ⟨g⁻¹ * x, Set.mem_univ _, mul_inv_cancel_left g x⟩
    dsimp only
    rw [e, hi]
