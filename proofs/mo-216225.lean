import OMAStatements.S_mo_216225
import Mathlib

-- Problem: mo-216225
-- Upstream: https://mathoverflow.net/questions/216225
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_216225
open OMA.S_mo_216225 Cardinal

lemma overlap {B : Type*} [CompleteBooleanAlgebra B] {ι : Type*}
    {x p : B} (hx : x ≠ ⊥) (hle : x ≤ p) {f : ι → B} (hf : iSup f = p) :
    ∃ i, x ⊓ f i ≠ ⊥ := by
  by_contra! h
  apply hx
  calc
    x = x ⊓ iSup f := by rw [hf, inf_eq_left.mpr hle]
    _ = ⊥ := by simp [inf_iSup_eq, h]

lemma small {B : Type*} [CompleteBooleanAlgebra B] {o : Ordinal}
    (ho : ForceableRecursive (B := B) o) : Countable o.ToType := by
  obtain ⟨D, p, w, hp, H⟩ := ho
  have le (a : D.Domain) (b : o.ToType) : w a b ≤ p :=
    (le_iSup (w a) b).trans_eq (H.rows a)
  have unique (b : o.ToType) : ∀ c, b < c → ∀ a, w a b ≠ ⊥ → w a c ≠ ⊥ → False := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro c hbc a hb hc
      obtain ⟨e, he⟩ := overlap hc (le a c) (H.columns b)
      have hea := (H.compatible (by rw [inf_comm]; exact he : w e b ⊓ w a c ≠ ⊥)).2.mpr hbc
      obtain ⟨d, hd⟩ := overlap hb (le a b) (H.rows e)
      have hdb := (H.compatible (by rw [inf_comm]; exact hd : w e d ⊓ w a b ≠ ⊥)).2.mp hea
      exact ih d hdb b hdb e (fun h => hd (by simp [h]))
        (fun h => he (by simp [h]))
  choose g hg using fun b => overlap hp le_rfl (H.columns b)
  have nz (b) : w (g b) b ≠ ⊥ := fun h => hg b (by simp [h])
  apply Function.Injective.countable (f := fun b => (g b).val)
  intro b c h
  have eq : g b = g c := Subtype.ext h
  rcases lt_trichotomy b c with hlt | heq | hgt
  · exact (unique b c hlt (g b) (nz b) (eq.symm ▸ nz c)).elim
  · exact heq
  · exact (unique c b hgt (g c) (nz c) (eq ▸ nz b)).elim

end OMA.Aux_mo_216225

open Cardinal OMA.Aux_mo_216225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216225.main) := by
  intro h
  obtain ⟨B, alg, ho⟩ := h (ℵ₁).ord
  have hc := mk_le_aleph0_iff.mpr (small ho)
  rw [mk_toType, card_ord] at hc
  exact aleph0_lt_aleph_one.not_ge hc
