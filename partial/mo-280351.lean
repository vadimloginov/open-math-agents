import OMAStatements.S_mo_280351
import Mathlib
-- ID: mo-280351
-- UTC: 2026-12-26T12:49:49Z
-- SHA: b2e0813a0e96b41520f949767802ba764a1de428
-- Model: GPT-6

-- A later cosyzygy cannot be a retract of an earlier one along any
-- projective coresolution. This leaves the nonperiodic case open.
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_280351

theorem OMA.partial_1 {A : Type} [Ring A] (Y P : ℕ → ModuleCat.{0} A)
    (M : ModuleCat.{0} A) (cute : IsCutePair A (Y 0) M)
    (f : ∀ n, Y n ⟶ P n) (g : ∀ n, P n ⟶ Y (n+1))
    (w : ∀ n, f n ≫ g n = 0)
    (ex : ∀ n, (ShortComplex.mk (f n) (g n) (w n)).ShortExact)
    (proj : ∀ n, Projective (P n))
    {i j : ℕ} (h : i < j) (a : Y j ⟶ Y i) (b : Y i ⟶ Y j) :
    a ≫ b ≠ 𝟙 (Y j) := by
  obtain ⟨_, _, _, _, l, hl, hn, hv⟩ := cute
  have shift (k n : ℕ) :
      Subsingleton (Ext.{0} (Y k) M (n+1+k)) ↔ Subsingleton (Ext.{0} (Y 0) M (n+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := proj k
      have hp : Subsingleton (Ext.{0} (P k) M (n+k+1)) := Ext.subsingleton_of_projective (P k) M (n+k)
      rw [show n+k+1 = n+1+k by omega] at hp
      rw [← ih]
      constructor
      · intro H
        apply subsingleton_of_forall_eq 0
        intro x
        obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (ex k) M x
          (show 1 + (n+1+k) = n+1+(k+1) by omega) (H.elim _ _)
        rw [← hz, Subsingleton.elim z 0, Ext.comp_zero]
      · intro H
        apply subsingleton_of_forall_eq 0
        intro x
        obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ (ex k) M x
          (Ext.eq_zero_of_projective _) (show 1 + (n+1+k) = n+1+(k+1) by omega)
        rw [← hz, H.elim z 0, Ext.comp_zero]
  intro hab
  have hi := (shift i (l+(j-i)-1)).mpr (by
    rw [Nat.sub_add_cancel (by omega)]
    exact hv (j-i) (by omega))
  rw [show l+(j-i)-1+1+i = l-1+1+j by omega] at hi
  have hj : Subsingleton (Ext.{0} (Y j) M (l-1+1+j)) := by
    apply subsingleton_of_forall_eq 0
    intro x
    have hz := hi.elim ((Ext.mk₀ b).comp x (zero_add _)) 0
    rw [← Ext.mk₀_id_comp x, ← hab, ← Ext.mk₀_comp_mk₀_assoc, hz, Ext.comp_zero]
  have H := (shift j (l-1)).mp hj
  rw [Nat.sub_add_cancel hl] at H
  obtain ⟨x, y, hxy⟩ := hn.exists_pair_ne
  exact hxy (H.elim x y)
