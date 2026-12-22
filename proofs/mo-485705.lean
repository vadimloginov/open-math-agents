import OMAStatements.S_mo_485705
import Mathlib

-- ID: mo-485705
-- UTC: 2026-12-22T17:23:55Z
-- SHA: 66dbaa7376de9bb12eb715a87d21a7c35f12b17b
-- Model: GPT-6

open OMA.S_mo_485705

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L inst j
  have fixed (F : Set L) (hf : frameFilter F) (a : L) :
      prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
    constructor
    · intro h c hc
      exact le_antisymm ((le_sSup (s := {b | ∃ d ∈ F, b ⊓ d ≤ a})
        (show c ⇨ a ∈ _ from ⟨c, hc, himp_inf_le⟩)).trans h.le) le_himp
    · intro h
      apply le_antisymm
      · apply sSup_le
        rintro b ⟨c, hc, hb⟩
        exact (le_himp_iff.mpr hb).trans (h c hc).le
      · exact le_sSup ⟨⊤, hf.1, inf_le_left⟩
  let G := {c : L | j c = ⊤}
  have hg : frameFilter G := by
    refine ⟨map_top j, ?_, ?_⟩
    · intro a b ha hab
      exact top_unique ((show j a = ⊤ from ha).ge.trans (j.monotone hab))
    · intro a b ha hb
      change j (a ⊓ b) = ⊤
      rw [j.map_inf, show j a = ⊤ from ha, show j b = ⊤ from hb, inf_top_eq]
  let k := ⨆ c : G, openNucleus c.val
  have kj : k ≤ j := by
    apply iSup_le
    intro c x
    change c.val ⇨ x ≤ j x
    calc
      _ ≤ j (c.val ⇨ x) := j.le_apply
      _ = j ((c.val ⇨ x) ⊓ c.val) := by
        rw [j.map_inf, show j c.val = ⊤ from c.property, inf_top_eq]
      _ ≤ j x := j.monotone himp_inf_le
  constructor
  · constructor
    · rintro ⟨F, hf, he⟩
      refine le_antisymm ?_ kj
      intro x
      apply (j.monotone (k.le_apply (x := x))).trans
      apply ((he (k x)).mpr ((fixed F hf (k x)).mpr ?_)).le
      intro c hc
      have h := (fixed F hf (j c)).mp ((he _).mp (j.idempotent c)) c hc
      have cg : j c = ⊤ := h.symm.trans (himp_eq_top_iff.mpr j.le_apply)
      have hk : openNucleus c ≤ k := le_iSup (fun d : G => openNucleus d.val) ⟨c, cg⟩
      exact le_antisymm ((hk (k x)).trans (k.idempotent x).le) le_himp
    · intro hj
      refine ⟨G, hg, fun a => Iff.trans ?_ (fixed G hg a).symm⟩
      constructor
      · intro ha c hc
        have hk : openNucleus c ≤ k := le_iSup (fun d : G => openNucleus d.val) ⟨c, hc⟩
        exact le_antisymm ((hk a).trans (((show j = k from hj).ge a).trans ha.le)) le_himp
      · intro ha
        let m : Nucleus L := {
          toFun x := (x ⇨ a) ⇨ a
          le_apply' _ := le_himp_himp
          idempotent' _ := himp_le_himp_right le_himp_himp
          map_inf' x y := by
            refine le_antisymm (le_inf (himp_le_himp_right (himp_le_himp_right inf_le_left))
              (himp_le_himp_right (himp_le_himp_right inf_le_right))) ?_
            rw [← himp_himp, le_himp_iff, inf_assoc, ← le_himp_iff', inf_comm]
            exact (himp_triangle x (y ⇨ a) a).trans le_himp_himp }
        have km : k ≤ m := by
          apply iSup_le
          intro c x
          change c.val ⇨ x ≤ (x ⇨ a) ⇨ a
          exact le_himp_iff.mpr ((himp_triangle c.val x a).trans (ha _ c.property).le)
        have ma : m a = a := by change (a ⇨ a) ⇨ a = a; simp
        exact le_antisymm (((show j = k from hj).le a).trans ((km a).trans ma.le)) j.le_apply
  · intro F hf he
    exact (he ⊥).trans (fixed F hf ⊥)
