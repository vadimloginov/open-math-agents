import OMAStatements.S_mo_509728
import Mathlib

-- Problem: mo-509728
-- Upstream: https://mathoverflow.net/questions/509728
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux509728
open OMA.S_mo_509728

theorem sound {a b : Formula} (h : Entails a b) (H : HeytingAlg) (val : Nat → H.Carrier) :
    H.le (eval H val a) (eval H val b) := by
  induction h with
  | refl a => exact H.le_refl _
  | trans _ _ ih1 ih2 => exact H.le_trans ih1 ih2
  | bot_elim a => exact H.bot_le _
  | top_intro a => exact H.le_top _
  | and_elim_l a b => exact H.inf_le_left _ _
  | and_elim_r a b => exact H.inf_le_right _ _
  | and_intro _ _ ih1 ih2 => exact H.le_inf ih1 ih2
  | or_intro_l a b => exact H.le_sup_left _ _
  | or_intro_r a b => exact H.le_sup_right _ _
  | or_elim _ _ ih1 ih2 => exact H.sup_le ih1 ih2
  | imp_intro _ ih => exact H.le_himp_iff.mpr ih
  | imp_elim _ ih => exact H.le_himp_iff.mp ih

theorem and_mono {a a' b b' : Formula} (h1 : Entails a a') (h2 : Entails b b') :
    Entails (Formula.and a b) (Formula.and a' b') :=
  Entails.and_intro (Entails.trans (Entails.and_elim_l a b) h1)
    (Entails.trans (Entails.and_elim_r a b) h2)

theorem or_mono {a a' b b' : Formula} (h1 : Entails a a') (h2 : Entails b b') :
    Entails (Formula.or a b) (Formula.or a' b') :=
  Entails.or_elim (Entails.trans h1 (Entails.or_intro_l a' b'))
    (Entails.trans h2 (Entails.or_intro_r a' b'))

theorem imp_mono {a a' b b' : Formula} (h1 : Entails a' a) (h2 : Entails b b') :
    Entails (Formula.imp a b) (Formula.imp a' b') :=
  Entails.imp_intro (Entails.trans (and_mono (Entails.refl _) h1)
    (Entails.trans (Entails.imp_elim (Entails.refl _)) h2))

def S : Setoid Formula where
  r a b := Entails a b ∧ Entails b a
  iseqv := ⟨fun a => ⟨Entails.refl a, Entails.refl a⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨Entails.trans h1.1 h2.1, Entails.trans h2.2 h1.2⟩⟩

abbrev Q := Quotient S

def qle : Q → Q → Prop :=
  Quotient.lift₂ (fun a b => Entails a b) (fun _ _ _ _ ha hb =>
    propext ⟨fun h => Entails.trans ha.2 (Entails.trans h hb.1),
      fun h => Entails.trans ha.1 (Entails.trans h hb.2)⟩)

def qinf : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (Formula.and a b)) (fun _ _ _ _ ha hb =>
    Quotient.sound ⟨and_mono ha.1 hb.1, and_mono ha.2 hb.2⟩)

def qsup : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (Formula.or a b)) (fun _ _ _ _ ha hb =>
    Quotient.sound ⟨or_mono ha.1 hb.1, or_mono ha.2 hb.2⟩)

def qhimp : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (Formula.imp a b)) (fun _ _ _ _ ha hb =>
    Quotient.sound ⟨imp_mono ha.2 hb.1, imp_mono ha.1 hb.2⟩)

def L : HeytingAlg where
  Carrier := Q
  le := qle
  bot := Quotient.mk S Formula.bot
  top := Quotient.mk S Formula.top
  inf := qinf
  sup := qsup
  himp := qhimp
  le_refl := fun x => Quotient.inductionOn x fun a => Entails.refl a
  le_trans := fun {x y z} => Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => Entails.trans h1 h2
  le_antisymm := fun {x y} => Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
  bot_le := fun x => Quotient.inductionOn x fun a => Entails.bot_elim a
  le_top := fun x => Quotient.inductionOn x fun a => Entails.top_intro a
  inf_le_left := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.and_elim_l a b
  inf_le_right := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.and_elim_r a b
  le_inf := fun {z x y} => Quotient.inductionOn₃ z x y fun _ _ _ h1 h2 => Entails.and_intro h1 h2
  le_sup_left := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.or_intro_l a b
  le_sup_right := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.or_intro_r a b
  sup_le := fun {x y z} => Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => Entails.or_elim h1 h2
  le_himp_iff := fun {x y z} => Quotient.inductionOn₃ x y z fun _ _ _ =>
    ⟨fun h => Entails.imp_elim h, fun h => Entails.imp_intro h⟩

theorem eval_L (φ : Formula) :
    eval L (fun n => Quotient.mk S (Formula.var n)) φ = Quotient.mk S φ := by
  induction φ with
  | var n => rfl
  | bot => rfl
  | top => rfl
  | and a b iha ihb => simp only [eval, iha, ihb]; rfl
  | or a b iha ihb => simp only [eval, iha, ihb]; rfl
  | imp a b iha ihb => simp only [eval, iha, ihb]; rfl

theorem complete (φ : Formula) (h : ValidHeyting φ) : Provable φ := by
  have h1 := h L (fun n => Quotient.mk S (Formula.var n))
  rw [eval_L] at h1
  exact (Quotient.exact h1 : Entails φ Formula.top ∧ Entails Formula.top φ).2

theorem himp3 (x y z : Fin 3) : x ≤ (if y ≤ z then 2 else z) ↔ min x y ≤ z := by revert x y z; decide
theorem trans3 (x y z : Fin 3) : x ≤ y → y ≤ z → x ≤ z := by revert x y z; decide
theorem antisymm3 (x y : Fin 3) : x ≤ y → y ≤ x → x = y := by revert x y; decide
theorem leinf3 (z x y : Fin 3) : z ≤ x → z ≤ y → z ≤ min x y := by revert x y z; decide
theorem supLe3 (x y z : Fin 3) : x ≤ z → y ≤ z → max x y ≤ z := by revert x y z; decide

def H3 : HeytingAlg where
  Carrier := Fin 3
  le := (· ≤ ·)
  bot := 0
  top := 2
  inf := min
  sup := max
  himp := fun y z => if y ≤ z then 2 else z
  le_refl := by decide
  le_trans := fun {x y z} => trans3 x y z
  le_antisymm := fun {x y} => antisymm3 x y
  bot_le := by decide
  le_top := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := fun {z x y} => leinf3 z x y
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := fun {x y z} => supLe3 x y z
  le_himp_iff := fun {x y z} => himp3 x y z

theorem not_lem : ¬ Provable (Formula.or (Formula.var 0) (Formula.imp (Formula.var 0) Formula.bot)) := by
  intro h
  have h1 := sound h H3 (fun _ => (1 : Fin 3))
  have h2 : ¬ ((2 : Fin 3) ≤ max 1 (if (1 : Fin 3) ≤ 0 then 2 else 0)) := by decide
  exact h2 h1

end OMA.Aux509728

theorem OMA.solution : type_of% @OMA.S_mo_509728.main := by
  refine ⟨fun φ => ⟨fun h H val => ?_, OMA.Aux509728.complete φ⟩, OMA.Aux509728.not_lem⟩
  exact H.le_antisymm (H.le_top _) (OMA.Aux509728.sound h H val)
