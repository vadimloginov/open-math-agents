import OMAStatements.S_mo_160482
import Mathlib

-- Problem: mo-160482
-- Upstream: https://mathoverflow.net/questions/160482
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol160482
open OMA.S_mo_160482 F

def actF (p : F) : Frame → F
  | .n => neg p
  | .b => box p
  | .u x => univ x p
  | .left q => arr p q
  | .right r => arr r p

def runF : List Frame → F → F
  | [], p => p
  | f :: fs, p => runF fs (actF p f)

def cls (s4 : Bool) (p : F) : List Frame → Prop := fun c => Der s4 (runF c p)

theorem cls_act (s4 : Bool) (p q : F) (f : Frame) (h : cls s4 p = cls s4 q) :
    cls s4 (actF p f) = cls s4 (actF q f) :=
  funext fun c => congrFun h (f :: c)

theorem cls_right (s4 : Bool) (r p q : F) (h : cls s4 p = cls s4 q) :
    cls s4 (arr r p) = cls s4 (arr r q) :=
  funext fun c => congrFun h (Frame.right r :: c)

def A (s4 : Bool) := {S : List Frame → Prop // ∃ p, S = cls s4 p}

def mk (s4 : Bool) (p : F) : A s4 := ⟨cls s4 p, p, rfl⟩

noncomputable def rep {s4 : Bool} (a : A s4) : F := Classical.choose a.2

theorem mk_rep {s4 : Bool} (a : A s4) : mk s4 (rep a) = a :=
  Subtype.ext (Classical.choose_spec a.2).symm

theorem rep_mk (s4 : Bool) (p : F) : cls s4 (rep (mk s4 p)) = cls s4 p :=
  (Classical.choose_spec (mk s4 p).2).symm

noncomputable def LM (s4 : Bool) : MatrixModel where
  A := A s4
  pred k l := mk s4 (atom k l)
  N a := mk s4 (neg (rep a))
  I a b := mk s4 (arr (rep a) (rep b))
  B a := mk s4 (box (rep a))
  U x a := mk s4 (univ x (rep a))
  D a := a.1 []

theorem I_mk (s4 : Bool) (p q : F) : (LM s4).I (mk s4 p) (mk s4 q) = mk s4 (arr p q) := by
  apply Subtype.ext
  show cls s4 (arr (rep (mk s4 p)) (rep (mk s4 q))) = cls s4 (arr p q)
  rw [show cls s4 (arr (rep (mk s4 p)) (rep (mk s4 q))) = cls s4 (arr p (rep (mk s4 q))) from
    cls_act s4 _ _ (Frame.left _) (rep_mk s4 p)]
  exact cls_right s4 _ _ _ (rep_mk s4 q)

theorem val_eq (s4 : Bool) (p : F) : val (LM s4) p = mk s4 p := by
  induction p with
  | atom k l => rfl
  | neg p ih =>
    show (LM s4).N (val (LM s4) p) = _
    rw [ih]; exact Subtype.ext (cls_act s4 _ _ Frame.n (rep_mk s4 p))
  | box p ih =>
    show (LM s4).B (val (LM s4) p) = _
    rw [ih]; exact Subtype.ext (cls_act s4 _ _ Frame.b (rep_mk s4 p))
  | univ x p ih =>
    show (LM s4).U x (val (LM s4) p) = _
    rw [ih]; exact Subtype.ext (cls_act s4 _ _ (Frame.u x) (rep_mk s4 p))
  | arr p q ihp ihq =>
    show (LM s4).I (val (LM s4) p) (val (LM s4) q) = _
    rw [ihp, ihq]; exact I_mk s4 p q

theorem act_eq (s4 : Bool) (p : F) (f : Frame) :
    act (LM s4) (mk s4 p) f = mk s4 (actF p f) := by
  cases f with
  | n => exact Subtype.ext (cls_act s4 _ _ Frame.n (rep_mk s4 p))
  | b => exact Subtype.ext (cls_act s4 _ _ Frame.b (rep_mk s4 p))
  | u x => exact Subtype.ext (cls_act s4 _ _ (Frame.u x) (rep_mk s4 p))
  | left q =>
    show (LM s4).I (mk s4 p) (val (LM s4) q) = _
    rw [val_eq]; exact I_mk s4 p q
  | right r =>
    show (LM s4).I (val (LM s4) r) (mk s4 p) = _
    rw [val_eq]; exact I_mk s4 r p

theorem run_eq (s4 : Bool) (c : List Frame) :
    ∀ p, run (LM s4) c (mk s4 p) = mk s4 (runF c p) := by
  induction c with
  | nil => intro p; rfl
  | cons f c ih =>
    intro p
    show run (LM s4) c (act (LM s4) (mk s4 p) f) = _
    rw [act_eq]; exact ih _

end OMA.Sol160482

open OMA.S_mo_160482 OMA.Sol160482 in
theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  constructor
  · intro h M hM _
    induction h with
    | ax h => exact hM.1 _ h
    | mp _ _ ih1 ih2 => exact hM.2.1 _ _ ih1 ih2
    | nec _ ih => exact hM.2.2.1 _ ih
    | gen x _ ih => exact hM.2.2.2 x _ ih
  · intro h
    have adm : admissible s4 (LM s4) := by
      refine ⟨fun q hq => ?_, fun a b => ?_, fun a => ?_, fun x a => ?_⟩
      · rw [val_eq]; exact Der.ax hq
      · rw [← mk_rep a, ← mk_rep b, I_mk]; exact fun h1 h2 => Der.mp h1 h2
      · rw [← mk_rep a, show (LM s4).B (mk s4 (rep a)) = mk s4 (F.box (rep a)) from
          act_eq s4 _ Frame.b]
        exact fun h1 => Der.nec h1
      · rw [← mk_rep a, show (LM s4).U x (mk s4 (rep a)) = mk s4 (F.univ x (rep a)) from
          act_eq s4 _ (Frame.u x)]
        exact fun h1 => Der.gen x h1
    have red : reduced (LM s4) := by
      intro a b hab
      rw [← mk_rep a, ← mk_rep b] at hab ⊢
      simp only [run_eq] at hab
      exact Subtype.ext (funext fun c => propext (hab c))
    have := h (LM s4) adm red
    rw [val_eq] at this
    exact this
