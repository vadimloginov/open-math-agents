import OMAStatements.S_mo_192181
import Mathlib

-- Problem: mo-192181
-- Upstream: https://mathoverflow.net/questions/192181
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_192181
open OMA.S_mo_192181

variable {T : ProvTheory}
inductive D (T : ProvTheory) (Γ : List T.Form) : T.Form → Prop where
| base {a} : T.Thm a → D T Γ a
| hyp {a} : a ∈ Γ → D T Γ a
| app {a b} : D T Γ (T.imp a b) → D T Γ a → D T Γ b

variable {Γ : List T.Form} {a b : T.Form}

lemma ident (T : ProvTheory) (x : T.Form) : T.Thm (T.imp x x) :=
  T.mp _ _ (T.mp _ _ (T.axS x (T.imp x x) x) (T.axK x (T.imp x x))) (T.axK x x)

lemma ded (h : D T (a :: Γ) b) : D T Γ (T.imp a b) := by
  induction h with
  | base h => exact .app (.base (T.axK _ _)) (.base h)
  | hyp h =>
    rcases List.mem_cons.mp h with e | m
    · subst_vars
      exact .base (ident T _)
    · exact .app (.base (T.axK _ _)) (.hyp m)
  | app _ _ i j => exact .app (.app (.base (T.axS _ _ _)) i) j

lemma closeD (h : D T [] a) : T.Thm a := by
  induction h with
  | base h => exact h
  | hyp h => cases h
  | app _ _ i j => exact T.mp _ _ i j

lemma wk (h : D T Γ a) : D T (b :: Γ) a := by
  induction h with
  | base h => exact .base h
  | hyp h => exact .hyp (List.mem_cons_of_mem _ h)
  | app _ _ i j => exact .app i j

lemma topD : D T (a :: Γ) a := .hyp List.mem_cons_self

lemma pairD (x : D T Γ a) (y : D T Γ b) : D T Γ (tAnd T a b) :=
  ded ((topD.app (wk x)).app (wk y))

lemma leftD (h : D T Γ (tAnd T a b)) : D T Γ a :=
  .app (.base (T.axDN a)) (ded ((wk h).app (ded (ded ((wk (wk topD)).app (wk topD))))))

lemma rightD (h : D T Γ (tAnd T a b)) : D T Γ b :=
  .app (.base (T.axDN b)) (ded ((wk h).app (ded (wk topD))))

lemma liftBox (n : HBL1 T) (k : HBL2 T) (h : T.Thm (T.imp a b)) :
    T.Thm (T.imp (T.Box a) (T.Box b)) :=
  T.mp _ _ (k a b) (n _ h)

lemma lobRule (T : ProvTheory) (n : HBL1 T) (k : HBL2 T) (f : HBL3 T)
    (d : HasNegBoxDiag T) (p : T.Form) (r : T.Thm (T.imp (T.Box p) p)) : T.Thm p := by
  obtain ⟨x,h⟩ := d p
  have u : T.Thm (T.imp x (T.imp (T.Box x) p)) := closeD (leftD (.base h))
  have v : T.Thm (T.imp (T.imp (T.Box x) p) x) := closeD (rightD (.base h))
  have w : T.Thm (T.imp (T.Box x) p) := by
    apply closeD
    apply ded
    have z : D T [T.Box x] (T.Box x) := topD
    exact .app (.base r) (.app (.app (.base (k _ _))
      (.app (.base (liftBox n k u)) z)) (.app (.base (f x)) z))
  exact T.mp _ _ w (n _ (T.mp _ _ v w))

lemma g2 (T : ProvTheory) (c : Consistent T) (n : HBL1 T) (k : HBL2 T)
    (f : HBL3 T) (d : HasNegBoxDiag T) : ¬ T.Thm (tNeg T (T.Box T.bot)) :=
  fun h => c (lobRule T n k f d _ h)

def G : ProvTheory where
  Form := ModalForm
  bot := .bot
  imp := ModalForm.imp
  Box := ModalForm.box
  Thm := GLProof
  axK := GLProof.axK
  axS := GLProof.axS
  axDN := GLProof.axDN
  mp := fun _ _ => GLProof.mp

lemma four (T : ProvTheory) (n : HBL1 T) (k : HBL2 T)
    (l : ∀ x, T.Thm (T.imp (T.Box (T.imp (T.Box x) x)) (T.Box x))) : HBL3 T := by
  intro p
  let x := tAnd T p (T.Box p)
  have u : T.Thm (T.imp x p) := closeD (ded (leftD topD))
  have v : T.Thm (T.imp x (T.Box p)) := closeD (ded (rightD topD))
  have w : T.Thm (T.imp p (T.imp (T.Box x) x)) :=
    closeD (ded (ded (pairD (wk topD) (.app (.base (liftBox n k u)) topD))))
  exact closeD (ded (.app (.base (liftBox n k v))
    (.app (.base (l x)) (.app (.base (liftBox n k w)) topD))))

lemma fixed (T : ProvTheory) (n : HBL1 T) (k : HBL2 T)
    (l : ∀ x, T.Thm (T.imp (T.Box (T.imp (T.Box x) x)) (T.Box x))) :
    T.Thm (tIff T (tNeg T (T.Box T.bot)) (tNeg T (T.Box (tNeg T (T.Box T.bot))))) := by
  have e : T.Thm (T.imp T.bot (tNeg T (T.Box T.bot))) := closeD (ded (ded (wk topD)))
  exact closeD (pairD
    (ded (ded ((wk topD).app (.app (.base (l T.bot)) topD))))
    (ded (ded ((wk topD).app (.app (.base (liftBox n k e)) topD)))))

lemma soundGL (F : KripkeFrame) (h : IsGLFrame F) (p : ModalForm)
    (d : GLProof p) : ValidInFrame F p := by
  induction d with
  | axK | axS | axDN | axDist =>
    simp only [ValidInFrame, mNeg, Forces]
    grind
  | axLob p =>
    intro V w
    simp only [Forces]
    intro r u hu
    induction u using h.2.induction with
    | h u ih =>
      apply r u hu
      exact fun v hv => ih v hv (h.1 w u v hu hv)
  | mp _ _ i j =>
    intro V w
    have r := i V w
    rw [Forces] at r
    exact r (j V w)
  | nec _ i =>
    intro V w
    rw [Forces]
    exact fun u _ => i V u

def frame : KripkeFrame := ⟨Nat, fun x y => y < x⟩

lemma independent : ¬ GLProof .bot ∧ ¬ GLProof mCon ∧ ¬ GLProof (.box .bot) := by
  have h : IsGLFrame frame := ⟨fun _ _ _ a b => Nat.lt_trans b a, Nat.lt_wfRel.wf⟩
  have s (p) (d : GLProof p) (w : Nat) := soundGL frame h p d (fun _ _ => False) w
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩
  · simpa only [Forces] using s _ d 0
  · have r := s _ d 0
    simp only [mCon, mNeg, Forces] at r
    exact r (fun u hu => Nat.not_lt_zero u hu)
  · have r := s _ d 1
    simp only [Forces] at r
    exact r (0 : Nat) Nat.zero_lt_one

lemma guarded (T : ProvTheory) (c : Consistent T) (n : HBL1 T) (k : HBL2 T)
    (f : HBL3 T) (d : HasNegBoxDiag T) :
    T.Thm (tNeg (guardedTheory T) ((guardedTheory T).Box (guardedTheory T).bot)) ∧
    HBL2 (guardedTheory T) ∧ ¬ HBL1 (guardedTheory T) := by
  let C := tNeg T (T.Box T.bot)
  refine ⟨?_, ?_, ?_⟩
  · change T.Thm (T.imp (tAnd T (T.Box T.bot) C) T.bot)
    exact closeD (ded ((rightD topD).app (leftD topD)))
  · intro a b
    change T.Thm (T.imp (tAnd T (T.Box (T.imp a b)) C)
      (T.imp (tAnd T (T.Box a) C) (tAnd T (T.Box b) C)))
    exact closeD (ded (ded (pairD
      (.app (.app (.base (k a b)) (leftD (wk topD))) (leftD topD)) (rightD topD))))
  · intro r
    have q : T.Thm (tAnd T (T.Box (T.imp T.bot T.bot)) C) := r _ (ident T T.bot)
    exact g2 T c n k f d (closeD (rightD (.base q)))

abbrev Val := Bool → Prop

def model (B : Val → Val) : ProvTheory where
  Form := Val
  bot := fun _ => False
  imp := fun p q i => p i → q i
  Box := B
  Thm := fun p => ∀ i, p i
  axK := fun _ _ _ a _ => a
  axS := fun _ _ _ _ f g x => f x (g x)
  axDN := fun _ _ h => Classical.byContradiction h
  mp := fun _ _ f g i => f i (g i)

lemma consistentM (B : Val → Val) : Consistent (model B) := fun h => h true

def noneB : Val → Val := fun _ _ => False
def someB : Val → Val := fun p _ => ∃ i, p i
def flipB : Val → Val := fun p i => p (!i)

lemma noDist : ¬ HBL2 (model someB) := by
  intro k
  let p : Val := fun i => i = true
  have r : (∃ i, p i → False) → (∃ i, p i) → ∃ _ : Bool, False :=
    k p (fun _ => False) true
  exact (r ⟨false, Bool.false_ne_true⟩ ⟨true, rfl⟩).elim fun _ h => h

lemma noFour : ¬ HBL3 (model flipB) := by
  intro f
  exact Bool.false_ne_true (f (fun i => i = true) false rfl)

lemma noDiag : ¬ HasNegBoxDiag (model id) := by
  intro d
  exact g2 (model id) (consistentM id) (fun _ h => h)
    (fun _ _ _ h => h) (fun _ _ h => h) d (fun _ h => h)

end OMA.Aux_mo_192181

open OMA.S_mo_192181 OMA.Aux_mo_192181

theorem OMA.solution : type_of% @OMA.S_mo_192181.main := by
  have n : HBL1 G := fun _ => GLProof.nec
  have k : HBL2 G := GLProof.axDist
  refine ⟨lobRule, g2, ?_, four G n k GLProof.axLob, fixed G n k GLProof.axLob,
    soundGL, independent, guarded, ?_, ?_, ?_, ?_⟩
  · intro T c h
    by_contra! r
    exact g2 T c r.1 r.2.1 r.2.2.1 r.2.2.2 h
  · exact ⟨model noneB, consistentM _, fun _ h => h, fun _ _ _ h => h.elim,
      fun r => r (fun _ => True) (fun _ => True.intro) true⟩
  · exact ⟨model someB, consistentM _, fun _ h => h.elim fun _ e => e,
      fun _ h i => ⟨i, h i⟩, fun _ i h => ⟨i, h⟩, noDist⟩
  · exact ⟨model flipB, consistentM _, fun _ h => h, fun _ h i => h (!i),
      fun _ _ _ h => h, noFour⟩
  · exact ⟨model id, consistentM _, fun _ h => h, fun _ h => h,
      fun _ _ _ h => h, fun _ _ h => h, noDiag⟩
