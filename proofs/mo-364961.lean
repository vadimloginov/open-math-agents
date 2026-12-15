import OMAStatements.S_mo_364961
import Mathlib

-- Problem: mo-364961
-- Upstream: https://mathoverflow.net/questions/364961
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_364961
open OMA.S_mo_364961 ModalFormula GLProv

inductive Der (Γ : List ModalFormula) : ModalFormula → Prop
  | hyp {A} : A ∈ Γ → Der Γ A
  | base {A} : GLProv A → Der Γ A
  | app {A B} : Der Γ (imp A B) → Der Γ A → Der Γ B

variable {Γ : List ModalFormula} {A B : ModalFormula}

lemma ded (h : Der (A :: Γ) B) : Der Γ (imp A B) := by
  induction h with
  | hyp h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .app (.app (.base (axS _ (imp bot _) _)) (.base (axK _ _))) (.base (axK _ _))
    · exact .app (.base (axK _ _)) (.hyp h)
  | base h => exact .app (.base (axK _ _)) (.base h)
  | app _ _ f x => exact .app (.app (.base (axS _ _ _)) f) x

lemma closeDer (h : Der [] A) : GLProv A := by
  induction h with
  | hyp h => simp at h
  | base h => exact h
  | app _ _ f x => exact mp f x

lemma liftBox (h : GLProv (imp A B)) : GLProv (imp (box A) (box B)) :=
  mp (axDist _ _) (nec h)

lemma four (a : ModalFormula) : GLProv (imp (box a) (box (box a))) := by
  let c := imp (imp a (imp (box a) bot)) bot
  have p : GLProv (imp c a) := by
    apply closeDer
    apply ded
    apply Der.app (.base (axDN a))
    apply ded
    apply Der.app (A := imp a (imp (box a) bot)) (.hyp (by simp [c]))
    apply ded
    apply ded
    exact .app (.hyp (A := imp a bot) (by simp)) (.hyp (by simp))
  have q : GLProv (imp c (box a)) := by
    apply closeDer
    apply ded
    apply Der.app (.base (axDN (box a)))
    apply ded
    apply Der.app (A := imp a (imp (box a) bot)) (.hyp (by simp [c]))
    apply ded
    exact .hyp (by simp)
  have r : GLProv (imp a (imp (box c) c)) := by
    apply closeDer
    apply ded
    apply ded
    unfold c
    apply ded
    exact .app (.app (.hyp (A := imp a (imp (box a) bot)) (by simp)) (.hyp (by simp)))
      (.app (.base (liftBox p)) (.hyp (by simp [c])))
  exact closeDer (ded (.app (.base (liftBox q))
    (.app (.base (axLob c)) (.app (.base (liftBox r)) (.hyp (by simp))))))

lemma lob (S : ProvabilityStructure) (a : S.Form) :
    S.Prv (S.imp (S.box (S.imp (S.box a) a)) (S.box a)) := by
  have comp {x y z : S.Form} (f : S.Prv (S.imp x y)) (g : S.Prv (S.imp y z)) :
      S.Prv (S.imp x z) :=
    S.mp (S.mp (S.axS _ _ _) (S.mp (S.axK _ _) g)) f
  have liftP {x y : S.Form} (f : S.Prv (S.imp x y)) :
      S.Prv (S.imp (S.box x) (S.box y)) := S.mp (S.hbl2 _ _) (S.hbl1 f)
  obtain ⟨d, f, g⟩ := S.diag a
  have h := S.mp (S.mp (S.axS _ _ _) (comp (liftP f) (S.hbl2 _ _))) (S.hbl3 d)
  have t := comp (S.axK (S.imp (S.box a) a) (S.box d)) (S.axS _ _ _)
  have u := S.mp (S.mp (S.axS _ _ _) t) (S.mp (S.axK _ _) h)
  exact comp (liftP (comp u g)) h

lemma arithmetic (S : ProvabilityStructure) (v : Nat → S.Form) (a : ModalFormula)
    (h : GLProv a) : S.Prv (realize S v a) := by
  induction h with
  | axK _ _ => exact S.axK _ _
  | axS _ _ _ => exact S.axS _ _ _
  | axDN _ => exact S.axDN _
  | axDist _ _ => exact S.hbl2 _ _
  | axLob _ => exact lob S _
  | mp _ _ f x => exact S.mp f x
  | nec _ f => exact S.hbl1 f

lemma allSpec (n : Nat) (p : Fin n → Bool) : allFin n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero => simp [allFin]
  | succ n ih =>
    rw [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, g⟩ i
      by_cases e : i.val = n
      · exact (show i = ⟨n, by omega⟩ from Fin.ext e) ▸ h
      · exact g ⟨i.val, by omega⟩
    · exact fun h => ⟨h _, fun _ => h _⟩

lemma boolImp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

lemma frames (n : Nat) (R : Fin n → Fin n → Bool)
    (ir : ∀ i, R i i = false)
    (tr : ∀ i j k, R i j = true → R j k = true → R i k = true)
    (v : Nat → Fin n → Bool) (a : ModalFormula) (h : GLProv a) :
    ∀ w, evalModal n R v w a = true := by
  let r := fun i j => R j i = true
  have : IsTrans _ r := ⟨fun i j k h₁ h₂ => tr k j i h₂ h₁⟩
  have : Std.Irrefl r := ⟨fun i => by simp [r, ir]⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  induction h with
  | axK _ _ => simp only [evalModal, boolImp]; tauto
  | axS _ _ _ => simp only [evalModal, boolImp]; grind
  | axDN _ => simp [evalModal]
  | axDist _ _ =>
    simp only [evalModal, allSpec, boolImp]
    exact fun _ f g u hu => f u hu (g u hu)
  | axLob b =>
    simp only [evalModal, allSpec, boolImp]
    intro w f u
    induction u using wf.induction with
    | h u ih => exact fun hu => f u hu fun t ht => ih t ht (tr _ _ _ hu ht)
  | mp _ _ f g =>
    simp only [evalModal, boolImp] at f
    exact fun w => f w (g w)
  | nec _ f =>
    simp only [evalModal, allSpec, boolImp]
    exact fun _ u _ => f u

def diagonal (a : Nat → Prop) (n : Nat) : Prop :=
  (∀ m, m < n → diagonal a m) → a n
termination_by n

def model : ProvabilityStructure where
  Form := Nat → Prop
  bot := fun _ => False
  imp := fun a b n => a n → b n
  box := fun a n => ∀ m, m < n → a m
  Prv := fun a => ∀ n, a n
  axK := fun _ _ _ h _ => h
  axS := fun _ _ _ _ f g x => f x (g x)
  axDN := fun _ _ => Classical.byContradiction
  mp := fun f x n => f n (x n)
  hbl1 := fun f _ m _ => f m
  hbl2 := fun _ _ _ f g m h => f m h (g m h)
  hbl3 := fun _ _ f _ h k g => f k (lt_trans g h)
  diag := by
    intro a
    refine ⟨diagonal a, ?_, ?_⟩
    · intro n h
      rw [diagonal] at h
      exact h
    · intro n h
      rw [diagonal]
      exact h

lemma fails (k : Nat) : ¬ (iterBoxS model k model.bot : Nat → Prop) k := by
  induction k with
  | zero => exact id
  | succ k ih => exact fun h => ih (h k (Nat.lt_succ_self k))

lemma noChain (n : Nat) (R : Fin n → Fin n → Bool)
    (h : ∀ (V : Nat → Fin n → Bool) (w : Fin n),
      evalModal n R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) = true) :
    ¬ ∃ f : Nat → Fin n, ∀ t, R (f t) (f (t+1)) = true := by
  classical
  rintro ⟨f, hf⟩
  specialize h (fun _ i => decide (i ∉ Set.range f)) (f 0)
  simp only [evalModal, allSpec, boolImp, decide_eq_true_eq] at h
  refine h ?_ (f 1) (hf 0) ⟨1, rfl⟩
  rintro u _ g ⟨t, rfl⟩
  exact g _ (hf t) ⟨t+1, rfl⟩

end OMA.Aux_mo_364961

open OMA.S_mo_364961 OMA.Aux_mo_364961 ModalFormula GLProv in
theorem OMA.solution : type_of% @OMA.S_mo_364961.main := by
  refine ⟨⟨four, fun a h => mp h (mp (axLob a) (nec h)), ?_⟩,
    ⟨frames, ?_⟩, arithmetic, ?_, model, fun k h => fails k (h k)⟩
  · unfold mNeg
    apply closeDer
    apply ded
    apply ded
    exact .app (.hyp (A := imp (box bot) bot) (by simp))
      (.app (.base (axLob bot)) (.hyp (by simp)))
  · intro n R h
    have g := noChain n R h
    refine ⟨fun i => ?_, g⟩
    cases e : R i i with
    | false => rfl
    | true => exact (g ⟨fun _ => i, fun _ => e⟩).elim
  · intro k h
    have p := arithmetic model (fun _ => model.bot) _ h
    have eq : realize model (fun _ => model.bot) (iterBox k bot) =
        iterBoxS model k model.bot := by
      clear p h
      induction k with
      | zero => rfl
      | succ k ih => rw [iterBox, realize, ih, iterBoxS]
    rw [eq] at p
    exact fails k (p k)
