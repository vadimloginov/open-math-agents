import OMAStatements.S_mo_426197
import Mathlib

-- Problem: mo-426197
-- Upstream: https://mathoverflow.net/questions/426197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_426197
namespace OMA.Aux_mo_426197

variable {I : Type}

def baseConn (C : Principal1BundleCtx I) (v : I) : Principal1Conn C :=
  ⟨C.mcForm v, C.mc_cocycle v⟩

def insertV {p : ℕ} (v : I) (s : Fin (p+1) → I) : Fin (p+2) → I :=
  Fin.cons v s

lemma dropFirst {p : ℕ} (v : I) (s : Fin (p+1) → I) :
    (fun j => insertV v s (face 0 j)) = s := by
  funext j
  have e : face 0 j = j.succ := by simp [face, Fin.succ]
  rw [e]
  simp [insertV]

lemma dropNext {p : ℕ} (v : I) (s : Fin (p+2) → I) (r : Fin (p+2)) :
    (fun j => insertV v s (face r.succ j)) =
      insertV v (fun j => s (face r j)) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    have e : face r.succ 0 = 0 := by simp [face]
    simp [e, insertV]
  | succ j =>
    have e : face r.succ j.succ = (face r j).succ := by
      unfold face
      split <;> split <;> apply Fin.ext <;> simp only [Fin.val_succ] at * <;> omega
    simp [e, insertV]

lemma primitive {A : AbGroup} {p : ℕ} (v : I) (c : CechCochain I A (p+1))
    (h : ∀ s, cechDelta A (p+1) c s = A.zero) (s : Fin (p+2) → I) :
    cechDelta A p (fun t => c (insertV v t)) s = c s := by
  have E := h (insertV v s)
  unfold cechDelta at E
  rw [altSum] at E
  simp only [show (⟨0, Nat.zero_lt_succ (p+2)⟩ : Fin (p+3)) = 0 from rfl,
    dropFirst, dropNext] at E
  let x := cechDelta A p (fun t => c (insertV v t)) s
  change A.add (c s) (A.neg x) = A.zero at E
  have F := congrArg (fun y => A.add y x) E
  rw [A.add_assoc, A.neg_add_cancel, A.add_zero, A.zero_add] at F
  exact F.symm

lemma negZero (A : AbGroup) : A.neg A.zero = A.zero := by
  simpa only [A.add_zero] using A.neg_add_cancel A.zero

lemma altZero (A : AbGroup) (n : ℕ) :
    altSum A (fun _ : Fin n => A.zero) = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [altSum, ih, negZero, A.zero_add]

def family (C : CechDeRhamCtx I) (m : ℕ)
    (a : CechCochain I (C.forms 1) m) (p k : ℕ)
    (h : p+k = m+1) (_ : 1 ≤ k) : CechCochain I (C.forms k) p := by
  by_cases e : k = 1
  · subst k
    have ep : p = m := by omega
    subst p
    exact a
  · exact fun _ => (C.forms k).zero

lemma familyClosed (C : CechDeRhamCtx I) (m : ℕ)
    (a : CechCochain I (C.forms 1) m)
    (ha : ∀ s, C.d 1 (a s) = (C.forms 2).zero)
    (p k : ℕ) (h : p+k = m+1) (hk : 1 ≤ k) (s : Fin (p+1) → I) :
    C.d k (family C m a p k h hk s) = (C.forms (k+1)).zero := by
  by_cases e : k = 1
  · subst k
    have ep : p = m := by omega
    subst p
    exact ha s
  · simp [family, e, C.d_zero]

lemma deligne (C : CechDeRhamCtx I) (m : ℕ)
    (t : CechCochain I (C.forms 1) (m+1))
    (ht : ∀ s, cechDelta (C.forms 1) (m+1) t s = (C.forms 1).zero)
    (hd : ∀ s, dCochain C 1 (m+1) t s = (C.forms 2).zero) :
    ∃ c : DeligneNConn C m t,
      (∀ s, cechDelta (C.forms (m+2)) 0 (deligneCurvature c) s = (C.forms (m+2)).zero) ∧
      (∀ s, dCochain C (m+2) 0 (deligneCurvature c) s = (C.forms (m+3)).zero) := by
  have ex : ∃ a : CechCochain I (C.forms 1) m,
      (∀ s, cechDelta (C.forms 1) m a s = t s) ∧
      ∀ s, C.d 1 (a s) = (C.forms 2).zero := by
    by_cases h : Nonempty I
    · obtain ⟨v⟩ := h
      exact ⟨fun s => t (insertV v s), primitive v t ht, fun s => hd (insertV v s)⟩
    · exact ⟨fun _ => (C.forms 1).zero, fun s => (h ⟨s 0⟩).elim, fun _ => C.d_zero 1⟩
  obtain ⟨a, ha, hz⟩ := ex
  let c : DeligneNConn C m t := {
    omega := family C m a
    top_law := ha
    step_law := by
      intro p k h1 h2 hk s
      unfold dCochain
      rw [familyClosed C m a hz]
      cases k with
      | zero => omega
      | succ k => exact altZero (C.forms (k+2)) (p+2)
  }
  have z (s) : deligneCurvature c s = (C.forms (m+2)).zero :=
    familyClosed C m a hz 0 (m+1) _ _ s
  exact ⟨c, by simp only [cechDelta, z, altZero, implies_true],
    by simp only [dCochain, z, C.d_zero, implies_true]⟩

lemma mapAlt {A B : AbGroup} (f : A.Carrier → B.Carrier)
    (hz : f A.zero = B.zero) (ha : ∀ x y, f (A.add x y) = B.add (f x) (f y))
    (hn : ∀ x, f (A.neg x) = B.neg (f x)) {n : ℕ} (g : Fin n → A.Carrier) :
    altSum B (fun i => f (g i)) = f (altSum A g) := by
  induction n with
  | zero => exact hz.symm
  | succ n ih => rw [altSum, altSum, ha, hn, ih (fun i => g i.succ)]

lemma deltaD (C : CechDeRhamCtx I) (k p : ℕ) (a : CechCochain I (C.forms k) p)
    (s : Fin (p+2) → I) :
    cechDelta (C.forms (k+1)) p (dCochain C k p a) s =
    C.d k (cechDelta (C.forms k) p a s) :=
  mapAlt (C.d k) (C.d_zero k) (C.d_add k) (C.d_neg k)
    (fun r => a (fun j => s (face r j)))

local instance (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
local instance (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
local instance (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩
instance (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma altAdd (A : AbGroup) {n : ℕ} (f g : Fin n → A.Carrier) :
    altSum A (fun i => A.add (f i) (g i)) = A.add (altSum A f) (altSum A g) := by
  induction n with
  | zero => exact (A.zero_add _).symm
  | succ n ih =>
    rw [altSum, ih (fun i => f i.succ) (fun i => g i.succ), altSum, altSum]
    change (_ + _) + -(_ + _ : A.Carrier) = (_ + -_ : A.Carrier) + (_ + -_)
    abel

lemma deltaAdd (A : AbGroup) (p : ℕ) (f g : CechCochain I A p) (s : Fin (p+2) → I) :
    cechDelta A p (fun t => A.add (f t) (g t)) s =
    A.add (cechDelta A p f s) (cechDelta A p g s) :=
  altAdd A (fun r => f (fun j => s (face r j))) (fun r => g (fun j => s (face r j)))

lemma deltaNeg (A : AbGroup) (p : ℕ) (f : CechCochain I A p) (s : Fin (p+2) → I) :
    cechDelta A p (fun t => A.neg (f t)) s = A.neg (cechDelta A p f s) :=
  mapAlt A.neg (negZero A) (by
    intro x y
    change -(x+y) = -x + -y
    abel) (fun _ => rfl) (fun r => f (fun j => s (face r j)))

lemma exactC {A : AbGroup} {p : ℕ} (c : CechCochain I A (p+1))
    (h : ∀ s, cechDelta A (p+1) c s = A.zero) :
    ∃ a : CechCochain I A p, ∀ s, cechDelta A p a s = c s := by
  by_cases e : Nonempty I
  · obtain ⟨v⟩ := e
    exact ⟨_, primitive v c h⟩
  · exact ⟨fun _ => A.zero, fun s => (e ⟨s 0⟩).elim⟩

lemma principal (C : Principal1BundleCtx I) : Nonempty (Principal1Conn C) := by
  by_cases e : Nonempty I
  · obtain ⟨v⟩ := e
    exact ⟨baseConn C v⟩
  · exact ⟨⟨fun _ => C.gAlg.zero, fun i => (e ⟨i⟩).elim⟩⟩

lemma stringExists (C : StringBundleCtx I) : Nonempty (String2Conn C) := by
  obtain ⟨A⟩ := principal C.base
  obtain ⟨a, ha⟩ := exactC (C.gerbeTheta A) (C.delta_theta A)
  let b : CechCochain I (C.cdr.forms 2) 1 :=
    fun s => (C.cdr.forms 2).sub (dCochain C.cdr 1 1 a s) (C.tr A s)
  have hb (s) : cechDelta (C.cdr.forms 2) 1 b s = (C.cdr.forms 2).zero := by
    unfold b AbGroup.sub
    rw [deltaAdd _ 1 (dCochain C.cdr 1 1 a) (fun t => (C.cdr.forms 2).neg (C.tr A t)), deltaNeg, deltaD, ha, ← C.d_theta]
    unfold dCochain
    rw [AbGroup.add_comm, AbGroup.neg_add_cancel]
  obtain ⟨B, hB⟩ := exactC b hb
  exact ⟨⟨A, a, B, ha, hB⟩⟩

lemma globalH (C : StringBundleCtx I) (S : String2Conn C) (s) :
    cechDelta (C.cdr.forms 3) 0 (stringCurvature S) s = (C.cdr.forms 3).zero := by
  unfold stringCurvature
  rw [deltaAdd, deltaD, S.curving_law, AbGroup.sub, C.cdr.d_add, C.cdr.d_neg,
    ← C.d_tr]
  unfold dCochain
  rw [C.cdr.dd_zero, AbGroup.zero_add, AbGroup.neg_add_cancel]

lemma obstruction (C : TwoPatch2Bundle) (ht : ∀ i b, C.tMap i b = (C.form2Patch i).zero)
    (hn : C.int1 C.theta1 ≠ 0) : ¬ Nonempty (TwoPatchFakeFlat2Conn C) := by
  rintro ⟨S⟩
  have z (i) : C.int2 i (C.d1 i (S.A i)) = 0 := by
    have e := S.fake_flat i
    rw [ht, AbGroup.add_zero] at e
    rw [e, C.int2_zero]
  have h := z true
  have g := z false
  rw [C.stokes_true] at h
  rw [C.stokes_false] at g
  apply hn
  rw [← S.gauge_law, C.int1_sub]
  omega

def integers : AbGroup :=
  ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, add_comm, neg_add_cancel⟩

def model : TwoPatch2Bundle where
  form1Patch := fun _ => integers
  form1Overlap := integers
  form2Patch := fun _ => integers
  form2Gerbe := fun _ => integers
  res1 := fun _ x => x
  d1 := fun _ x => x
  tMap := fun _ _ => (0 : ℤ)
  theta1 := (1 : ℤ)
  int2 := fun i (x : ℤ) => if i then -x else x
  int1 := fun x => x
  int2_zero := by
    intro i
    cases i
    · rfl
    · exact neg_zero
  int1_sub := fun x y => (sub_eq_add_neg (x : ℤ) y).symm
  stokes_false := fun _ => rfl
  stokes_true := fun _ => rfl

end OMA.Aux_mo_426197

open OMA.Aux_mo_426197

theorem OMA.solution : type_of% @OMA.S_mo_426197.main := by
  refine ⟨fun _ => principal, fun _ => deligne, ?_, obstruction, ?_⟩
  · intro I C
    obtain ⟨S⟩ := stringExists C
    refine ⟨S, globalH C S, ?_⟩
    intro s
    unfold dCochain stringCurvature
    rw [C.cdr.d_add]
    unfold dCochain
    rw [C.cdr.dd_zero, AbGroup.zero_add]
    exact C.d_cs S.conn1 s
  · have ht : ∀ i b, model.tMap i b = (model.form2Patch i).zero := fun _ _ => rfl
    have hn : model.int1 model.theta1 ≠ 0 := one_ne_zero
    refine ⟨model, ht, hn, ⟨?_⟩, obstruction model ht hn⟩
    exact ⟨fun i => if i then (1 : ℤ) else (0 : ℤ), fun _ => (0 : ℤ), by
      change (1 : ℤ) + -0 = 1
      norm_num⟩
