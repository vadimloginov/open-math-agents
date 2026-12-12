import OMAStatements.S_mo_421544
import Mathlib

-- Problem: mo-421544
-- Upstream: https://mathoverflow.net/questions/421544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_421544
namespace OMA.Aux_mo_421544

lemma turn (n : Nat) : cantorPair (n+1) 0 = cantorPair 0 n + 1 := by
  simp only [cantorPair, Nat.zero_add, Nat.add_zero]
  rw [show (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) by ring]
  omega

lemma step (m n : Nat) : cantorPair m (n+1) = cantorPair (m+1) n + 1 := by
  unfold cantorPair
  rw [show m + (n+1) = m+1+n by omega]
  omega

lemma leftInv (m n : Nat) : cantorUnpair (cantorPair m n) = (m,n) := by
  induction h : cantorPair m n using Nat.strong_induction_on generalizing m n with
  | h z ih =>
    subst z
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [turn, cantorUnpair, ih _ (by rw [turn]; omega) 0 m rfl]
    | succ n =>
      rw [step, cantorUnpair, ih _ (by rw [step]; omega) (m+1) n rfl]

lemma rightInv (z : Nat) : cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    obtain ⟨m,n,h⟩ : ∃ m n, cantorUnpair z = (m,n) := ⟨_,_,rfl⟩
    rw [h] at ih
    cases m with
    | zero => simpa [cantorUnpair, h, turn] using congrArg Nat.succ ih
    | succ m => simpa [cantorUnpair, h, step] using congrArg Nat.succ ih

lemma renameSat (M : Type) (E : M → M → Prop) (φ : SetFormula) (σ : Nat → Nat)
    (ρ : Nat → M) : Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ generalizing σ ρ with
  | mem | eq => rfl
  | neg _ ih => simp only [substVar, Sat, ih]
  | imp _ _ ih jh => simp only [substVar, Sat, ih, jh]
  | ex φ ih =>
    simp only [substVar, Sat]
    apply exists_congr
    intro a
    rw [ih]
    have h : (fun i => envCons a ρ (liftRenaming σ i)) =
        envCons a (fun i => ρ (σ i)) := by funext i; cases i <;> rfl
    rw [h]

def both (p q : SetFormula) : SetFormula := .neg (.imp p (.neg q))

lemma satBoth {M : Type} {E : M → M → Prop} (p q : SetFormula) (ρ : Nat → M) :
    Sat M E (both p q) ρ ↔ Sat M E p ρ ∧ Sat M E q ρ := by
  simp [both, Sat]

def diagonal (L : ConstructibleLevel) (t : SetFormula) : SetFormula :=
  .neg (.ex (.ex
    (both (substVar L.natPred (fun | 0 => 1 | i+1 => i+3))
      (both (substVar L.natPred (fun | 0 => 0 | i+1 => i+3))
        (both (substVar L.pairForm (fun | 0 => 1 | 1 => 0 | i+2 => i+2))
          (substVar t (fun | 0 => 1 | 1 => 0 | i+2 => i+2)))))))

lemma diagonalSat (L : ConstructibleLevel) (t : SetFormula) (n : Nat) :
    Sat L.M L.E (diagonal L t) (envCons (L.natEmb n) L.baseParams) ↔
    ¬ ∃ k e : Nat, cantorPair k e = n ∧
      Sat L.M L.E t (envCons (L.natEmb k) (envCons (L.natEmb e)
        (envCons (L.natEmb n) L.baseParams))) := by
  simp only [diagonal, Sat, satBoth, renameSat]
  apply not_congr
  have hn (a b : L.M) (j : Nat) :
      (fun i => envCons b (envCons a (envCons (L.natEmb n) L.baseParams))
        ((fun | 0 => j | i+1 => i+3) i)) =
      envCons (envCons b (envCons a (envCons (L.natEmb n) L.baseParams)) j)
        L.baseParams := by funext i; cases i <;> rfl
  have hs (a b : L.M) :
      (fun i => envCons b (envCons a (envCons (L.natEmb n) L.baseParams))
        ((fun | 0 => 1 | 1 => 0 | i+2 => i+2) i)) =
      envCons a (envCons b (envCons (L.natEmb n) L.baseParams)) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  simp only [hn, hs, L.natPred_spec]
  constructor
  · rintro ⟨a,b,⟨k,rfl⟩,⟨e,rfl⟩,hp,ht⟩
    exact ⟨k,e,(L.pairForm_spec k e n).mp hp,ht⟩
  · rintro ⟨k,e,hp,ht⟩
    exact ⟨L.natEmb k,L.natEmb e,⟨k,rfl⟩,⟨e,rfl⟩,(L.pairForm_spec k e n).mpr hp,ht⟩

end OMA.Aux_mo_421544
open OMA.Aux_mo_421544

theorem OMA.solution : type_of% @OMA.S_mo_421544.main := by
  refine ⟨⟨leftInv,rightInv⟩,renameSat,?_,?_,?_⟩
  · intro M E f φ p enum
    have d : IsDefinableReal M E f (fun n => Sat M E (diagFormula φ) (envCons (f n) p)) :=
      ⟨_,p,fun _ => Iff.rfl⟩
    have h : ∀ a : M, ¬ ∀ n : Nat, Sat M E (diagFormula φ) (envCons (f n) p) ↔
        realOfElem E f a n := by
      intro a ha
      obtain ⟨n,hn⟩ := enum a
      have hh := (ha n).trans (hn n)
      unfold diagFormula at hh
      rw [Sat, renameSat] at hh
      apply iff_not_self
      refine hh.symm.trans (not_congr ?_)
      apply Iff.of_eq
      apply congrArg (Sat M E φ)
      funext i
      match i with
      | 0 | 1 | _+2 => rfl
    refine ⟨d,h,fun gap => ?_⟩
    obtain ⟨a,ha⟩ := gap _ d
    exact h a ha
  · intro L gap x hx emb
    obtain ⟨t,ht⟩ := L.treeCoding x hx emb
    obtain ⟨a,ha⟩ := gap (fun n => Sat L.M L.E (diagonal L t)
      (envCons (L.natEmb n) L.baseParams)) ⟨_,_,fun _ => Iff.rfl⟩
    obtain ⟨e,he⟩ := ht a
    let k := emb.toFun (L.stageOf a)
    let n := cantorPair k e
    have h := (diagonalSat L t n).symm.trans ((ha n).trans (he n))
    have no := fun hp => h.mpr hp ⟨k,e,rfl,hp⟩
    apply no
    apply h.mp
    rintro ⟨i,j,hij,hp⟩
    have eq := congrArg cantorUnpair hij
    unfold n at eq
    rw [leftInv,leftInv,Prod.mk.injEq] at eq
    rw [eq.1,eq.2] at hp
    exact no hp
  · let E : Nat → Nat → Prop := fun z _ => (cantorUnpair z).1 < (cantorUnpair z).2
    let X := realOfElem E id 0
    have hr (m n : Nat) : relOfReal X m n ↔ m < n := by
      change (cantorUnpair (cantorPair m n)).1 < (cantorUnpair (cantorPair m n)).2 ↔ _
      rw [leftInv]
    have hf (m : Nat) : fieldOfReal X m := ⟨m+1,Or.inl ((hr _ _).mpr (by omega))⟩
    refine ⟨Nat,E,id,0,⟨?_,?_,?_,?_⟩,⟨⟨id,hf,fun a b => (hr a b).mpr⟩⟩,?_⟩
    · intro m
      rw [hr]
      exact lt_irrefl _
    · intro a b c
      rw [hr a b, hr b c, hr a c]
      exact lt_trans
    · intro a b _ _
      rw [hr a b, hr b a]
      exact lt_trichotomy _ _
    · have eq : relOfReal X = (fun a b : Nat => a < b) :=
        funext fun a => funext fun b => propext (hr a b)
      rw [eq]
      exact Nat.lt_wfRel.wf
    · intro gap
      obtain ⟨a,ha⟩ := gap (fun _ => True) ⟨.eq 0 0,id,fun _ => iff_of_true trivial rfl⟩
      exact Nat.lt_irrefl 0 ((ha 0).mp trivial)
