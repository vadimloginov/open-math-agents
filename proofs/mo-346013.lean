import OMAStatements.S_mo_346013
import Mathlib

-- Problem: mo-346013
-- Upstream: https://mathoverflow.net/questions/346013
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_346013
open OMA.S_mo_346013 Formula Provable

lemma ded (Γ : Formula → Prop) (a b : Formula) (ha : ren shift1 a = a)
    (h : Provable (addAxiom Γ a) b) : Provable Γ (imp a b) := by
  have weaken : ∀ {c}, Provable Γ c → Provable Γ (imp a c) :=
    fun {c} hc => mp (k c a) hc
  induction h with
  | @ax a1 h =>
    rcases h with h | rfl
    · exact weaken (.ax h)
    · exact mp (mp (s _ (imp a1 a1) _) (k _ _)) (k _ _)
  | mp _ _ hi hj => exact mp (mp (s _ _ _) hi) hj
  | gen _ ih =>
    have u := mp (all_dist _ _) (gen ih)
    have v := all_vac (Γ := Γ) a
    rw [ha] at v
    exact mp (mp (s _ _ _) (weaken u)) v
  | k x y => exact weaken (.k x y)
  | s x y z => exact weaken (.s x y z)
  | dn x => exact weaken (.dn x)
  | all_inst x y => exact weaken (.all_inst x y)
  | all_dist x y => exact weaken (.all_dist x y)
  | all_vac x => exact weaken (.all_vac x)
  | eq_refl x => exact weaken (.eq_refl x)
  | eq_symm x y => exact weaken (.eq_symm x y)
  | eq_trans x y z => exact weaken (.eq_trans x y z)
  | eq_mem_left x y z => exact weaken (.eq_mem_left x y z)
  | eq_mem_right x y z => exact weaken (.eq_mem_right x y z)

lemma red (Γ : Formula → Prop) (a : Formula) (ha : ren shift1 a = a)
    (h : ¬ IsConsistent (addAxiom Γ (neg a))) : Provable Γ a :=
  mp (dn a) (ded Γ (neg a) bot (by simp [neg, ren, ha]) (Classical.byContradiction h))

lemma liftEnv {X : Type} (ρ : Nat → X) (f : Nat → Nat) (x : X) :
    (fun n => consEnv ρ x (liftRen f n)) = consEnv (fun n => ρ (f n)) x := by
  funext n
  cases n <;> rfl

lemma substEnv {X : Type} (ρ : Nat → X) (k : Nat) :
    (fun n => ρ (inst0 k n)) = consEnv ρ (ρ k) := by
  funext n
  cases n <;> rfl

lemma mapEnv {X Y : Type} (e : X → Y) (ρ : Nat → X) (x : X) :
    (fun n => e (consEnv ρ x n)) = consEnv (fun n => e (ρ n)) (e x) := by
  funext n
  cases n <;> rfl

lemma satRen (M : SetStruct) (a : Formula) (ρ : Nat → M.Dom) (f : Nat → Nat) :
    Sat M ρ (ren f a) ↔ Sat M (fun n => ρ (f n)) a := by
  induction a generalizing ρ f <;> simp_all only [ren, Sat, liftEnv]

lemma sound (Γ : Formula → Prop) (a : Formula) (h : Provable Γ a)
    (M : SetStruct) (hm : Models M Γ) (ρ : Nat → M.Dom) : Sat M ρ a := by
  induction h generalizing ρ with
  | ax h => exact hm _ h ρ
  | all_inst a k =>
    simp only [Sat, satRen, substEnv]
    exact fun h => h _
  | all_vac a =>
    simp only [Sat, satRen]
    exact fun h _ => h
  | mp _ _ i j => exact (show Sat M ρ _ → Sat M ρ _ from i ρ) (j ρ)
  | gen _ i => exact fun _ => i _
  | _ => simp only [neg, Sat] <;> grind

variable {P : Poset} (I : ForcingInterp P)

lemma fr (a : Formula) (p : P.Cond) (ρ : Nat → I.Dom) (f : Nat → Nat) :
    Forces I p ρ (ren f a) ↔ Forces I p (fun n => ρ (f n)) a := by
  induction a generalizing ρ f p <;> simp_all only [ren, Forces, liftEnv]

lemma mono (a : Formula) (p q : P.Cond) (ρ : Nat → I.Dom)
    (l : P.le q p) (h : Forces I p ρ a) : Forces I q ρ a := by
  induction a generalizing p q ρ with
  | all a ih => exact fun _ => ih _ _ _ l (h _)
  | bot => exact h
  | _ => exact fun r u => h r (P.le_trans _ _ _ u l)

lemma stable (a : Formula) (p : P.Cond) (ρ : Nat → I.Dom)
    (h : regClose P (fun r => Forces I r ρ a) p) : Forces I p ρ a := by
  induction a generalizing p ρ with
  | bot => exact h p (P.le_refl _) (fun _ _ b => b)
  | all a ih =>
    intro x
    exact ih _ _ fun q l no => h q l fun r u hr => no r u (hr x)
  | imp a b _ ih =>
    intro q l ha
    apply ih
    intro r u no
    exact h r (P.le_trans _ _ _ u l) fun t v ht =>
      no t v (ht t (P.le_refl _) (mono I a q t ρ (P.le_trans _ _ _ v u) ha))
  | _ => exact fun q l no => h q l fun r u hr =>
            hr r (P.le_refl _) fun t v => no t (P.le_trans _ _ _ v u)

lemma double (a : Formula) (p : P.Cond) (ρ : Nat → I.Dom) :
    Forces I p ρ (neg (neg a)) ↔ Forces I p ρ a :=
  ⟨stable I a p ρ, fun h q l no => no q (P.le_refl _) (mono I a p q ρ l h)⟩

lemma combine {A B C : P.Cond → Prop}
    (m : ∀ {p q}, P.le q p → A p → A q)
    (f : ∀ {p}, A p → B p → C p) {p q : P.Cond}
    (l : P.le q p) (a : regClose P A p) (b : regClose P B q) : regClose P C q :=
  fun r u no => a r (P.le_trans _ _ _ u l) fun t v at' =>
    b t (P.le_trans _ _ _ v u) fun s w bs =>
      no s (P.le_trans _ _ _ w v) (f (m w at') bs)

lemma fsound (Γ : Formula → Prop) (a : Formula) (h : Provable Γ a)
    (hm : ForcesTheory I Γ) (p : P.Cond) (ρ : Nat → I.Dom) : Forces I p ρ a := by
  induction h generalizing p ρ with
  | ax h => exact hm _ h p ρ
  | k a b => exact fun q _ ha r l => fun _ => mono I a q r ρ l ha
  | s a b c =>
    exact fun q _ f r l g t u ha =>
      f t (P.le_trans _ _ _ u l) ha t (P.le_refl _) (g t u ha)
  | dn a => exact fun q _ => (double I a q ρ).mp
  | all_inst a k =>
    simp only [Forces, fr, substEnv]
    exact fun _ _ h => h _
  | all_vac a =>
    simp only [Forces, fr]
    exact fun _ _ h _ => h
  | all_dist a b => exact fun _ _ h r l g x => h x r l (g x)
  | gen _ i => exact fun _ => i _ _
  | mp _ _ i j => exact i p ρ p (P.le_refl _) (j p ρ)
  | eq_refl i => exact fun q _ no => no q (P.le_refl _) (I.eq_refl _ _)
  | eq_symm i j => exact fun _ _ h r l no => h r l fun t u ht => no t u (I.eq_symm ht)
  | eq_trans i j k =>
    simp only [Forces]
    exact fun _ _ h _ l g => combine (fun u => I.eq_mono u)
      (fun a b => I.eq_trans a b) l h g
  | eq_mem_left i j k =>
    simp only [Forces]
    exact fun _ _ h _ l g => combine (fun u => I.eq_mono u)
      (fun a b => I.eq_mem_left a b) l h g
  | eq_mem_right i j k =>
    simp only [Forces]
    exact fun _ _ h _ l g => combine (fun u => I.eq_mono u)
      (fun a b => I.eq_mem_right a b) l h g

lemma delta {M N : SetStruct} (e : TransitiveEmb M N) (a : Formula)
    (h : IsDelta0 a) (ρ : Nat → M.Dom) :
    Sat M ρ a ↔ Sat N (fun n => e.toFun (ρ n)) a := by
  induction h generalizing ρ with
  | mem i j => exact e.mem_iff _ _
  | eq i j => exact ⟨congrArg e.toFun, e.inj _ _⟩
  | bot => rfl
  | imp _ _ i j => exact imp_congr (i _) (j _)
  | ball k _ ih =>
    simp only [Sat, consEnv]
    constructor
    · intro y x hx
      obtain ⟨z, rfl⟩ := e.downward _ _ hx
      have u := (ih (consEnv ρ z)).mp (y z ((e.mem_iff _ _).mpr hx))
      rwa [mapEnv] at u
    · intro y x hx
      apply (ih _).mpr
      rw [mapEnv]
      exact y _ ((e.mem_iff _ _).mp hx)

lemma iso {M N : SetStruct} (e : SetModelPreserving M N) (a : Formula)
    (ρ : Nat → M.Dom) : Sat M ρ a ↔ Sat N (fun n => e.toFun (ρ n)) a := by
  induction a generalizing ρ with
  | mem i j => exact e.mem_iff _ _
  | eq i j => exact ⟨congrArg e.toFun, fun h => Function.LeftInverse.injective e.left_inv h⟩
  | bot => rfl
  | imp _ _ i j => exact imp_congr (i _) (j _)
  | all a ih =>
    simp only [Sat, ih, mapEnv]
    constructor
    · intro h y
      have u := h (e.invFun y)
      rwa [e.right_inv] at u
    · exact fun h x => h (e.toFun x)

lemma extend {X : Type} (p : ColCond X) (n : Nat) (x : X)
    (h : ∀ y, (n,y) ∉ p.val) :
    ∃ q : ColCond X, (colPoset X).le q p ∧ (n,x) ∈ q.val := by
  refine ⟨⟨(n,x) :: p.val, ?_⟩, fun _ u => List.mem_cons_of_mem _ u, List.mem_cons_self⟩
  intro i y z hy hz
  simp only [List.mem_cons, Prod.mk.injEq] at hy hz
  have f := p.func i y z
  grind

lemma ran (X : Type) (x : X) : IsDense (colPoset X) (colRanDense X x) := by
  intro p
  let s := (p.val.map Prod.fst).toFinset
  obtain ⟨q,l,h⟩ := extend p (s.sup id + 1) x (by
    intro y hy
    have u : s.sup id + 1 ∈ s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hy, rfl⟩)
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) u))
  exact ⟨q,l,_,h⟩

lemma dom (X : Type) (hx : Nonempty X) (n : Nat) :
    IsDense (colPoset X) (colDomDense X n) := by
  intro p
  by_cases h : ∃ y : X, (n,y) ∈ p.val
  · exact ⟨p, (colPoset X).le_refl _, h⟩
  obtain ⟨x⟩ := hx
  obtain ⟨q,l,u⟩ := extend p n x (fun y hy => h ⟨y,hy⟩)
  exact ⟨q,l,x,u⟩

lemma refute (Γ : Formula → Prop) (a : Formula) {Q : Poset} (J : ForcingInterp Q)
    (h : Provable Γ a) (hm : ForcesTheory J Γ)
    (no : ∀ p ρ, Forces J p ρ (neg a)) : False :=
  no Q.top (fun _ => J.base) Q.top (Q.le_refl _) (fsound J Γ a h hm _ _)

def emb : TransitiveEmb bool2Struct fin3Struct where
  toFun := fun (b : Bool) => (if b then 1 else 0 : Fin 3)
  inj := by unfold bool2Struct fin3Struct; decide
  mem_iff := by unfold bool2Struct fin3Struct; decide
  downward := by unfold bool2Struct fin3Struct; decide

def trivialInterp : ForcingInterp (colPoset Bool) where
  Dom := Unit
  base := ()
  atomEq := fun _ _ _ => True
  atomMem := fun _ _ _ => False
  eq_mono := fun _ h => h
  mem_mono := fun _ h => h
  eq_refl := fun _ _ => True.intro
  eq_symm := fun h => h
  eq_trans := fun h _ => h
  eq_mem_left := fun _ h => h
  eq_mem_right := fun _ h => h

end OMA.Aux_mo_346013

open OMA.S_mo_346013 OMA.Aux_mo_346013

theorem OMA.solution : type_of% @OMA.S_mo_346013.main := by
  refine ⟨⟨sound, ded, red⟩, ⟨@delta, @iso⟩, ⟨ran, dom, ?_⟩,
    ⟨@OMA.Aux_mo_346013.mono, @double, fun _ _ _ h => h, @fsound⟩,
    refute, ?_, ⟨emb⟩, ⟨trivialInterp⟩⟩
  · intro X G hg meet
    constructor
    · rintro n x y ⟨p,hp,u⟩ ⟨q,hq,v⟩
      obtain ⟨r,_,l,k⟩ := hg.compat p q hp hq
      exact r.func n x y (l _ u) (k _ v)
    · intro x
      obtain ⟨p,hp,n,u⟩ := meet x
      exact ⟨n,p,hp,u⟩
  · intro Γ a b ha hb reflect
    apply red Γ a ha
    intro hc
    obtain ⟨M,J,hm,no⟩ := reflect hc
    exact refute Γ b J hb hm no
