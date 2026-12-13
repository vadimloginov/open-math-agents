import OMAStatements.S_mo_369606
import Mathlib

-- Problem: mo-369606
-- Upstream: https://mathoverflow.net/questions/369606
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_369606
namespace OMA.Aux_mo_369606
variable {m : ℕ} {P : FinPoset m}

lemma de {A B : DownSet P} (h : ∀ x, A.mem x = B.mem x) : A = B := by
  cases A
  cases B
  simp_all [funext_iff]

lemma pe {f g : PosetAut P} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have i : f.invFun = g.invFun := funext fun x => by
    rw [← g.left_inv (f.invFun x), ← h, f.right_inv]
  have e := funext h
  cases f
  cases g
  simp_all

lemma lext {f g : LatticeAut P} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have i : f.invFun = g.invFun := funext fun x => by
    rw [← g.left_inv (f.invFun x), ← h, f.right_inv]
  have e := funext h
  cases f
  cases g
  simp_all

def sub (A B : DownSet P) := ∀ x, A.mem x = true → B.mem x = true

lemma se {A B : DownSet P} (h : sub A B) (k : sub B A) : A = B :=
  de fun x => Bool.eq_iff_iff.mpr ⟨h x, k x⟩

lemma sj (A B : DownSet P) : sub A B ↔ dsJoin A B = B := by
  constructor
  · intro h
    apply de
    intro x
    simp only [dsJoin]
    specialize h x
    cases ha : A.mem x <;> cases hb : B.mem x <;> simp_all
  · intro h x hx
    rw [← h]
    simp [dsJoin,hx]

lemma sp (p : Fin m) (A : DownSet P) : sub (principal P p) A ↔ A.mem p = true :=
  ⟨fun h => h p (P.le_refl p), fun h x hx => A.closed x p hx h⟩

lemma pi : Function.Injective (principal P) := by
  intro x y h
  apply P.le_antisymm
  · change (principal P y).mem x = true
    rw [← h]
    exact P.le_refl x
  · change (principal P x).mem y = true
    rw [h]
    exact P.le_refl y

def generate {k : ℕ} (P : FinPoset m) (e : Fin k → Fin m) (b : Fin k → Bool) : DownSet P :=
  ⟨fun x => decide (∃ i, b i = true ∧ P.le x (e i) = true), by
    simp only [decide_eq_true_eq]
    rintro x y h ⟨i,hi,hy⟩
    exact ⟨i,hi,P.le_trans _ _ _ h hy⟩⟩

lemma irr (I : DownSet P) : IsJoinIrred P I ↔ ∃ p, I = principal P p := by
  classical
  constructor
  · intro h
    let D (s : Finset (Fin m)) := generate P id (fun i => decide (i ∈ s))
    suffices ∀ s, I = D s → ∃ p, I = principal P p by
      apply this (Finset.univ.filter fun i => I.mem i = true)
      apply de
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [D, generate, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, id_eq]
      exact ⟨fun hx => ⟨x,hx,P.le_refl x⟩, by rintro ⟨y,hy,hxy⟩; exact I.closed x y hxy hy⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro e
      exact (h.1 (e.trans (de fun x => by simp [D, generate, dsBot]))).elim
    | @insert a s _ ih =>
      intro e
      have j : D (insert a s) = dsJoin (principal P a) (D s) := by
        apply de
        intro x
        apply Bool.eq_iff_iff.mpr
        simp [D, generate, dsJoin, principal, or_and_right, exists_or]
      exact (h.2 _ _ (e.trans j)).elim (fun ha => ⟨a,ha⟩) ih
  · rintro ⟨p,rfl⟩
    constructor
    · intro h
      have e := congrArg (fun A => A.mem p) h
      simp [principal,dsBot,P.le_refl] at e
    · intro A B h
      have e := congrArg (fun D => D.mem p) h
      simp [principal,dsJoin,P.le_refl] at e
      rcases e with ha | hb
      · left
        refine se ((sp p A).mpr ha) ?_
        rw [h]
        intro x hx
        simp [dsJoin,hx]
      · right
        refine se ((sp p B).mpr hb) ?_
        rw [h]
        intro x hx
        simp [dsJoin,hx]

def reverseL (f : LatticeAut P) : LatticeAut P :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv, by
    intro A B
    apply Function.LeftInverse.injective f.left_inv
    rw [f.right_inv,f.map_join,f.right_inv,f.right_inv], by
    intro A B
    apply Function.LeftInverse.injective f.left_inv
    rw [f.right_inv,f.map_meet,f.right_inv,f.right_inv]⟩

lemma ms (f : LatticeAut P) (A B : DownSet P) :
    sub (f.toFun A) (f.toFun B) ↔ sub A B := by
  rw [sj,sj,← f.map_join,(Function.LeftInverse.injective f.left_inv).eq_iff]

lemma maps (f : LatticeAut P) (p : Fin m) :
    ∃ q, f.toFun (principal P p) = principal P q := by
  apply (irr _).mp
  have h := (irr (principal P p)).mpr ⟨p,rfl⟩
  constructor
  · intro e
    have t : sub (principal P p) (dsBot P) := by
      rw [← ms f,e]
      intro x hx
      cases hx
    exact h.1 (se t (by intro x hx; cases hx))
  · intro A B he
    have t := congrArg (reverseL f).toFun he
    rw [(reverseL f).map_join] at t
    change f.invFun (f.toFun _) = dsJoin (f.invFun A) (f.invFun B) at t
    rw [f.left_inv] at t
    rcases h.2 _ _ t with ha | hb
    · left; rw [ha,f.right_inv]
    · right; rw [hb,f.right_inv]

def liftP (f : PosetAut P) : LatticeAut P :=
  ⟨fun A => ⟨fun x => A.mem (f.invFun x), fun x y h =>
    A.closed _ _ (by rw [← f.map_le,f.right_inv,f.right_inv]; exact h)⟩,
   fun A => ⟨fun x => A.mem (f.toFun x), fun x y h =>
    A.closed _ _ (by rw [f.map_le]; exact h)⟩,
   fun A => de fun x => congrArg A.mem (f.left_inv x),
   fun A => de fun x => congrArg A.mem (f.right_inv x),
   fun _ _ => rfl, fun _ _ => rfl⟩

lemma liftPrincipal (f : PosetAut P) (p : Fin m) :
    (liftP f).toFun (principal P p) = principal P (f.toFun p) := by
  apply de
  intro x
  change P.le (f.invFun x) p = P.le x (f.toFun p)
  rw [← f.map_le (f.invFun x),f.right_inv]

lemma bij (P : FinPoset m) : IsBijective (liftP (P := P)) := by
  constructor
  · intro f g h
    apply pe
    intro p
    apply pi (P := P)
    rw [← liftPrincipal,← liftPrincipal,h]
  · intro f
    choose a ha using maps f
    choose b hb using maps (reverseL f)
    change ∀ p, f.invFun (principal P p) = principal P (b p) at hb
    have l : ∀ x, b (a x) = x := by
      intro x
      apply pi (P := P)
      rw [← hb,← ha,f.left_inv]
    have r : ∀ x, a (b x) = x := by
      intro x
      apply pi (P := P)
      rw [← ha,← hb,f.right_inv]
    have t (x : Fin m) (A : DownSet P) : (f.toFun A).mem (a x) = A.mem x := by
      apply Bool.eq_iff_iff.mpr
      rw [← sp,← ha,ms,sp]
    refine ⟨⟨a,b,l,r,?_⟩,?_⟩
    · intro x y
      specialize t x (principal P y)
      rw [ha] at t
      exact t
    · apply lext
      intro A
      apply de
      intro x
      specialize t (b x) A
      rw [r] at t
      exact t.symm

lemma fixed (f : PosetAut P) (x : Fin m) (h : P.le x (f.toFun x) = true) :
    f.toFun x = x := by
  let S := {y // P.le y x = true}
  let u : S → S := fun y => ⟨f.invFun y, by
    rw [← f.map_le,f.right_inv]
    exact P.le_trans _ _ _ y.property h⟩
  have inj : Function.Injective u := fun a b e => Subtype.ext
    (Function.LeftInverse.injective f.right_inv (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨x,P.le_refl x⟩
  have e : f.invFun y = x := congrArg Subtype.val hy
  exact P.le_antisymm _ _ (by rw [← e,f.right_inv,e]; exact y.property) h

lemma embed {k : ℕ} (e : Fin k → Fin m) (h : OMA.S_mo_369606.IsAntichain P e) :
    ∃ i : (Fin k → Bool) → DownSet P, Function.Injective i := by
  have t (b : Fin k → Bool) (j : Fin k) : (generate P e b).mem (e j) = b j := by
    apply Bool.eq_iff_iff.mpr
    simp only [generate,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,he⟩
      rw [h.2 j i he]
      exact hi
    · exact fun hj => ⟨j,hj,P.le_refl _⟩
  refine ⟨generate P e, fun a b hab => funext fun j => ?_⟩
  rw [← t a j,hab,t]

def revP (f : PosetAut P) : PosetAut P :=
  ⟨f.invFun,f.toFun,f.right_inv,f.left_inv,by
    intro x y
    rw [← f.map_le (f.invFun x),f.right_inv,f.right_inv]⟩

variable {n : ℕ}
abbrev V (n : ℕ) := Fin (n+3) × Fin n

def rel (G : FinGroup n) (x y : V n) : Prop :=
  x = y ∨
  (x.1.val + 1 = y.1.val ∧ x.2 = y.2) ∨
  (x.1.val + 2 = y.1.val ∧ (x.2 = y.2 ∨
    ∃ i : Fin n, x.1.val = i.val ∧ G.mul x.2 i = y.2)) ∨
  x.1.val + 3 ≤ y.1.val

lemma rise {G : FinGroup n} {x y : V n} (h : rel G x y) (e : x ≠ y) :
    x.1.val < y.1.val := by
  unfold rel at h
  rcases h with he | h | h | h
  · exact (e he).elim
  all_goals omega

lemma transR {G : FinGroup n} {x y z : V n} (h : rel G x y) (k : rel G y z) :
    rel G x z := by
  by_cases a : x = y
  · exact a.symm ▸ k
  by_cases b : y = z
  · exact b ▸ h
  have u := rise h a
  have v := rise k b
  by_cases c : x.1.val + 3 ≤ z.1.val
  · exact Or.inr (Or.inr (Or.inr c))
  have adj {s t : V n} (w : rel G s t) (d : s.1.val + 1 = t.1.val) : s.2 = t.2 := by
    rcases w with rfl | w | w | w
    · rfl
    · exact w.2
    · omega
    · omega
  exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl
    ((adj h (by omega)).trans (adj k (by omega)))⟩))

lemma height {G : FinGroup n} (f : V n → V n) (inj : Function.Injective f)
    (hf : ∀ x y, rel G (f x) (f y) ↔ rel G x y) (x : V n) :
    x.1.val ≤ (f x).1.val := by
  obtain ⟨⟨i,hi⟩,a⟩ := x
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    let s : V n := (⟨i,by omega⟩,a)
    let t : V n := (⟨i+1,hi⟩,a)
    have h : rel G s t := Or.inr (Or.inl ⟨rfl,rfl⟩)
    have u := rise ((hf s t).mpr h) (inj.ne (by simp [s,t]))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) u)

lemma classify (G : FinGroup n) (f : V n ≃ V n)
    (hf : ∀ x y, rel G (f x) (f y) ↔ rel G x y) :
    ∃ g, ∀ x, f x = (x.1,G.mul g x.2) := by
  have level (x : V n) : (f x).1 = x.1 := by
    apply Fin.ext
    apply Nat.le_antisymm _ (height f f.injective hf x)
    have h := height f.symm f.symm.injective (G := G)
      (fun a b => by simpa using (hf (f.symm a) (f.symm b)).symm) (f x)
    simpa using h
  let u (a : Fin n) := (f (0,a)).2
  have same (i : Fin (n+3)) (a : Fin n) : (f (i,a)).2 = u a := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      let s : V n := (⟨i,by omega⟩,a)
      let t : V n := (⟨i+1,hi⟩,a)
      have h := (hf s t).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      have d : (f s).1.val + 1 = (f t).1.val := by rw [level,level]
      rcases h with h | h | h | h
      · rw [h] at d; omega
      · exact h.2.symm.trans (ih (by omega))
      · omega
      · omega
  have form (i : Fin (n+3)) (a : Fin n) : f (i,a) = (i,u a) :=
    Prod.ext (level _) (same i a)
  refine ⟨u G.one, ?_⟩
  rintro ⟨j,a⟩
  rw [form]
  change (j,u a) = (j,G.mul (u G.one) a)
  by_cases e : a = G.one
  · rw [e,G.mul_one]
  let i : Fin (n+3) := ⟨a.val,by omega⟩
  let k : Fin (n+3) := ⟨a.val+2,by omega⟩
  have h := (hf (i,G.one) (k,a)).mpr
    (Or.inr (Or.inr (Or.inl ⟨rfl,Or.inr ⟨a,rfl,G.one_mul a⟩⟩)))
  rw [form,form] at h
  have ne : u G.one ≠ u a := by
    intro he
    have eq : f (i,G.one) = f (i,a) := by rw [form,form,he]
    exact e (congrArg Prod.snd (f.injective eq)).symm
  simp only [rel,Prod.mk.injEq,ne,and_false,false_or,i,k] at h
  rcases h with ⟨_,b,hb,hb'⟩ | h
  · rw [← Fin.ext hb] at hb'
    rw [hb']
  · omega

def shift (G : FinGroup n) (g : Fin n) (x : V n) : V n := (x.1,G.mul g x.2)

lemma back (G : FinGroup n) (g : Fin n) (x : V n) :
    shift G (G.inv g) (shift G g x) = x := by
  simp [shift,← G.mul_assoc,G.inv_mul,G.one_mul]

lemma forth (G : FinGroup n) (g : Fin n) (x : V n) :
    shift G g (shift G (G.inv g) x) = x := by
  simp [shift,← G.mul_assoc,G.mul_inv,G.one_mul]

lemma preserve (G : FinGroup n) (g : Fin n) {x y : V n} (h : rel G x y) :
    rel G (shift G g x) (shift G g y) := by
  rcases h with rfl | ⟨d,e⟩ | ⟨d,e⟩ | d
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨d,congrArg (G.mul g) e⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨d,?_⟩))
    rcases e with e | ⟨i,hi,he⟩
    · exact Or.inl (congrArg (G.mul g) e)
    · exact Or.inr ⟨i,hi,(G.mul_assoc _ _ _).trans (congrArg (G.mul g) he)⟩
  · exact Or.inr (Or.inr (Or.inr d))

noncomputable def model (G : FinGroup n) (E : Fin m ≃ V n) : FinPoset m := by
  classical
  refine ⟨fun x y => decide (rel G (E x) (E y)), ?_, ?_, ?_⟩
  · exact fun _ => decide_eq_true (Or.inl rfl)
  · simp only [decide_eq_true_eq]
    intro x y h k
    apply E.injective
    by_contra he
    have := rise h he
    have := rise k (Ne.symm he)
    omega
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => transR

lemma modelRel (G : FinGroup n) (E : Fin m ≃ V n) (x y : Fin m) :
    (model G E).le x y = true ↔ rel G (E x) (E y) := by
  simp [model]

noncomputable def act (G : FinGroup n) (E : Fin m ≃ V n) (g : Fin n) :
    PosetAut (model G E) :=
  ⟨fun x => E.symm (shift G g (E x)),fun x => E.symm (shift G (G.inv g) (E x)),
   by intro x; simp [back], by intro x; simp [forth], by
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [modelRel,modelRel,E.apply_symm_apply,E.apply_symm_apply]
    exact ⟨fun h => by simpa only [back] using preserve G (G.inv g) h, preserve G g⟩⟩

lemma actBij (G : FinGroup n) (E : Fin m ≃ V n) : IsBijective (act G E) := by
  constructor
  · intro g h e
    have d := congrArg (fun f : PosetAut (model G E) =>
      (E (f.toFun (E.symm (0,G.one)))).2) e
    simpa [act,shift,G.mul_one] using d
  · intro f
    let F : V n ≃ V n :=
      ⟨fun x => E (f.toFun (E.symm x)),fun x => E (f.invFun (E.symm x)),
       by intro x; simp [f.left_inv],by intro x; simp [f.right_inv]⟩
    have hf (x y : V n) : rel G (F x) (F y) ↔ rel G x y := by
      have t := f.map_le (E.symm x) (E.symm y)
      have d := iff_of_eq (congrArg (fun b => b = true) t)
      simp only [modelRel,Equiv.apply_symm_apply] at d
      exact d
    obtain ⟨g,hg⟩ := classify G F hf
    refine ⟨g,pe fun x => ?_⟩
    have e := hg (E x)
    change E (f.toFun (E.symm (E x))) = shift G g (E x) at e
    rw [E.symm_apply_apply] at e
    change E.symm (shift G g (E x)) = _
    rw [← e,E.symm_apply_apply]

end OMA.Aux_mo_369606
open OMA.Aux_mo_369606

theorem OMA.solution : type_of% @OMA.S_mo_369606.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro m P A B C
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply de
      intro x
      simp only [dsJoin,dsMeet,dsBot,dsTop]
      cases A.mem x <;> cases B.mem x <;> cases C.mem x <;> rfl
  · intro m P
    exact ⟨irr, liftP, bij P, rfl, fun _ _ => rfl⟩
  · intro m P
    refine ⟨fixed,fun _ e => embed e,?_⟩
    intro n μ G φ hn _ faith orb
    choose a ha using fun g => (bij P).2 (φ g)
    have moved : ∃ p g, (a g).toFun p ≠ p := by
      by_contra! h
      have all (g : Fin n) : g = G.one := by
        apply faith
        rw [← ha,show a g = posetAutId P from pe (fun x => h x g)]
        rfl
      have t := (all ⟨0,by omega⟩).trans (all ⟨1,by omega⟩).symm
      exact absurd (congrArg Fin.val t) (by simp)
    obtain ⟨p,hp⟩ := moved
    obtain ⟨e,inj,he⟩ := orb a (fun g x => by rw [← ha,liftPrincipal]) p hp
    apply embed e
    refine ⟨inj,?_⟩
    intro i j h
    obtain ⟨g,hg⟩ := he i
    obtain ⟨k,hk⟩ := he j
    let f := posetAutComp (a k) (revP (a g))
    have d : f.toFun (e i) = e j := by
      rw [hg,hk]
      simp [f,posetAutComp,revP,(a g).left_inv]
    apply inj
    exact (fixed f (e i) (by rw [d]; exact h)).symm.trans d
  · intro n G _
    let E : Fin (n*n+3*n) ≃ V n := Fintype.equivOfCardEq (by
      simp [V,Nat.add_mul])
    refine ⟨model G E,fun g => liftP (act G E g),?_,?_,?_⟩
    · exact Function.Bijective.comp (show Function.Bijective liftP from bij (model G E))
        (show Function.Bijective (act G E) from actBij G E)
    · change liftP _ = liftP (posetAutId _)
      apply congrArg liftP
      apply pe
      intro x
      simp [act,shift,G.one_mul,posetAutId]
    · intro g h
      change liftP _ = liftP (posetAutComp (act G E g) (act G E h))
      apply congrArg liftP
      apply pe
      intro x
      simp [act,shift,G.mul_assoc,posetAutComp]
  · intro k
    refine ⟨⟨DownSet.mem,fun _ _ h => de (congrFun h),?_⟩,liftP,bij _⟩
    intro b
    refine ⟨⟨b,?_⟩,rfl⟩
    intro x y h
    rw [show x = y from of_decide_eq_true h]
    exact id
