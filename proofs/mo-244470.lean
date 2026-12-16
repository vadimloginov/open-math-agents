import OMAStatements.S_mo_244470
import Mathlib

-- Problem: mo-244470
-- Upstream: https://mathoverflow.net/questions/244470
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_244470
namespace OMA.Aux_mo_244470

variable {A P Q : FinPos}

theorem extH {f g : PosetHom P Q} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem enumerate {T : Type} (s : List T) (hs : ∀ t, t ∈ s) :
    ∃ (n : Nat) (e : T → Fin n), Function.Injective e ∧ ∀ x, ∃ t, e t = x := by
  classical
  have clean : ∀ u : List T, ∃ v : List T, v.Nodup ∧ ∀ t, t ∈ u → t ∈ v := by
    intro u
    induction u with
    | nil => exact ⟨[], List.nodup_nil, fun _ h => h⟩
    | cons a u ih =>
      obtain ⟨v,hv,h⟩ := ih
      by_cases ha : a ∈ v
      · refine ⟨v,hv,?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ha
        · exact h t ht
      · refine ⟨a :: v,List.nodup_cons.mpr ⟨ha,hv⟩,?_⟩
        intro t ht
        exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (h t))
  obtain ⟨v,hv,h⟩ := clean s
  have ex := fun t => List.get_of_mem (h t (hs t))
  let e := fun t => (ex t).choose
  have he : ∀ t, v.get (e t) = t := fun t => (ex t).choose_spec
  refine ⟨_, e, fun a b hab => (he a).symm.trans ((congrArg v.get hab).trans (he b)), ?_⟩
  intro x
  refine ⟨v.get x, ?_⟩
  have aux : ∀ i j : Fin v.length, i.val < j.val → v.get i ≠ v.get j := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hv i.val j.val i.isLt j.isLt hij
  have hh := he (v.get x)
  rcases Nat.lt_trichotomy (e (v.get x)).val x.val with ht|ht|ht
  · exact (aux _ _ ht hh).elim
  · exact Fin.ext ht
  · exact (aux _ _ ht hh.symm).elim

theorem carriers (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    ∃ (n : Nat) (l : Fin P.card → Fin n) (r : Fin Q.card → Fin n),
      Function.Injective l ∧ Function.Injective r ∧
      (∀ a, l (i.toHom.toFun a) = r (j.toHom.toFun a)) ∧
      (∀ p q, l p = r q → ∃ a, i.toHom.toFun a = p ∧ j.toHom.toFun a = q) ∧
      ∀ x, (∃ p, l p = x) ∨ ∃ q, r q = x := by
  classical
  let T := Fin P.card ⊕ {q // ¬ ∃ a, j.toHom.toFun a = q}
  let f : Fin Q.card → Option T := fun q =>
    if h : ¬ ∃ a, j.toHom.toFun a = q then some (.inr ⟨q,h⟩) else none
  let s : List T := (List.finRange P.card).map Sum.inl ++ (List.finRange Q.card).filterMap f
  have hs : ∀ t, t ∈ s := by
    intro t
    apply List.mem_append.mpr
    cases t with
    | inl p => exact .inl (List.mem_map.mpr ⟨p,List.mem_finRange p,rfl⟩)
    | inr q => exact .inr (List.mem_filterMap.mpr ⟨q.val,List.mem_finRange _,dif_pos q.property⟩)
  obtain ⟨n,e,einj,esurj⟩ := enumerate s hs
  let l := fun p : Fin P.card => e (.inl p)
  let r := fun q : Fin Q.card => if h : ∃ a, j.toHom.toFun a = q then
    l (i.toHom.toFun h.choose) else e (.inr ⟨q,h⟩)
  have hl : Function.Injective l := fun _ _ h => Sum.inl.inj (einj h)
  have eq : ∀ a, l (i.toHom.toFun a) = r (j.toHom.toFun a) := by
    intro a
    have h : ∃ b, j.toHom.toFun b = j.toHom.toFun a := ⟨a,rfl⟩
    simp only [r, dif_pos h, j.injective _ _ h.choose_spec]
  have meet : ∀ p q, l p = r q → ∃ a, i.toHom.toFun a = p ∧ j.toHom.toFun a = q := by
    intro p q h
    unfold r at h
    split at h
    next t => exact ⟨_, hl h.symm, t.choose_spec⟩
    next => cases einj h
  refine ⟨_, l, r, hl, ?_, eq, meet, ?_⟩
  · intro x y h
    by_cases hx : ∃ a, j.toHom.toFun a = x
    · obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := meet _ _ ((eq a).trans h)
      rw [i.injective _ _ hb]
    by_cases hy : ∃ a, j.toHom.toFun a = y
    · obtain ⟨a,rfl⟩ := hy
      obtain ⟨b,_,hb⟩ := meet _ _ ((eq a).trans h.symm)
      exact (hx ⟨b,hb⟩).elim
    simp only [r, dif_neg hx, dif_neg hy] at h
    exact congrArg Subtype.val (Sum.inr.inj (einj h))
  · intro x
    obtain ⟨p|q,rfl⟩ := esurj x
    · exact .inl ⟨p,rfl⟩
    · exact .inr ⟨q.val, dif_neg q.property⟩

variable {n : Nat}

def below (P : FinPos) (l : Fin P.card → Fin n) (x y : Fin n) :=
  ∀ p, l p = y → ∃ t, l t = x ∧ P.le t p = true

theorem moveAcross (i : DownClosedEmb A P) (j : DownClosedEmb A Q)
    (l : Fin P.card → Fin n) (r : Fin Q.card → Fin n)
    (eq : ∀ a, l (i.toHom.toFun a) = r (j.toHom.toFun a))
    (meet : ∀ p q, l p = r q → ∃ a, i.toHom.toFun a = p ∧ j.toHom.toFun a = q)
    (p t : Fin P.card) (h : P.le p t = true) : below Q r (l p) (l t) := by
  intro q hq
  obtain ⟨a,rfl,rfl⟩ := meet _ _ hq.symm
  obtain ⟨b,rfl⟩ := i.downClosed _ _ h
  exact ⟨_, (eq b).symm, j.toHom.monotone _ _ (i.reflects _ _ h)⟩

theorem anti (l : Fin P.card → Fin n) (hl : Function.Injective l)
    {x y} (p) (hp : l p = x) (h : below P l x y) (k : below P l y x) : x = y := by
  obtain ⟨q,hq,hqp⟩ := k p hp
  obtain ⟨t,ht,htq⟩ := h q hq
  have := hl (ht.trans hp.symm)
  subst t
  exact hp.symm.trans ((congrArg l (P.le_antisymm _ _ htq hqp)).trans hq)

theorem chain (l : Fin P.card → Fin n) {x y z}
    (h : below P l x y) (k : below P l y z) : below P l x z := by
  intro p hp
  obtain ⟨q,hq,hqp⟩ := k p hp
  obtain ⟨t,ht,htq⟩ := h q hq
  exact ⟨_,ht,P.le_trans _ _ _ htq hqp⟩

def leg {R : FinPos} (l : Fin P.card → Fin R.card) (hl : Function.Injective l)
    (mono : ∀ p t, P.le p t = true → R.le (l p) (l t) = true)
    (back : ∀ x y, R.le x y = true → below P l x y) : DownClosedEmb P R where
  toHom := ⟨l,mono⟩
  injective := fun _ _ h => hl h
  reflects := by
    intro p t h
    obtain ⟨a,ha,hat⟩ := back _ _ h t rfl
    exact hl ha ▸ hat
  downClosed := by
    intro p x h
    obtain ⟨a,ha,_⟩ := back _ _ h p rfl
    exact ⟨a,ha⟩

theorem glue : ∀ (A P Q : FinPos) (i : DownClosedEmb A P) (j : DownClosedEmb A Q),
        ∃ (R : FinPos) (inl : DownClosedEmb P R) (inr : DownClosedEmb Q R),
          IsPushout (C := FinPosCat) i.toHom j.toHom inl.toHom inr.toHom ∧
          ∀ (p : Fin P.card) (q : Fin Q.card),
            (∀ a : Fin A.card, i.toHom.toFun a ≠ p) →
            (∀ a : Fin A.card, j.toHom.toFun a ≠ q) →
            R.le (inl.toHom.toFun p) (inr.toHom.toFun q) = false ∧
            R.le (inr.toHom.toFun q) (inl.toHom.toFun p) = false := by
  classical
  intro A P Q i j
  obtain ⟨n,l,r,hl,hr,eq,meet,cover⟩ := carriers i j
  let R : FinPos := {
    card := n
    le := fun x y => decide (below P l x y ∧ below Q r x y)
    le_refl := fun _ => decide_eq_true
      ⟨fun p hp => ⟨p,hp,P.le_refl p⟩, fun q hq => ⟨q,hq,Q.le_refl q⟩⟩
    le_antisymm := by
      intro x y h k
      obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
      obtain ⟨k₁,k₂⟩ := of_decide_eq_true k
      rcases cover x with ⟨p,hp⟩|⟨q,hq⟩
      · exact anti l hl p hp h₁ k₁
      · exact anti r hr q hq h₂ k₂
    le_trans := by
      intro x y z h k
      obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
      obtain ⟨k₁,k₂⟩ := of_decide_eq_true k
      exact decide_eq_true ⟨chain l h₁ k₁, chain r h₂ k₂⟩ }
  have left : ∀ x y, R.le x y = true → below P l x y :=
    fun _ _ h => (of_decide_eq_true h).1
  have right : ∀ x y, R.le x y = true → below Q r x y :=
    fun _ _ h => (of_decide_eq_true h).2
  have ml : ∀ p t, P.le p t = true → R.le (l p) (l t) = true := by
    intro p t h
    refine decide_eq_true ⟨?_,moveAcross i j l r eq meet p t h⟩
    intro a ha
    exact ⟨p,rfl,(hl ha).symm ▸ h⟩
  have mr : ∀ q t, Q.le q t = true → R.le (r q) (r t) = true := by
    intro q t h
    refine decide_eq_true ⟨moveAcross j i r l (fun a => (eq a).symm) ?_ q t h,?_⟩
    · intro b a hab
      obtain ⟨c,hc,hd⟩ := meet a b hab.symm
      exact ⟨c,hd,hc⟩
    · intro a ha
      exact ⟨q,rfl,(hr ha).symm ▸ h⟩
  refine ⟨R,leg (R := R) l hl ml left,leg (R := R) r hr mr right,
    ⟨extH (P := A) (Q := R) eq,?_⟩,?_⟩
  · intro Z u v huv
    change FinPos at Z
    change PosetHom P Z at u
    change PosetHom Q Z at v
    have agree : ∀ a, u.toFun (i.toHom.toFun a) = v.toFun (j.toHom.toFun a) :=
      fun a => congrArg (fun f : PosetHom A Z => f.toFun a) huv
    have ex : ∀ x : Fin n, ∃ z : Fin Z.card,
        (∀ p, l p = x → z = u.toFun p) ∧ (∀ q, r q = x → z = v.toFun q) := by
      intro x
      rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
      · refine ⟨u.toFun p,fun t ht => congrArg u.toFun (hl ht).symm,?_⟩
        intro q hq
        obtain ⟨a,rfl,rfl⟩ := meet _ _ hq.symm
        exact agree a
      · refine ⟨v.toFun q,?_,fun t ht => congrArg v.toFun (hr ht).symm⟩
        intro p hp
        obtain ⟨a,rfl,rfl⟩ := meet _ _ hp
        exact (agree a).symm
    let w := fun x => (ex x).choose
    have wl : ∀ p, w (l p) = u.toFun p := fun p => (ex _).choose_spec.1 p rfl
    have wr : ∀ q, w (r q) = v.toFun q := fun q => (ex _).choose_spec.2 q rfl
    have wm : ∀ x y, R.le x y = true → Z.le (w x) (w y) = true := by
      intro x y h
      rcases cover y with ⟨p,rfl⟩|⟨q,rfl⟩
      · obtain ⟨a,rfl,ha⟩ := left _ _ h p rfl
        rw [wl,wl]
        exact u.monotone _ _ ha
      · obtain ⟨a,rfl,ha⟩ := right _ _ h q rfl
        rw [wr,wr]
        exact v.monotone _ _ ha
    refine ⟨(⟨w,wm⟩ : PosetHom R Z),extH wl,extH wr,?_⟩
    intro g gu gv
    apply extH (P := R) (Q := Z)
    intro x
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
    · exact (congrArg (fun f : PosetHom P Z => f.toFun p) gu).trans (wl p).symm
    · exact (congrArg (fun f : PosetHom Q Z => f.toFun q) gv).trans (wr q).symm
  · intro p q hp hq
    constructor
    · apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨t,ht,_⟩ := right _ _ h q rfl
      obtain ⟨a,ha,_⟩ := meet p t ht.symm
      exact hp a ha
    · apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨t,ht,_⟩ := left _ _ h p rfl
      obtain ⟨a,_,ha⟩ := meet t q ht
      exact hq a ha

theorem faithful : IsFaithful globeToFinPos := by
  change ∀ {m n : Nat} (f g : GlobeHom m n), globeMapFin f = globeMapFin g → f = g
  intro m n f g h
  cases f with
  | id => cases g with
    | id => rfl
    | face bad _ => exact (Nat.lt_irrefl _ bad).elim
  | face hf s =>
    cases g with
    | id => exact (Nat.lt_irrefl _ hf).elim
    | face hg t =>
      let x : Fin (globePoset m).card := ⟨2*m,Nat.lt_succ_self _⟩
      have e := congrArg (fun u : PosetHom (globePoset m) (globePoset n) =>
        (u.toFun x).val) h
      cases s <;> cases t <;> first | rfl | simp [globeMapFin,x] at e

theorem noMin (p : Fin baasTriadPoset.card)
    (h : ∀ q, baasTriadPoset.le p q = true) : False := by
  have a : p.val = 0 ∨ 0 = (3 : Nat) := of_decide_eq_true (h ⟨0,by decide⟩)
  have b : p.val = 1 ∨ 1 = (3 : Nat) := of_decide_eq_true (h ⟨1,by decide⟩)
  omega

theorem minObstruction (p : Fin P.card) (h : ∀ q, P.le p q = true) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset P := by
  rintro ⟨f,g,hgf,_⟩
  change PosetHom baasTriadPoset P at f
  change PosetHom P baasTriadPoset at g
  apply noMin (g.toFun p)
  intro q
  have eq : g.toFun (f.toFun q) = q :=
    congrArg (fun u : PosetHom baasTriadPoset baasTriadPoset => u.toFun q) hgf
  have hh := g.monotone _ _ (h (f.toFun q))
  rw [eq] at hh
  exact hh

theorem globeObstruction (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (globePoset n) := by
  rintro ⟨f,g,hgf,_⟩
  change PosetHom baasTriadPoset (globePoset n) at f
  change PosetHom (globePoset n) baasTriadPoset at g
  have eq : ∀ q, g.toFun (f.toFun q) = q :=
    fun q => congrArg (fun u : PosetHom baasTriadPoset baasTriadPoset => u.toFun q) hgf
  have aux (a b : Fin baasTriadPoset.card) (h : baasTriadPoset.le a b = false) :
      ¬ ((f.toFun a).val = (f.toFun b).val ∨ (f.toFun a).val / 2 < (f.toFun b).val / 2) := by
    intro ht
    have hh := g.monotone (f.toFun a) (f.toFun b) (decide_eq_true ht)
    rw [eq,eq,h] at hh
    contradiction
  let a : Fin baasTriadPoset.card := ⟨0,by decide⟩
  let b : Fin baasTriadPoset.card := ⟨1,by decide⟩
  let c : Fin baasTriadPoset.card := ⟨2,by decide⟩
  have ab := aux a b (by rfl)
  have ba := aux b a (by rfl)
  have ac := aux a c (by rfl)
  have ca := aux c a (by rfl)
  have bc := aux b c (by rfl)
  omega

end OMA.Aux_mo_244470

open OMA.Aux_mo_244470

theorem OMA.solution : type_of% @OMA.S_mo_244470.main := by
  refine ⟨⟨⟨fun h => ⟨h,rfl⟩,fun _ _ h => h⟩,faithful,
    ⟨fun h => ⟨h,rfl⟩,fun _ _ h => h⟩,⟨fun h => ⟨h,rfl⟩,fun _ _ h => h⟩⟩,
    ⟨glue,?_⟩,⟨?_,?_⟩,?_,globeObstruction,?_⟩
  · let D : FinPos := {
      card := 2
      le := fun a b => decide (a = b)
      le_refl := fun _ => decide_eq_true rfl
      le_antisymm := fun _ _ h _ => of_decide_eq_true h
      le_trans := fun _ _ _ h k => decide_eq_true
        (Eq.trans (of_decide_eq_true h) (of_decide_eq_true k)) }
    let rev : Fin 2 → Fin 2 := fun x => ⟨1-x.val,by omega⟩
    let i : PosetHom D (simplexPoset 1) := ⟨fun x => x,by
      intro x y h
      have : x = y := of_decide_eq_true h
      subst y
      exact (simplexPoset 1).le_refl _⟩
    let j : PosetHom D (simplexPoset 1) := ⟨rev,by
      intro x y h
      have : x = y := of_decide_eq_true h
      subst y
      exact (simplexPoset 1).le_refl _⟩
    refine ⟨D,_,_,i,j,fun _ _ h => h,?_,?_⟩
    · change ∀ a b : Fin 2, rev a = rev b → a = b
      intro a b h
      have e : 1-a.val = 1-b.val := congrArg Fin.val h
      omega
    · intro Z u v huv
      have e : ∀ a : Fin (simplexPoset 1).card, u.toFun a = v.toFun (rev a) :=
        fun a => congrArg (fun w : PosetHom D Z => w.toFun a) huv
      refine ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,Z.le_antisymm _ _ (u.monotone _ _ (by decide)) ?_⟩
      rw [e,e]
      exact v.monotone _ _ (by rfl)
  · intro P F
    refine ⟨fun α => α.app P (FinPosCat.id P),
      fun x => ⟨fun _ f => F.map f x,fun f g => F.map_comp g f x⟩,?_,F.map_id P⟩
    intro α
    have e : (fun (Q : FinPos) (f : PosetHom Q P) =>
        F.map f (α.app P (FinPosCat.id P))) = α.app := by
      funext Q f
      exact (α.nat f (FinPosCat.id P)).symm
    have extApp {B C : FinPosPresheaf} {s t : FinPosPShHom B C} (he : s.app = t.app) : s = t := by
      cases s; cases t; cases he; rfl
    exact extApp e
  · let H : BaasHyperstructure := {
      card := 4
      level := fun x => if x.val = 3 then 1 else 0
      inc := fun x y => decide (x.val ≠ 3 ∧ y.val = 3)
      inc_level := by decide }
    refine ⟨H,(⟨fun x => x,?_⟩ : PosetHom (incidencePoset H) baasTriadPoset),
      (⟨fun x => x,?_⟩ : PosetHom baasTriadPoset (incidencePoset H)),rfl,rfl⟩ <;>
      unfold H <;> dsimp only [incidencePoset, baasTriadPoset] <;> decide
  · intro n
    exact minObstruction (P := simplexPoset n) ⟨0,Nat.zero_lt_succ n⟩
      (fun x => decide_eq_true (Nat.zero_le x.val))
  · intro n
    have h : ∀ k b, bitLe k 0 b = true := by
      intro k
      induction k with
      | zero => intro b; rfl
      | succ k ih => intro b; simp [bitLe,ih]
    exact minObstruction (P := cubePoset n) ⟨0,Nat.pow_pos (by decide)⟩
      (fun q => h n q.val)
