import OMAStatements.S_mo_219659
import Mathlib

-- Problem: mo-219659
-- Upstream: https://mathoverflow.net/questions/219659
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_219659
namespace OMA.Aux_mo_219659

variable {K P D : Type}

theorem swapIso (F : ForcingPoset P) (stem : P → List K) (data : P → D)
    (R : D → D → List K → Prop)
    (ord : ∀ x y, F.le x y ↔ ∃ s, stem x = stem y ++ s ∧ R (data x) (data y) s)
    (ext : ∀ x y, stem x = stem y → data x = data y → x = y)
    (p q : P) (hp : List K) (hq : List K) (t : List K)
    (build : List K → List K → P → P)
    (spec : ∀ a b x s, stem x = a ++ (t ++ s) →
      stem (build a b x) = b ++ (t ++ s) ∧ data (build a b x) = data x)
    (ep : stem p = hp ++ t) (eq : stem q = hq ++ t) (ed : data p = data q) :
    Nonempty (ConeIso F p q) := by
  let changeBase (u v : P) (a b : List K) (eu : stem u = a ++ t)
      (ev : stem v = b ++ t) (e : data u = data v)
      (x : {r // F.le r u}) : {r // F.le r v} :=
    ⟨build a b x.val, by
      obtain ⟨s, hs, hr⟩ := (ord _ _).mp x.property
      obtain ⟨hf, hd⟩ := spec a b x.val s (by rw [hs, eu, List.append_assoc])
      exact (ord _ _).mpr ⟨s, by rw [hf, ev, List.append_assoc], by rw [hd, ← e]; exact hr⟩⟩
  have info (u v : P) (a b : List K) (eu : stem u = a ++ t)
      (ev : stem v = b ++ t) (e : data u = data v)
      (x : {r // F.le r u}) :
      ∃ s, stem x.val = a ++ s ∧
        stem (changeBase u v a b eu ev e x).val = b ++ s ∧
        data (changeBase u v a b eu ev e x).val = data x.val := by
    obtain ⟨s, hs, _⟩ := (ord _ _).mp x.property
    have hh : stem x.val = a ++ (t ++ s) := by rw [hs, eu, List.append_assoc]
    exact ⟨_, hh, spec a b x.val s hh⟩
  have inv (u v : P) (a b : List K) (eu : stem u = a ++ t)
      (ev : stem v = b ++ t) (e : data u = data v)
      (x : {r // F.le r u}) :
      changeBase v u b a ev eu e.symm (changeBase u v a b eu ev e x) = x := by
    obtain ⟨s, hx, hy, dy⟩ := info u v a b eu ev e x
    obtain ⟨r, hy', hz, dz⟩ := info v u b a ev eu e.symm (changeBase u v a b eu ev e x)
    have er := List.append_cancel_left (hy.symm.trans hy')
    exact Subtype.ext (ext _ _ (by rw [hz, hx, er]) (dz.trans dy))
  refine ⟨⟨changeBase p q hp hq ep eq ed, changeBase q p hq hp eq ep ed.symm,
    inv p q hp hq ep eq ed, inv q p hq hp eq ep ed.symm, ?_⟩⟩
  intro x y
  obtain ⟨s, hx, hx', dx⟩ := info p q hp hq ep eq ed x
  obtain ⟨r, hy, hy', dy⟩ := info p q hp hq ep eq ed y
  simp only [ord, hx, hx', hy, hy', dx, dy, List.append_assoc, List.append_cancel_left_eq]

def standard (U : FilterOn K) : ForcingPoset (PrikryCond U) where
  le := prikryLe U
  le_refl p := ⟨[], by simp, by simp, fun _ h => h⟩
  le_trans := by
    rintro p q r ⟨s, hs, vs, ds⟩ ⟨t, ht, vt, dt⟩
    refine ⟨t ++ s, by rw [hs, ht, List.append_assoc], ?_, fun x h => dt x (ds x h)⟩
    intro x h
    exact (List.mem_append.mp h).elim (vt x) (fun hx => dt x (vs x hx))

theorem joinPath (f : List K → K → Prop) (s t : List K)
    (hs : ValidPath f s) (ht : ValidPath (fun u => f (s ++ u)) t) :
    ValidPath f (s ++ t) := by
  induction s generalizing f with
  | nil => exact ht
  | cons x s ih =>
    rw [ValidPath] at hs
    exact And.intro hs.1 (ih (fun u => f (x :: u)) hs.2 ht)

variable {U : K → FilterOn K} {A : K → K → Prop}

def variant (U : K → FilterOn K) (A : K → K → Prop) :
    ForcingPoset (VarPrikryCond U A) where
  le := varPrikryLe U A
  le_refl p := ⟨[], by simp, trivial, fun _ _ h => h⟩
  le_trans := by
    rintro p q r ⟨s, hs, vs, ds⟩ ⟨t, ht, vt, dt⟩
    have mono (f g : List K → K → Prop) (l : List K)
        (h : ∀ u x, f u x → g u x) (v : ValidPath f l) : ValidPath g l := by
      induction l generalizing f g with
      | nil => trivial
      | cons x l ih =>
        rw [ValidPath] at v ⊢
        exact ⟨h [] x v.1, ih _ _ (fun u => h (x :: u)) v.2⟩
    refine ⟨t ++ s, by rw [hs, ht, List.append_assoc],
      joinPath _ _ _ vt (mono _ _ _ dt vs), ?_⟩
    intro u x h
    rw [List.append_assoc]
    exact dt _ _ (ds _ _ h)

theorem usualIso (V : FilterOn K) (p q : PrikryCond V) (e : p.res = q.res) :
    Nonempty (ConeIso (standard V) p q) := by
  refine swapIso _ PrikryCond.stem PrikryCond.res
    (fun f g s => (∀ x, x ∈ s → g x) ∧ ∀ x, f x → g x)
    (fun _ _ => Iff.rfl) ?_ p q p.stem q.stem []
    (fun a b x => { x with stem := b ++ x.stem.drop a.length })
    ?_ (by simp) (by simp) e
  · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h d
    congr
  · intro a b x s h
    change b ++ x.stem.drop a.length = _ ∧ x.res = x.res
    simp [h]

theorem treeIso (p q : VarPrikryCond U A) (e : p.last = q.last) (d : p.suc = q.suc) :
    Nonempty (ConeIso (variant U A) p q) := by
  refine swapIso _ fullTrunk VarPrikryCond.suc
    (fun f g s => ValidPath g s ∧ ∀ u x, f u x → g (s ++ u) x)
    (fun _ _ => Iff.rfl) ?_ p q p.init q.init [p.last]
    (fun a b x => { x with init := b ++ x.init.drop a.length })
    ?_ rfl (by rw [e]; rfl) d
  · rintro ⟨i, l, f, _, _⟩ ⟨j, m, g, _, _⟩ h hfg
    change i ++ [l] = j ++ [m] at h
    change f = g at hfg
    have hh := congrArg List.reverse h
    simp at hh
    obtain ⟨rfl, rfl⟩ := hh
    subst g
    rfl
  · intro a b x s h
    change x.init ++ [x.last] = a ++ ([p.last] ++ s) at h
    have hl : a.length ≤ x.init.length := by
      have := congrArg List.length h
      simp at this
      omega
    have hd := congrArg (List.drop a.length) h
    rw [List.drop_append_of_le_length hl, List.drop_left] at hd
    change (b ++ x.init.drop a.length) ++ [x.last] = _ ∧ x.suc = x.suc
    rw [List.append_assoc, hd]
    exact ⟨rfl, rfl⟩

theorem pathReach (a : K) (f : List K → K → Prop)
    (h : ∀ u x, f u x → A (lastOf a u) x) (s : List K) (v : ValidPath f s) :
    Reachable A a (lastOf a s) := by
  induction s generalizing a f with
  | nil => exact .refl _
  | cons x s ih =>
    rw [ValidPath] at v
    exact .step (h [] x v.1) (ih x _ (fun u => h (x :: u)) v.2)

theorem lastEq (a : K) (i s : List K) :
    lastOf a (i ++ s) = lastOf (lastOf a i) s := by
  induction i generalizing a with
  | nil => rfl
  | cons x i ih => exact ih x

theorem move (p' p : VarPrikryCond U A) (h : varPrikryLe U A p' p) :
    Reachable A p.last p'.last := by
  obtain ⟨s, hs, v, _⟩ := h
  have he := congrArg (lastOf p.last) hs
  simp only [fullTrunk, List.append_assoc, lastEq, lastOf, List.cons_append,
    List.nil_append] at he
  rw [he]
  exact pathReach _ _ p.hsuc_sub s v

theorem splitEnd {i k : K} (h : Reachable A i k) :
    i = k ∨ ∃ j, Reachable A i j ∧ A j k := by
  induction h with
  | refl => exact .inl rfl
  | @step a b c hab _ ih =>
    rcases ih with rfl | ⟨j, hj, hjc⟩
    · exact .inr ⟨a, .refl _, hab⟩
    · exact .inr ⟨j, .step hab hj, hjc⟩

theorem comparable (B : Nat → Nat → Prop)
    (disj : ∀ i j x, B i x → B j x → i = j)
    (inc : ∀ i x, B i x → i < x)
    (i j k : Nat) (hi : Reachable B i k) (hj : Reachable B j k) :
    Reachable B i j ∨ Reachable B j i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases splitEnd hi with rfl | ⟨u, hu, huk⟩
    · exact .inr hj
    rcases splitEnd hj with rfl | ⟨v, hv, hvk⟩
    · exact .inl hi
    have := disj u v k huk hvk
    subst v
    exact ih u (inc u k huk) hu hv

end OMA.Aux_mo_219659
open OMA.Aux_mo_219659

theorem OMA.solution : type_of% @OMA.S_mo_219659.main := by
  refine ⟨?_, ?_, ?_, @move, comparable, ?_⟩
  · rintro P F T hom down dense iso ⟨p, hp⟩ q
    apply dense
    intro r _
    obtain ⟨u, v, hu, hv, e⟩ := hom p r
    exact ⟨v, hv, (iso u v e).mp (down p u hu hp)⟩
  · intro K U
    refine ⟨standard U, fun _ _ => Iff.rfl, ?_⟩
    intro p q
    let r := fun x => p.res x ∧ q.res x
    have hr : U.mem r := U.inter _ _ p.hres q.hres
    refine ⟨⟨p.stem, r, hr⟩, ⟨q.stem, r, hr⟩, ?_, ?_, usualIso _ _ _ rfl⟩
    · exact ⟨[], (List.append_nil _).symm, by simp, fun _ h => h.1⟩
    · exact ⟨[], (List.append_nil _).symm, by simp, fun _ h => h.2⟩
  · intro K U A
    refine ⟨variant U A, fun _ _ => Iff.rfl, ?_⟩
    rintro ⟨i, a, f, hf, sf⟩ ⟨j, b, g, hg, sg⟩ e
    change a = b at e
    subst b
    let t := fun s x => f s x ∧ g s x
    have ht : ∀ s, (U (lastOf a s)).mem (t s) :=
      fun s => (U _).inter _ _ (hf s) (hg s)
    have st : ∀ s x, t s x → A (lastOf a s) x := fun s x h => sf s x h.1
    refine ⟨⟨i, a, t, ht, st⟩, ⟨j, a, t, ht, st⟩, ?_, ?_, treeIso _ _ rfl rfl⟩
    · exact ⟨[], (List.append_nil _).symm, trivial, fun _ _ h => h.1⟩
    · exact ⟨[], (List.append_nil _).symm, trivial, fun _ _ h => h.2⟩
  · rintro U p q hp hq ⟨u, v, hu, hv, e⟩
    have h := move u p hu
    have g := move v q hv
    rw [hp, e] at h
    rw [hq] at g
    have c := comparable (fun i x => x = 2 * i + 2)
      (by intros; omega) (by intros; omega) _ _ _ h g
    rcases c with c | c <;> rcases splitEnd c with he | ⟨j, _, he⟩ <;> omega
