import OMAStatements.S_mo_415783
import Mathlib

-- Problem: mo-415783
-- Upstream: https://mathoverflow.net/questions/415783
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_415783
open OMA.S_mo_415783

lemma meet (X : NoethT1Space) {J : Type} [Nonempty J] (P : J → X.Carrier → Prop)
    (cl : ∀ j, X.IsClosed (P j)) (ne : ∀ j, ∃ x, P j x)
    (d : ∀ j k, ∃ l, ∀ x, P l x → P j x ∧ P k x) :
    X.IsClosed (fun x => ∀ j, P j x) ∧ ∃ x, ∀ j, P j x := by
  obtain ⟨_, ⟨j, rfl⟩, hm⟩ := X.noetherian (Set.range P)
    ⟨_, Classical.arbitrary J, rfl⟩ (by rintro _ ⟨i, rfl⟩; exact cl i)
  have he : (fun x => ∀ k, P k x) = P j := by
    funext x
    apply propext
    refine ⟨fun h => h j, fun hx k => ?_⟩
    obtain ⟨l, hl⟩ := d j k
    exact (hl x (hm _ ⟨l, rfl⟩ (fun y hy => (hl y hy).1) x hx)).2
  exact ⟨he.symm ▸ cl j, by obtain ⟨x,hx⟩ := ne j; exact ⟨x, show (fun y => ∀ k, P k y) x from he.symm ▸ hx⟩⟩

variable {I : DirectedPreorder} (S : ClosedContInvSystem I)

structure Subsys where
  a : ∀ i, (S.space i).Carrier → Prop
  cl : ∀ i, (S.space i).IsClosed (a i)
  ne : ∀ i, ∃ x, a i x
  stable : ∀ {i j} (h : I.le i j) x, a j x → a i (S.map h x)

def shrinks (A B : Subsys S) := ∀ i x, B.a i x → A.a i x

lemma minimal : ∃ A, ∀ B, shrinks S A B → shrinks S B A := by
  let _ : Nonempty (Subsys S) := ⟨⟨fun _ _ => True, fun i => (S.space i).closed_univ,
    fun i => ⟨(S.space i).nonempty.some, trivial⟩, fun _ _ _ => trivial⟩⟩
  let _ : Std.Refl (shrinks S) := ⟨fun _ _ _ h => h⟩
  apply exists_maximal_of_nonempty_chains_bounded
  · intro c hc hn
    let _ : Nonempty c := hn.to_subtype
    have H := fun i => meet (S.space i) (fun b : c => b.val.a i)
      (fun b => b.val.cl i) (fun b => b.val.ne i) (by
        intro b e
        rcases hc.total b.property e.property with h|h
        · exact ⟨e, fun x hx => ⟨h i x hx, hx⟩⟩
        · exact ⟨b, fun x hx => ⟨hx, h i x hx⟩⟩)
    exact ⟨⟨fun i x => ∀ b : c, b.val.a i x, fun i => (H i).1, fun i => (H i).2,
      fun h x hx b => b.val.stable h x (hx b)⟩, fun b hb _ _ hx => hx ⟨b,hb⟩⟩
  · exact fun h g i x hx => h i x (g i x hx)

lemma cone (A : Subsys S) (hm : ∀ B, shrinks S A B → shrinks S B A)
    (p : I.Idx) (D : ∀ k, I.le p k → (S.space k).Carrier → Prop)
    (cl : ∀ k h, (S.space k).IsClosed (D k h))
    (ne : ∀ k h, ∃ x, D k h x)
    (sub : ∀ k h x, D k h x → A.a k x)
    (st : ∀ k l (h : I.le p k) (g : I.le k l) x,
      D l (I.le_trans h g) x → D k h (S.map g x)) :
    ∀ i k (h : I.le p k) (g : I.le i k) y, A.a i y →
      ∃ x, D k h x ∧ S.map g x = y := by
  let J := fun i => {k // I.le p k ∧ I.le i k}
  let P := fun i (k : J i) y => ∃ x, D k.val k.property.1 x ∧ S.map k.property.2 x = y
  have H (i) : (S.space i).IsClosed (fun y => ∀ k, P i k y) ∧ ∃ y, ∀ k, P i k y := by
    let _ : Nonempty (J i) := by obtain ⟨k,h⟩ := I.directed p i; exact ⟨⟨k,h⟩⟩
    apply meet (S.space i) (P i)
    · exact fun k => S.map_closed k.property.2 _ (cl _ _)
    · intro k
      obtain ⟨x,hx⟩ := ne k.val k.property.1
      exact ⟨_,x,hx,rfl⟩
    · intro j k
      obtain ⟨l,hj,hk⟩ := I.directed j.val k.val
      refine ⟨⟨l,I.le_trans j.property.1 hj,I.le_trans j.property.2 hj⟩, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨_,st _ _ _ hj x hx,S.map_comp _ hj x⟩,
        ⟨_,st _ _ _ hk x hx,S.map_comp _ hk x⟩⟩
  let B : Subsys S := {
    a := fun i y => ∀ k, P i k y
    cl := fun i => (H i).1
    ne := fun i => (H i).2
    stable := by
      intro i j g y hy k
      obtain ⟨l,hk,hj⟩ := I.directed k.val j
      obtain ⟨x,hx,rfl⟩ := hy ⟨l,I.le_trans k.property.1 hk,hj⟩
      exact ⟨_,st _ _ _ hk x hx,(S.map_comp _ hk x).trans (S.map_comp g hj x).symm⟩ }
  have hb : shrinks S A B := by
    intro i y hy
    obtain ⟨k,h,g⟩ := I.directed p i
    obtain ⟨x,hx,rfl⟩ := hy ⟨k,h,g⟩
    exact A.stable g x (sub k h x hx)
  exact fun i k h g y hy => hm B hb i y hy ⟨k,h,g⟩

lemma inter (X : NoethT1Space) {P Q : X.Carrier → Prop}
    (a : X.IsClosed P) (b : X.IsClosed Q) : X.IsClosed (fun x => P x ∧ Q x) := by
  have H := X.closed_sInter (fun U => U = P ∨ U = Q) (by
    rintro _ (rfl|rfl) <;> assumption)
  convert H using 1
  funext x
  exact propext ⟨fun h U hu => by rcases hu with rfl|rfl; exact h.1; exact h.2,
    fun h => ⟨h P (.inl rfl),h Q (.inr rfl)⟩⟩

lemma sectionExists : ∃ x, IsCompatibleSection S x := by
  obtain ⟨A,hm⟩ := minimal S
  have sur (i j) (g : I.le i j) y (hy : A.a i y) : ∃ x, A.a j x ∧ S.map g x = y :=
    cone S A hm j (fun k _ => A.a k) (fun k _ => A.cl k) (fun k _ => A.ne k)
      (fun _ _ _ h => h) (fun _ _ _ h => A.stable h) i j (I.le_refl j) g y hy
  choose x hx using A.ne
  refine ⟨x, ?_⟩
  intro i j g
  obtain ⟨_,h,e⟩ := cone S A hm i (fun k h z => A.a k z ∧ S.map h z = x i)
    (fun k h => inter _ (A.cl k) (S.map_continuous h _ ((S.space i).closed_singleton (x i))))
    (fun k h => sur i k h _ (hx i)) (fun _ _ _ h => h.1)
    (fun k l h f z hz => ⟨A.stable f z hz.1,(S.map_comp h f z).trans hz.2⟩)
    i i (I.le_refl i) (I.le_refl i) _ (A.stable g _ (hx j))
  exact e.symm.trans h.2

structure Pair (T : TannakianNeutralityData) where
  dom : T.Obj → Prop
  ok : T.IsTannSubcat dom
  w : T.Fib dom ok

variable {T : TannakianNeutralityData}

def ext (a b : Pair T) := ∃ h : ∀ x, a.dom x → b.dom x, T.res a.ok b.ok h b.w = a.w

lemma reflExt (a : Pair T) : ext a a := ⟨_,T.res_refl a.ok a.w⟩

lemma transExt {a b c : Pair T} (h : ext a b) (g : ext b c) : ext a c := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨s,hs⟩ := g
  exact ⟨_, (T.res_comp a.ok b.ok c.ok f s c.w).symm.trans (by rw [hs,hf])⟩

lemma agree (a b : Pair T) (h : ext a b ∨ ext b a) (f : ∀ x, a.dom x → b.dom x) :
    T.res a.ok b.ok f b.w = a.w := by
  rcases h with ⟨_,e⟩|⟨g,e⟩
  · exact e
  · rw [← e,T.res_comp]
    exact T.res_refl a.ok a.w

lemma maximalPair (a : Pair T) : ∃ b, ext a b ∧ ∀ c, ext b c → ext c b := by
  let J := {b : Pair T // ext a b}
  let R := fun b c : J => ext b.val c.val
  let _ : Nonempty J := ⟨⟨a,reflExt a⟩⟩
  let _ : Std.Refl R := ⟨fun b => reflExt b.val⟩
  suffices H : ∃ b, ∀ c, R b c → R c b by
    obtain ⟨b,hb⟩ := H
    exact ⟨b.val,b.property,fun c h => hb ⟨c,transExt b.property h⟩ h⟩
  apply exists_maximal_of_nonempty_chains_bounded
  · intro C hc hn
    have comp (i j : C) := hc.total i.property j.property
    obtain ⟨u,w,hw⟩ := T.chain_glue C hn.to_subtype
      (fun i => i.val.val.dom) (fun i => i.val.val.ok) (fun i => i.val.val.w)
      (fun i j => (comp i j).imp (fun h => h.choose) (fun h => h.choose))
      (fun i j => agree _ _ (comp i j))
    let b : Pair T := ⟨_,u,w⟩
    have ub (i : C) : ext i.val.val b := ⟨_,hw i⟩
    obtain ⟨i,hi⟩ := hn
    exact ⟨⟨b,transExt i.property (ub ⟨i,hi⟩)⟩,fun j hj => ub ⟨j,hj⟩⟩
  · exact fun h g => transExt h g

lemma step (a : Pair T) (X : T.Obj) :
    ∃ w, T.res a.ok (T.adjoin_subcat a.dom X a.ok) (T.le_adjoin a.dom X) w = a.w := by
  obtain ⟨s,hs⟩ := sectionExists (T.ext_system a.dom a.ok a.w X)
  exact T.ext_glue a.dom a.ok a.w X s hs

lemma globalExt (a : Pair T) :
    ∃ w, T.res a.ok T.univ_subcat (fun _ _ => trivial) w = a.w := by
  obtain ⟨b,hab,hm⟩ := maximalPair a
  have E : b.dom = fun _ => True := by
    funext X
    obtain ⟨w,hw⟩ := step b X
    obtain ⟨g,_⟩ := hm ⟨_,T.adjoin_subcat b.dom X b.ok,w⟩ ⟨_,hw⟩
    exact propext ⟨fun _ => trivial,fun _ => g X (T.mem_adjoin b.dom X)⟩
  obtain ⟨d,h,w⟩ := b
  change d = _ at E
  subst d
  exact ⟨w,hab.choose_spec⟩

end OMA.Aux_mo_415783

open OMA.Aux_mo_415783

theorem OMA.solution : type_of% @OMA.S_mo_415783.main := by
  refine ⟨?_,fun T a h w X => step (T := T) ⟨a,h,w⟩ X,?_,?_⟩
  · intro I S
    obtain ⟨x,hx⟩ := sectionExists S
    refine ⟨⟨fun i y => y = x i,fun i => (S.space i).closed_singleton _,fun i => ⟨_,rfl⟩,
      ?_,?_,?_⟩,x,hx⟩
    · intro i j h y hy
      exact (congrArg (S.map h) hy).trans (hx h)
    · intro i j h y hy
      exact ⟨x j,rfl,(hx h).trans hy.symm⟩
    · exact fun _ _ _ h g => h.trans g.symm
  · intro T
    obtain ⟨w⟩ := T.fingen_neutral T.base T.base_fingen
    obtain ⟨v,_⟩ := globalExt (T := T) ⟨_,T.fingen_subcat _ T.base_fingen,w⟩
    exact ⟨fun a h z => globalExt (T := T) ⟨a,h,z⟩,⟨v⟩⟩
  · rintro ⟨x,h,g⟩
    have e := h (x 0 + 1)
    rw [g (Nat.zero_le (x 0 + 1))] at e
    exact Nat.not_succ_le_self _ e
