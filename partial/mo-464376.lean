import OMAStatements.S_mo_464376
import Mathlib

-- ID: mo-464376
-- UTC: 2026-12-25T19:14:58Z
-- Source: ca1be0bb408968fde563e0c103c2ea3c5e1b8563
-- Model: GPT-6
-- Necessary conditions for novelty of a two-piece partition. It remains to
-- construct an extension meeting the pairs-or-singletons condition as well,
-- or to show that no such extension exists.
open OMA.S_mo_464376 ZFSet

variable {V W : Set ZFSet.{0}} {A I Q : ZFSet.{0}}

theorem OMA.partial_1 (tr : IsTransitiveModel V) (zf : ModelsZF V)
    {x y : ZFSet.{0}} (hx : x ∈ V) (hy : y ∈ V) : ({x,y} : ZFSet) ∈ V := by
  obtain ⟨u,hu,h⟩ := zf.2.2.1 x hx y hy
  have he : u = {x,y} := by
    apply ZFSet.ext
    intro z
    rw [mem_pair]
    exact ⟨fun hz => (h z (tr hu hz)).mp hz, fun hz =>
      (h z (by rcases hz with rfl | rfl <;> assumption)).mpr hz⟩
  exact he ▸ hu

theorem OMA.partial_2 (tr : IsTransitiveModel V) (zf : ModelsZF V)
    {X : ZFSet.{0}} (hx : X ∈ V) : EquinumerousIn V X X ∧
      ∃ f ∈ V, ∀ z : ZFSet.{0}, z ∈ f ↔ ∃ x ∈ X, z = pair x x := by
  classical
  have single {x : ZFSet.{0}} (h : x ∈ V) : ({x} : ZFSet) ∈ V := by
    simpa using OMA.partial_1 tr zf h h
  let bi : {n : ℕ} → Formula n → Formula n → Formula n :=
    fun {_} p q => .imp (.imp (.imp p q) (.imp (.imp q p) .bot)) .bot
  have satBi {n} (p q : Formula n) (ρ : Fin n → ZFSet.{0}) :
      Sat V (bi p q) ρ ↔ (Sat V p ρ ↔ Sat V q ρ) := by
    simp only [bi, Sat]
    tauto
  let φ : Formula 2 := .all (bi (.mem 2 1) (.all (bi (.mem 3 2) (.eq 3 0))))
  let ρ : Fin 0 → ZFSet.{0} := Fin.elim0
  have spec (x y : ZFSet.{0}) (h : x ∈ V) (k : y ∈ V) :
      Sat V φ (Fin.snoc (Fin.snoc ρ x) y) ↔ y = pair x x := by
    simp only [φ, Sat, satBi]
    change (∀ z ∈ V, z ∈ y ↔ ∀ w ∈ V, w ∈ z ↔ w = x) ↔ _
    rw [pair, pair_eq_singleton, pair_eq_singleton]
    have hs (z : ZFSet.{0}) (hz : z ∈ V) :
        (∀ w ∈ V, w ∈ z ↔ w = x) ↔ z = {x} := by
      exact ⟨fun H => zf.1 z hz _ (single h) (fun w hw => (H w hw).trans mem_singleton.symm),
        by rintro rfl w _; exact mem_singleton⟩
    exact ⟨fun H => zf.1 y k _ (single (single h)) (fun z hz =>
      (H z hz).trans ((hs z hz).trans mem_singleton.symm)),
      by rintro rfl z hz; exact mem_singleton.trans (hs z hz).symm⟩
  obtain ⟨f,hf,H⟩ := zf.2.2.2.2.2.2.2.2 0 φ ρ (fun i => Fin.elim0 i) X hx
    (fun x h _ y k z l a b => ((spec x y h k).mp a).trans ((spec x z h l).mp b).symm)
  have gr (z : ZFSet.{0}) (hz : z ∈ f) : ∃ x ∈ X, z = pair x x := by
    obtain ⟨x,h,hx',hs⟩ := (H z (tr hf hz)).mp hz
    exact ⟨x,hx',(spec x z h (tr hf hz)).mp hs⟩
  have total (x : ZFSet.{0}) (h : x ∈ X) : ∃ y ∈ X, pair x y ∈ f := by
    have hu := tr hx h
    have hk : pair x x ∈ V := by simpa [pair] using single (single hu)
    exact ⟨x,h,(H _ hk).mpr ⟨x,hu,h,(spec x _ hu hk).mpr rfl⟩⟩
  have diag (x y : ZFSet.{0}) (h : pair x y ∈ f) : x = y := by
    obtain ⟨_,_,he⟩ := gr _ h
    exact (pair_inj.mp he).1.trans (pair_inj.mp he).2.symm
  refine ⟨?_,f,hf,fun z => ⟨gr z,?_⟩⟩
  case refine_2 =>
    rintro ⟨x,h,rfl⟩
    obtain ⟨y,_,p⟩ := total x h
    exact (diag x y p).symm ▸ p
  refine ⟨f,hf,⟨?_,total,fun x y z h k => (diag x y h).symm.trans (diag x z k)⟩,
    fun x y z h k => (diag x z h).trans (diag y z k).symm,?_⟩
  · intro z hz
    obtain ⟨x,h,e⟩ := gr z hz
    exact ⟨x,h,x,h,e⟩
  · intro x h
    obtain ⟨y,k,l⟩ := total x h
    rw [diag x y l]
    exact ⟨x,h,l⟩

-- Even when the original index set is new, the two pieces can be reindexed
-- by the ground ordinal 2. If one piece is old, separation recovers the other.
theorem OMA.partial_3 (tr : IsTransitiveModel V) (zf : ModelsZF V)
    (tw : IsTransitiveModel W) (zw : ModelsZF W) (hA : A ∈ V)
    (hp : IsTwoPiecePartitionIn W A I Q)
    (novel : ∀ J R, IsPartitionIn V A J R → ¬ ArePartitionsIsoIn W I Q J R)
    (i : ZFSet.{0}) (hi : i ∈ I) (X : ZFSet.{0}) (hx : pair i X ∈ Q) : X ∉ V := by
  classical
  intro old
  obtain ⟨⟨_,_,graph,tot,uniq,ne,disj,cov⟩,f,hf,bf⟩ := hp
  obtain ⟨⟨fg,ft,fu⟩,fi,fs⟩ := bf
  have two (j k : ZFSet.{0}) (hj : j ∈ I) (hk : k ∈ I) (hji : j ≠ i) (hki : k ≠ i) :
      j = k := by
    obtain ⟨a,ha,pa⟩ := ft i hi
    obtain ⟨b,hb,pb⟩ := ft j hj
    obtain ⟨c,hc,pc⟩ := ft k hk
    have hab : b ≠ a := fun e => hji (fi j i a (e ▸ pb) pa)
    have hac : c ≠ a := fun e => hki (fi k i a (e ▸ pc) pa)
    have hbc : b = c := by
      simp only [twoOrd,mem_pair] at ha hb hc
      grind
    exact fi j k c (hbc ▸ pb) pc
  have sub {j Y : ZFSet.{0}} (hy : pair j Y ∈ Q) : Y ⊆ A := by
    obtain ⟨_,_,_,_,hs,e⟩ := graph _ hy
    exact (pair_inj.mp e).2.symm ▸ hs
  have allOld (j : ZFSet.{0}) (hj : j ∈ I) (Y : ZFSet.{0}) (hy : pair j Y ∈ Q) : Y ∈ V := by
    by_cases hji : j = i
    · subst j
      exact (uniq i X Y hx hy) ▸ old
    obtain ⟨b,hb,H⟩ := zf.2.2.2.2.2.2.2.1 1 (.imp (.mem 1 0) .bot)
      (fun _ => X) (fun _ => old) A hA
    have he : Y = b := by
      apply ZFSet.ext
      intro a
      have hh (ha : a ∈ V) : a ∈ b ↔ a ∈ A ∧ a ∉ X := by
        have tmp := H a ha
        simp only [Sat] at tmp
        exact tmp
      constructor
      · intro ha
        have h := sub hy ha
        exact (hh (tr hA h)).mpr ⟨h,fun h' => hji (disj j hj i hi Y X a hy hx ha h')⟩
      · intro ha
        obtain ⟨h,h'⟩ := (hh (tr hb ha)).mp ha
        obtain ⟨k,hk,Z,hz,haz⟩ := cov a h
        have hki : k ≠ i := by
          rintro rfl
          exact h' ((uniq k Z X hz hx) ▸ haz)
        have hjk := two j k hj hk hji hki
        subst k
        exact (uniq j Z Y hz hy) ▸ haz
    exact he.symm ▸ hb
  obtain ⟨e,he,hem⟩ := zf.2.1
  have hempty : (∅ : ZFSet.{0}) ∈ V := by
    have h : e = ∅ := by
      apply ZFSet.ext
      intro z
      simpa using (show z ∉ e from fun hz => hem z (tr he hz) hz)
    exact h ▸ he
  have ho : oneOrd ∈ V := by simpa [oneOrd] using OMA.partial_1 tr zf hempty hempty
  have ht : twoOrd ∈ V := OMA.partial_1 tr zf hempty ho
  have op {x y : ZFSet.{0}} (a : x ∈ V) (b : y ∈ V) : pair x y ∈ V := by
    exact OMA.partial_1 tr zf (by simpa using OMA.partial_1 tr zf a a) (OMA.partial_1 tr zf a b)
  obtain ⟨u,hu,pu⟩ := fs ∅ (mem_pair.mpr (Or.inl rfl))
  obtain ⟨v,hv,pv⟩ := fs oneOrd (mem_pair.mpr (Or.inr rfl))
  obtain ⟨U,_,qu⟩ := tot u hu
  obtain ⟨D,_,qv⟩ := tot v hv
  let R : ZFSet.{0} := {pair ∅ U, pair oneOrd D}
  have hr : R ∈ V := OMA.partial_1 tr zf (op hempty (allOld u hu U qu)) (op ho (allOld v hv D qv))
  have pull (j Y : ZFSet.{0}) (h : pair j Y ∈ R) :
      ∃ k ∈ I, pair k j ∈ f ∧ pair k Y ∈ Q := by
    rcases mem_pair.mp h with h | h
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp h
      exact ⟨u,hu,pu,qu⟩
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp h
      exact ⟨v,hv,pv,qv⟩
  have push (k : ZFSet.{0}) (hk : k ∈ I) (j : ZFSet.{0}) (hj : j ∈ twoOrd)
      (h : pair k j ∈ f) (Y : ZFSet.{0}) (hy : pair k Y ∈ Q) : pair j Y ∈ R := by
    rcases mem_pair.mp hj with rfl | rfl
    · obtain rfl := fi k u _ h pu
      rw [uniq k Y U hy qu]
      exact mem_pair.mpr (Or.inl rfl)
    · obtain rfl := fi k v _ h pv
      rw [uniq k Y D hy qv]
      exact mem_pair.mpr (Or.inr rfl)
  apply novel twoOrd R
  · refine ⟨ht,hr,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      rcases mem_pair.mp hz with rfl | rfl
      · exact ⟨_,mem_pair.mpr (Or.inl rfl),U,allOld u hu U qu,sub qu,rfl⟩
      · exact ⟨_,mem_pair.mpr (Or.inr rfl),D,allOld v hv D qv,sub qv,rfl⟩
    · intro j hj
      obtain ⟨k,hk,h⟩ := fs j hj
      obtain ⟨Y,_,hy⟩ := tot k hk
      exact ⟨Y,allOld k hk Y hy,push k hk j hj h Y hy⟩
    · intro j Y Z a b
      obtain ⟨k,_,p,q⟩ := pull j Y a
      obtain ⟨l,_,s,t⟩ := pull j Z b
      obtain rfl := fi k l j p s
      exact uniq k Y Z q t
    · intro j _ Y a
      obtain ⟨k,hk,_,q⟩ := pull j Y a
      exact ne k hk Y q
    · intro j _ j' _ Y Z a b c d g
      obtain ⟨k,hk,p,q⟩ := pull j Y b
      obtain ⟨l,hl,s,t⟩ := pull j' Z c
      obtain rfl := disj k hk l hl Y Z a q t d g
      exact fu k j j' p s
    · intro a ha
      obtain ⟨k,hk,Y,q,y⟩ := cov a ha
      obtain ⟨j,hj,p⟩ := ft k hk
      exact ⟨j,hj,Y,push k hk j hj p Y q,y⟩
  · refine ⟨f,hf,⟨⟨fg,ft,fu⟩,fi,fs⟩,?_⟩
    intro k hk j _ Y Z p q r
    obtain ⟨l,_,s,t⟩ := pull j Z r
    obtain rfl := fi k l j p s
    obtain rfl := uniq k Y Z q t
    obtain ⟨T,ht',qt⟩ := tot k hk
    obtain rfl := uniq k Y T q qt
    exact (OMA.partial_2 tw zw ht').1

theorem OMA.partial_4 (tr : IsTransitiveModel V) (zf : ModelsZF V)
    {s : Set ZFSet.{0}} (hs : s.Finite) (h : s ⊆ V) :
    ∃ b ∈ V, ∀ x : ZFSet.{0}, x ∈ b ↔ x ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨e,he,h⟩ := zf.2.1
    exact ⟨e,he,fun x => iff_of_false (fun hx => h x (tr he hx) hx) (by simp)⟩
  | @insert x s _ _ ih =>
    obtain ⟨b,hb,hb'⟩ := ih (Set.Subset.trans (Set.subset_insert x s) h)
    have hx := h (Set.mem_insert x s)
    have hs : ({x} : ZFSet) ∈ V := by simpa using OMA.partial_1 tr zf hx hx
    have hu := OMA.partial_1 tr zf hs hb
    obtain ⟨u,hv,H⟩ := zf.2.2.2.1 _ hu
    refine ⟨u,hv,fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨w,_,hw,hw'⟩ := (H z (tr hv hz)).mp hz
      rcases mem_pair.mp hw with rfl | rfl
      · exact Or.inl (mem_singleton.mp hw')
      · exact Or.inr ((hb' z).mp hw')
    · intro hz
      apply (H z (h hz)).mpr
      rcases hz with rfl | hz
      · exact ⟨_,hs,mem_pair.mpr (Or.inl rfl),mem_singleton.mpr rfl⟩
      · exact ⟨_,hb,mem_pair.mpr (Or.inr rfl),(hb' z).mpr hz⟩

-- A bijection onto one of the two small ordinals is already in the ground
-- model if all elements of its domain are there.
theorem OMA.partial_5 (tr : IsTransitiveModel V) (zf : ModelsZF V)
    {X n : ZFSet.{0}} (hx : ∀ x ∈ X, x ∈ V) (hn : n = oneOrd ∨ n = twoOrd)
    (he : EquinumerousIn W X n) : X ∈ V ∧ EquinumerousIn V X n := by
  classical
  obtain ⟨f,_,hf⟩ := he
  have fin : {y : ZFSet.{0} | y ∈ n}.Finite := by
    apply ((Set.finite_singleton oneOrd).insert (∅ : ZFSet.{0})).subset
    rcases hn with rfl | rfl <;> simp [oneOrd,twoOrd,Set.subset_def]
  obtain ⟨e,he,hem⟩ := zf.2.1
  have hempty : (∅ : ZFSet.{0}) ∈ V := by
    have h : e = ∅ := by
      apply ZFSet.ext
      intro z
      simpa using (show z ∉ e from fun hz => hem z (tr he hz) hz)
    exact h ▸ he
  have ho : oneOrd ∈ V := by simpa [oneOrd] using OMA.partial_1 tr zf hempty hempty
  have nv : n ∈ V := hn.elim (fun h => h.symm ▸ ho)
    (fun h => h.symm ▸ (show twoOrd ∈ V from OMA.partial_1 tr zf hempty ho))
  choose! g hg pg using hf.2.2
  have fx : {x : ZFSet.{0} | x ∈ X}.Finite := by
    apply (fin.image g).subset
    intro x h
    obtain ⟨y,k,p⟩ := hf.1.2.1 x h
    exact ⟨y,k,hf.2.1 _ _ _ (pg y k) p⟩
  have ff : {z : ZFSet.{0} | z ∈ f}.Finite := by
    apply (fin.image (fun y => pair (g y) y)).subset
    intro z h
    obtain ⟨x,_,y,k,rfl⟩ := hf.1.1 z h
    exact ⟨y,k,congrArg (fun w => pair w y) (hf.2.1 _ _ _ (pg y k) h)⟩
  obtain ⟨a,ha,ha'⟩ := OMA.partial_4 tr zf fx (fun x h => hx x h)
  obtain ⟨b,hb,hb'⟩ := OMA.partial_4 tr zf ff (by
    intro z h
    obtain ⟨x,u,y,v,rfl⟩ := hf.1.1 z h
    exact OMA.partial_1 tr zf (by simpa using OMA.partial_1 tr zf (hx x u) (hx x u))
      (OMA.partial_1 tr zf (hx x u) (tr nv v)))
  have ea : a = X := ZFSet.ext ha'
  have eb : b = f := ZFSet.ext hb'
  exact ⟨ea ▸ ha,f,eb ▸ hb,hf⟩

-- Finite support of the nonsingleton blocks suffices. The original indexing
-- may be arbitrary and need not belong to the ground model.
theorem OMA.partial_6 (tr : IsTransitiveModel V) (zf : ModelsZF V)
    (tw : IsTransitiveModel W) (zw : ModelsZF W) (hA : A ∈ V)
    (hp : IsPairsOrSingletonsPartitionIn W A I Q)
    (fin : {X : ZFSet.{0} | (∃ i ∈ I, pair i X ∈ Q) ∧
      ¬ ∃ x : ZFSet.{0}, X = {x}}.Finite) :
    ∃ J R, IsPairsOrSingletonsPartitionIn V A J R ∧ ArePartitionsIsoIn W I Q J R := by
  classical
  obtain ⟨⟨_,hq,graph,tot,uniq,ne,disj,cov⟩,size⟩ := hp
  let block (X : ZFSet.{0}) := ∃ i ∈ I, pair i X ∈ Q
  have sub {X} (h : block X) : X ⊆ A := by
    obtain ⟨i,_,p⟩ := h
    obtain ⟨_,_,_,_,hs,e⟩ := graph _ p
    exact (pair_inj.mp e).2.symm ▸ hs
  have small {X} (h : block X) : X ∈ V ∧
      (EquinumerousIn V X oneOrd ∨ EquinumerousIn V X twoOrd) := by
    have old : ∀ x ∈ X, x ∈ V := fun _ hx => tr hA (sub h hx)
    obtain ⟨i,hi,p⟩ := h
    rcases size i hi X p with h | h
    · obtain ⟨a,b⟩ := OMA.partial_5 tr zf old (Or.inl rfl) h
      exact ⟨a,Or.inl b⟩
    · obtain ⟨a,b⟩ := OMA.partial_5 tr zf old (Or.inr rfl) h
      exact ⟨a,Or.inr b⟩
  have same {X Y a} (h : block X) (k : block Y) (u : a ∈ X) (v : a ∈ Y) : X = Y := by
    obtain ⟨i,hi,p⟩ := h
    obtain ⟨j,hj,q⟩ := k
    obtain rfl := disj i hi j hj X Y a p q u v
    exact uniq i X Y p q
  obtain ⟨D,hd,d⟩ := OMA.partial_4 tr zf fin (fun _ h => (small h.1).1)
  obtain ⟨B,hb,b⟩ := zf.2.2.2.1 D hd
  obtain ⟨S,hs,s⟩ := zf.2.2.2.2.2.2.2.1 1 (.imp (.mem 1 0) .bot)
    (fun _ => B) (fun _ => hb) A hA
  have single (x : ZFSet.{0}) : x ∈ S ↔ block {x} := by
    have sep (hx : x ∈ V) : x ∈ S ↔ x ∈ A ∧ x ∉ B := by
      have tmp := s x hx
      simp only [Sat] at tmp
      exact tmp
    constructor
    · intro h
      have hv := tr hs h
      obtain ⟨ha,hb'⟩ := (sep hv).mp h
      obtain ⟨i,hi,X,p,hx⟩ := cov x ha
      have k : block X := ⟨i,hi,p⟩
      by_cases hh : ∃ y : ZFSet.{0}, X = {y}
      · obtain ⟨y,rfl⟩ := hh
        obtain rfl := mem_singleton.mp hx
        exact k
      · exact (hb' ((b x hv).mpr ⟨X,(small k).1,(d X).mpr ⟨k,hh⟩,hx⟩)).elim
    · intro h
      have hh : x ∈ ({x} : ZFSet) := mem_singleton.mpr rfl
      have hx := sub h hh
      refine (sep (tr hA hx)).mpr ⟨hx,fun k => ?_⟩
      obtain ⟨Y,_,hy,hm⟩ := (b x (tr hA hx)).mp k
      have hd' := (d Y).mp hy
      exact hd'.2 ⟨x,same hd'.1 h hm hh⟩
  let φ : Formula 2 := .all (.imp (.imp (.imp (.mem 2 1) (.eq 2 0))
    (.imp (.imp (.eq 2 0) (.mem 2 1)) .bot)) .bot)
  let ρ : Fin 0 → ZFSet.{0} := Fin.elim0
  have spec (x y : ZFSet.{0}) (h : x ∈ V) (k : y ∈ V) :
      Sat V φ (Fin.snoc (Fin.snoc ρ x) y) ↔ y = {x} := by
    simp only [φ, Sat]
    change (∀ z ∈ V, (((z ∈ y → z = x) → (z = x → z ∈ y) → False) → False)) ↔ _
    have hv : ({x} : ZFSet) ∈ V := by simpa using OMA.partial_1 tr zf h h
    constructor
    · intro H
      apply zf.1 y k _ hv
      intro z hz
      rw [mem_singleton]
      specialize H z hz
      tauto
    · rintro rfl z _ H
      exact H mem_singleton.mp mem_singleton.mpr
  obtain ⟨T,ht,t⟩ := zf.2.2.2.2.2.2.2.2 0 φ ρ (fun i => Fin.elim0 i) S hs
    (fun x h _ y k z l a c => ((spec x y h k).mp a).trans ((spec x z h l).mp c).symm)
  obtain ⟨J,hj,j⟩ := zf.2.2.2.1 _ (OMA.partial_1 tr zf hd ht)
  have rangeJ (X : ZFSet.{0}) : X ∈ J ↔ block X := by
    constructor
    · intro h
      have hv := tr hj h
      obtain ⟨Y,_,hy,hxy⟩ := (j X hv).mp h
      rcases mem_pair.mp hy with rfl | rfl
      · exact ((d X).mp hxy).1
      · obtain ⟨x,hx,hxs,hφ⟩ := (t X hv).mp hxy
        rw [(spec x X hx hv).mp hφ]
        exact (single x).mp hxs
    · intro h
      have hv := (small h).1
      apply (j X hv).mpr
      by_cases hh : ∃ y : ZFSet.{0}, X = {y}
      · obtain ⟨x,rfl⟩ := hh
        have hxs := (single x).mpr h
        have hx := tr hs hxs
        exact ⟨T,ht,mem_pair.mpr (Or.inr rfl),(t _ hv).mpr ⟨x,hx,hxs,(spec x _ hx hv).mpr rfl⟩⟩
      · exact ⟨D,hd,mem_pair.mpr (Or.inl rfl),(d X).mpr ⟨h,hh⟩⟩
  obtain ⟨_,R,hr,r⟩ := OMA.partial_2 tr zf hj
  have diag (x y : ZFSet.{0}) (h : pair x y ∈ R) : x = y := by
    obtain ⟨_,_,he⟩ := (r _).mp h
    exact (pair_inj.mp he).1.trans (pair_inj.mp he).2.symm
  have self (x : ZFSet.{0}) (h : x ∈ J) : pair x x ∈ R := (r _).mpr ⟨x,h,rfl⟩
  refine ⟨J,R,⟨⟨hj,hr,?_,?_,?_,?_,?_,?_⟩,?_⟩,Q,hq,⟨⟨?_,?_,uniq⟩,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,h,rfl⟩ := (r _).mp hz
    exact ⟨x,h,x,tr hj h,sub ((rangeJ x).mp h),rfl⟩
  · exact fun x h => ⟨x,tr hj h,self x h⟩
  · exact fun x y z h k => (diag x y h).symm.trans (diag x z k)
  · intro x h y k
    obtain rfl := diag x y k
    obtain ⟨i,hi,p⟩ := (rangeJ x).mp h
    exact ne i hi x p
  · intro x h y k u v a p q ha hb'
    obtain rfl := diag x u p
    obtain rfl := diag y v q
    exact same ((rangeJ x).mp h) ((rangeJ y).mp k) ha hb'
  · intro a ha
    obtain ⟨i,hi,X,p,h⟩ := cov a ha
    have k := (rangeJ X).mpr ⟨i,hi,p⟩
    exact ⟨X,k,X,self X k,h⟩
  · intro x h y p
    obtain rfl := diag x y p
    exact (small ((rangeJ x).mp h)).2
  · intro z h
    obtain ⟨i,hi,X,_,_,rfl⟩ := graph z h
    exact ⟨i,hi,X,(rangeJ X).mpr ⟨i,hi,h⟩,rfl⟩
  · intro i hi
    obtain ⟨X,_,p⟩ := tot i hi
    exact ⟨X,(rangeJ X).mpr ⟨i,hi,p⟩,p⟩
  · intro i k X p q
    obtain ⟨l,hl,Y,_,_,e⟩ := graph _ p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨m,hm,Z,_,_,e⟩ := graph _ q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨a,ha⟩ := ne i hl X p
    exact disj i hl k hm X X a p q ha ha
  · exact fun X h => (rangeJ X).mp h
  · intro i hi x _ Y Z p q u
    obtain rfl := diag x Z u
    obtain rfl := uniq i x Y p q
    obtain ⟨T,ht',qt⟩ := tot i hi
    obtain rfl := uniq i x T p qt
    exact (OMA.partial_2 tw zw ht').1
