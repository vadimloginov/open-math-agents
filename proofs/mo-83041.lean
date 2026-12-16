import OMAStatements.S_mo_83041
import Mathlib

-- Problem: mo-83041
-- Upstream: https://mathoverflow.net/questions/83041
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_83041
open OMA.S_mo_83041
variable {C B : GrothAbCat} {I : DirectedPoset}

lemma zfp (C : GrothAbCat) : IsFinitelyPresented C C.cat.zeroObj := by
  intro J D Y c _
  constructor
  · intro f
    exact ⟨J.base, C.cat.zeroMor _ _, (C.cat.zero_unique_from _).trans
      (C.cat.zero_unique_from f).symm⟩
  · intro i a b _
    exact ⟨i, J.le_refl i, (C.cat.zero_unique_from _).trans (C.cat.zero_unique_from _).symm⟩

lemma bext {A : AbCat} {X Y Z : A.Obj} {a b : A.Hom (A.biprod X Y) Z}
    (l : A.comp a (A.inl X Y) = A.comp b (A.inl X Y))
    (r : A.comp a (A.inr X Y) = A.comp b (A.inr X Y)) : a = b := by
  rw [← A.comp_id a, ← A.comp_id b, ← A.biprod_id, A.comp_add, A.comp_add,
    ← A.comp_assoc, ← A.comp_assoc, l, r, A.comp_assoc, A.comp_assoc]

lemma bfp (X Y : C.cat.Obj) (hx : IsFinitelyPresented C X) (hy : IsFinitelyPresented C Y) :
    IsFinitelyPresented C (C.cat.biprod X Y) := by
  intro J D Z c hc
  constructor
  · intro f
    obtain ⟨i,a,ha⟩ := (hx J D Z c hc).1 (C.cat.comp f (C.cat.inl X Y))
    obtain ⟨j,b,hb⟩ := (hy J D Z c hc).1 (C.cat.comp f (C.cat.inr X Y))
    refine ⟨J.upper i j, C.cat.addMor
      (C.cat.comp (C.cat.comp (D.map (J.le_upper_left i j)) a) (C.cat.fst X Y))
      (C.cat.comp (C.cat.comp (D.map (J.le_upper_right i j)) b) (C.cat.snd X Y)), ?_⟩
    rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc, c.comm, ha,
      ← C.cat.comp_assoc (c.inj _), ← C.cat.comp_assoc (c.inj _), c.comm, hb,
      C.cat.comp_assoc, C.cat.comp_assoc, ← C.cat.comp_add, C.cat.biprod_id, C.cat.comp_id]
  · intro i a b e
    have step {W} (hw : IsFinitelyPresented C W) (u : C.cat.Hom W (C.cat.biprod X Y)) :
        ∃ j, ∃ h : J.le i j, ∀ k (p : J.le j k),
          C.cat.comp (C.cat.comp (D.map (J.le_trans h p)) a) u =
          C.cat.comp (C.cat.comp (D.map (J.le_trans h p)) b) u := by
      obtain ⟨j,h,q⟩ := (hw J D Z c hc).2 i (C.cat.comp a u) (C.cat.comp b u)
        (by rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, e])
      refine ⟨j,h,fun k p => ?_⟩
      simp only [← D.map_comp h p, C.cat.comp_assoc, q]
    obtain ⟨j,h,l⟩ := step hx (C.cat.inl X Y)
    obtain ⟨k,g,r⟩ := step hy (C.cat.inr X Y)
    exact ⟨_, J.le_trans h (J.le_upper_left j k),
      bext (l _ (J.le_upper_left j k)) (r _ (J.le_upper_right j k))⟩

lemma cfp {Q P : C.cat.Obj} (u : C.cat.Hom Q P)
    (hq : IsFinitelyPresented C Q) (hp : IsFinitelyPresented C P) :
    IsFinitelyPresented C (C.cat.cokerObj u) := by
  intro J D Z c hc
  constructor
  · intro f
    obtain ⟨i,a,ha⟩ := (hp J D Z c hc).1 (C.cat.comp f (C.cat.cokerProj u))
    obtain ⟨j,h,e⟩ := (hq J D Z c hc).2 i (C.cat.comp a u) (C.cat.zeroMor _ _)
      (by rw [← C.cat.comp_assoc, ha, C.cat.comp_assoc, C.cat.coker_comp,
        C.cat.comp_zero, C.cat.comp_zero])
    rw [← C.cat.comp_assoc, C.cat.comp_zero] at e
    refine ⟨j, C.cat.cokerDesc u _ e, C.cat.cokerProj_epi u _ _ ?_⟩
    rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc, c.comm, ha]
  · intro i a b e
    obtain ⟨j,h,q⟩ := (hp J D Z c hc).2 i (C.cat.comp a (C.cat.cokerProj u))
      (C.cat.comp b (C.cat.cokerProj u)) (by rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, e])
    exact ⟨j,h,C.cat.cokerProj_epi u _ _ (by rw [C.cat.comp_assoc, C.cat.comp_assoc, q])⟩

lemma pfp (h : NoetherianApprox C B) (A) (ha : IsFinitelyPresented B A) :
    IsFinitelyPresented C (h.pullObj A) := by
  intro J D Z c hc
  have t := ha J _ _ _ (h.push_preserves_colim D c hc)
  have nat {X Y} (u : C.cat.Hom X Y) (f : C.cat.Hom (h.pullObj A) X) :
      B.cat.comp (h.pushMap u) (h.adjTo f) = h.adjTo (C.cat.comp u f) := by
    rw [← h.adj_right_inv (B.cat.comp _ _), h.adj_nat_right, h.adj_left_inv]
  constructor
  · intro f
    obtain ⟨i,a,e⟩ := t.1 (h.adjTo f)
    refine ⟨i,h.adjFrom a,?_⟩
    rw [← h.adj_nat_right, show B.cat.comp (h.pushMap (c.inj i)) a = h.adjTo f from e,
      h.adj_left_inv]
  · intro i a b e
    obtain ⟨j,p,q⟩ := t.2 i (h.adjTo a) (h.adjTo b)
      ((nat (c.inj i) a).trans ((congrArg h.adjTo e).trans (nat (c.inj i) b).symm))
    change B.cat.comp (h.pushMap (D.map p)) _ = B.cat.comp (h.pushMap (D.map p)) _ at q
    rw [nat, nat] at q
    exact ⟨j,p,by simpa only [h.adj_left_inv] using congrArg h.adjFrom q⟩

lemma cover (h : NoetherianApprox C B) (hb : IsLocallyFinitelyPresentable B)
    (X : C.cat.Obj) :
    ∃ (J : DirectedPoset) (D : DirectedDiagram C.cat J) (Y : C.cat.Obj)
      (c : Cocone D Y) (e : C.cat.Hom Y X), IsColimitCocone D c ∧
        (∀ i, IsFinitelyPresented C (D.obj i)) ∧ IsEpi C.cat e := by
  obtain ⟨J,F,v,hf,hv⟩ := hb (h.pushObj X)
  let D : DirectedDiagram C.cat J :=
    { obj := fun i => h.pullObj (F.obj i)
      map := fun p => h.pullMap (F.map p)
      map_id := fun i => by rw [F.map_id, h.pull_id]
      map_comp := fun p q => by rw [← h.pull_comp, F.map_comp] }
  let c : Cocone D (h.pullObj (h.pushObj X)) :=
    { inj := fun i => h.pullMap (v.inj i)
      comm := fun p => by change C.cat.comp _ (h.pullMap _) = _
                          rw [← h.pull_comp, v.comm] }
  refine ⟨J,D,_,c,_,?_,fun i => pfp h _ (hf i),h.counit_epi X⟩
  intro Z w
  have nat {A A'} (u : B.cat.Hom A A') (f : C.cat.Hom (h.pullObj A') Z) :
      B.cat.comp (h.adjTo f) u = h.adjTo (C.cat.comp f (h.pullMap u)) := by
    rw [← h.adj_right_inv (B.cat.comp _ _), h.adj_nat_left, h.adj_left_inv]
  let s : Cocone F (h.pushObj Z) :=
    { inj := fun i => h.adjTo (w.inj i)
      comm := fun p => (nat (F.map p) _).trans (congrArg h.adjTo (w.comm p)) }
  obtain ⟨⟨a,ha⟩,hu⟩ := hv _ s
  constructor
  · refine ⟨h.adjFrom a,fun i => ?_⟩
    change C.cat.comp _ (h.pullMap (v.inj i)) = _
    rw [← h.adj_nat_left, ha]
    exact h.adj_left_inv _
  · intro a b ea eb
    have eq := hu (h.adjTo a) (h.adjTo b)
      (fun i => (nat _ a).trans (congrArg h.adjTo (ea i)))
      (fun i => (nat _ b).trans (congrArg h.adjTo (eb i)))
    simpa only [h.adj_left_inv] using congrArg h.adjFrom eq

lemma quotientExists {T : Type} {P : C.cat.Obj} (hp : IsFinitelyPresented C P)
    (Q : T → C.cat.Obj) (hq : ∀ t, IsFinitelyPresented C (Q t))
    (s : Finset T) (r : ∀ t ∈ s, C.cat.Hom (Q t) P) :
    ∃ (L : C.cat.Obj) (p : C.cat.Hom P L), IsFinitelyPresented C L ∧ IsEpi C.cat p ∧
      (∀ t (ht : t ∈ s), C.cat.comp p (r t ht) = C.cat.zeroMor _ _) ∧
      ∀ (Z) (f : C.cat.Hom P Z),
        (∀ t (ht : t ∈ s), C.cat.comp f (r t ht) = C.cat.zeroMor _ _) →
        ∃ g, C.cat.comp g p = f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨P,C.cat.id P,hp,?_,by simp,fun _ f _ => ⟨f,C.cat.comp_id _⟩⟩
    intro Z a b e
    rwa [C.cat.comp_id, C.cat.comp_id] at e
  | @insert a s _ ih =>
    obtain ⟨L,p,hl,ep,k,d⟩ := ih (fun t ht => r t (Finset.mem_insert_of_mem ht))
    let u := C.cat.comp p (r a (Finset.mem_insert_self _ _))
    refine ⟨_,C.cat.comp (C.cat.cokerProj u) p,cfp u (hq a) hl,?_,?_,?_⟩
    · intro Z b c e
      apply C.cat.cokerProj_epi u
      apply ep
      rwa [C.cat.comp_assoc, C.cat.comp_assoc]
    · intro t ht
      rw [C.cat.comp_assoc]
      rcases Finset.mem_insert.mp ht with h | h
      · subst t
        exact C.cat.coker_comp u
      · rw [k t h, C.cat.comp_zero]
    · intro Z f hf
      obtain ⟨g,hg⟩ := d Z f (fun t ht => hf t (Finset.mem_insert_of_mem ht))
      have e : C.cat.comp g u = C.cat.zeroMor _ _ := by
        unfold u
        rw [← C.cat.comp_assoc,hg,hf]
      exact ⟨C.cat.cokerDesc u g e,by rw [← C.cat.comp_assoc,C.cat.cokerDesc_proj,hg]⟩

structure Stage (I : DirectedPoset) (J : I.Idx → Type) where
  i : I.Idx
  s : Finset (Sigma J)
  valid : ∀ t ∈ s, I.le t.1 i

variable {J : I.Idx → Type}

abbrev emptyStage (J : I.Idx → Type) (i : I.Idx) : Stage I J := ⟨i,∅,by simp⟩

noncomputable abbrev stages (I : DirectedPoset) (J : I.Idx → Type) : DirectedPoset := by
  classical
  exact {
    Idx := Stage I J
    le := fun a b => I.le a.i b.i ∧ a.s ⊆ b.s
    base := emptyStage J I.base
    le_refl := fun a => ⟨I.le_refl _,Finset.Subset.refl _⟩
    le_trans := fun p q => ⟨I.le_trans p.1 q.1,Finset.Subset.trans p.2 q.2⟩
    upper := fun a b => ⟨I.upper a.i b.i,a.s ∪ b.s,fun t ht =>
      (Finset.mem_union.mp ht).elim
        (fun h => I.le_trans (a.valid t h) (I.le_upper_left _ _))
        (fun h => I.le_trans (b.valid t h) (I.le_upper_right _ _))⟩
    le_upper_left := fun _ _ => ⟨I.le_upper_left _ _,Finset.subset_union_left⟩
    le_upper_right := fun _ _ => ⟨I.le_upper_right _ _,Finset.subset_union_right⟩ }

lemma descend {X Y : C.cat.Obj} (D : DirectedDiagram C.cat I)
    (c : Cocone D Y) (hc : IsColimitCocone D c)
    (hd : ∀ i, IsFinitelyPresented C (D.obj i))
    (e : C.cat.Hom Y X) (he : IsEpi C.cat e)
    (Q : (Sigma J) → C.cat.Obj) (hq : ∀ t, IsFinitelyPresented C (Q t))
    (r : ∀ t, C.cat.Hom (Q t) (D.obj t.1))
    (kill : ∀ t, C.cat.comp (C.cat.comp e (c.inj t.1)) (r t) = C.cat.zeroMor _ _)
    (detect : ∀ (Z) (f : C.cat.Hom Y Z),
      (∀ t, C.cat.comp (C.cat.comp f (c.inj t.1)) (r t) = C.cat.zeroMor _ _) →
      C.cat.comp f (C.cat.kerInc e) = C.cat.zeroMor _ _) :
    ∃ (K : DirectedPoset) (F : DirectedDiagram C.cat K) (v : Cocone F X),
      (∀ i, IsFinitelyPresented C (F.obj i)) ∧ IsColimitCocone F v := by
  classical
  let K := stages I J
  choose L p hl ep k d using fun a : Stage I J =>
    quotientExists (hd a.i) Q hq a.s
      (fun t ht => C.cat.comp (D.map (a.valid t ht)) (r t))
  have maps (a b : Stage I J) (h : K.le a b) :
      ∃ g, C.cat.comp g (p a) = C.cat.comp (p b) (D.map h.1) := by
    apply d
    intro t ht
    rw [C.cat.comp_assoc, ← C.cat.comp_assoc (D.map _), D.map_comp]
    exact k b t (h.2 ht)
  choose m hm using maps
  let F : DirectedDiagram C.cat K :=
    { obj := L
      map := fun h => m _ _ h
      map_id := by
        intro a
        apply ep a
        rw [hm, D.map_id, C.cat.comp_id, C.cat.id_comp]
      map_comp := by
        intro a b l h g
        apply ep a
        rw [C.cat.comp_assoc,hm,← C.cat.comp_assoc,hm,hm,C.cat.comp_assoc,D.map_comp] }
  have legs (a : Stage I J) : ∃ g, C.cat.comp g (p a) = C.cat.comp e (c.inj a.i) := by
    apply d
    intro t ht
    rw [← C.cat.comp_assoc, C.cat.comp_assoc e, c.comm, kill]
  choose v hv using legs
  let w : Cocone F X :=
    { inj := v
      comm := by
        intro a b h
        change C.cat.comp (v b) (m a b h) = v a
        apply ep a
        rw [C.cat.comp_assoc,hm,← C.cat.comp_assoc,hv,hv,C.cat.comp_assoc,c.comm] }
  refine ⟨K,F,w,hl,?_⟩
  intro Z s
  have compat (a b : Stage I J) (h : K.le a b) :
      C.cat.comp (C.cat.comp (s.inj b) (p b)) (D.map h.1) =
        C.cat.comp (s.inj a) (p a) := by
    rw [C.cat.comp_assoc, ← hm a b h, ← C.cat.comp_assoc]
    exact congrArg (fun u => C.cat.comp u (p a)) (s.comm h)
  let u : Cocone D Z :=
    { inj := fun i => C.cat.comp (s.inj (emptyStage J i)) (p (emptyStage J i))
      comm := fun {i j} h => compat (emptyStage J i) (emptyStage J j)
        ⟨h,Finset.Subset.refl _⟩ }
  obtain ⟨⟨f,hf⟩,uniq⟩ := hc Z u
  have fac (a : Stage I J) : C.cat.comp f (c.inj a.i) = C.cat.comp (s.inj a) (p a) := by
    have q := compat (emptyStage J a.i) a ⟨I.le_refl _,Finset.empty_subset _⟩
    rw [D.map_id,C.cat.comp_id] at q
    exact (hf a.i).trans q.symm
  constructor
  · have z := detect Z f (by
      intro t
      let a : Stage I J := ⟨t.1,{t},by
        intro b hb
        obtain rfl := Finset.mem_singleton.mp hb
        exact I.le_refl _⟩
      have q := k a t (Finset.mem_singleton_self _)
      rw [D.map_id,C.cat.id_comp] at q
      rw [fac a,C.cat.comp_assoc,q,C.cat.comp_zero])
    obtain ⟨g,hg⟩ := C.cat.epi_desc_of_ker e he f z
    refine ⟨g,fun a => ep a _ _ ?_⟩
    change C.cat.comp (C.cat.comp g (v a)) (p a) = _
    rw [C.cat.comp_assoc,hv,← C.cat.comp_assoc,hg,fac]
  · have lift (g : C.cat.Hom X Z) (hg : ∀ a, C.cat.comp g (w.inj a) = s.inj a) :
        ∀ i, C.cat.comp (C.cat.comp g e) (c.inj i) = u.inj i := by
      intro i
      let a := emptyStage J i
      rw [C.cat.comp_assoc, ← hv a, ← C.cat.comp_assoc]
      exact congrArg (fun b => C.cat.comp b (p a)) (hg a)
    exact fun g l hg hl' => he _ _ (uniq _ _ (lift g hg) (lift l hl'))

lemma lfp (h : NoetherianApprox C B) (hb : IsLocallyFinitelyPresentable B) :
    IsLocallyFinitelyPresentable C := by
  intro X
  obtain ⟨I,D,Y,c,e,hc,hd,he⟩ := cover h hb X
  choose J F W v g hv hf hg using fun i => cover h hb (C.cat.kerObj (C.cat.comp e (c.inj i)))
  refine descend (J := fun i => (J i).Idx) D c hc hd e he
    (fun t => (F t.1).obj t.2) (fun t => hf t.1 t.2)
    (fun t => C.cat.comp (C.cat.kerInc (C.cat.comp e (c.inj t.1)))
      (C.cat.comp (g t.1) ((v t.1).inj t.2))) ?_ ?_
  · intro t
    rw [← C.cat.comp_assoc,C.cat.ker_comp,C.cat.zero_comp]
  · intro Z f z
    apply C.ab5_ker_jointly_epi D c hc
    intro i
    apply hg i
    let s : Cocone (F i) Z :=
      { inj := fun _ => C.cat.zeroMor _ _
        comm := fun _ => C.cat.zero_comp _ }
    apply (hv i Z s).2
    · intro j
      simp only [C.cat.comp_assoc]
      simpa only [C.cat.comp_assoc] using z ⟨i,j⟩
    · intro j
      rw [C.cat.zero_comp,C.cat.zero_comp]

def trivialCat : AbCat where
  Obj := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  zeroMor := fun _ _ => ()
  addMor := fun _ _ => ()
  negMor := fun _ => ()
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_assoc := fun _ _ _ => rfl
  add_neg := fun _ => rfl
  comp_zero := fun _ => rfl
  zero_comp := fun _ => rfl
  comp_add := fun _ _ _ => rfl
  add_comp := fun _ _ _ => rfl
  zeroObj := PUnit.unit
  zero_unique_from := fun _ => rfl
  zero_unique_to := fun _ => rfl
  biprod := fun _ _ => PUnit.unit
  inl := fun _ _ => ()
  inr := fun _ _ => ()
  fst := fun _ _ => ()
  snd := fun _ _ => ()
  fst_inl := fun _ _ => rfl
  fst_inr := fun _ _ => rfl
  snd_inl := fun _ _ => rfl
  snd_inr := fun _ _ => rfl
  biprod_id := fun _ _ => rfl
  kerObj := fun _ => PUnit.unit
  kerInc := fun _ => ()
  ker_comp := fun _ => rfl
  kerLift := fun _ _ _ => ()
  kerInc_lift := fun _ _ _ => rfl
  kerInc_mono := fun _ _ _ _ => rfl
  cokerObj := fun _ => PUnit.unit
  cokerProj := fun _ => ()
  coker_comp := fun _ => rfl
  cokerDesc := fun _ _ _ => ()
  cokerDesc_proj := fun _ _ _ => rfl
  cokerProj_epi := fun _ _ _ _ => rfl
  epi_desc_of_ker := fun _ _ _ _ => ⟨(),rfl⟩

lemma trivialColim (D : DirectedDiagram trivialCat I) {Y} (c : Cocone D Y) :
    IsColimitCocone D c :=
  fun _ _ => ⟨⟨(),fun _ => rfl⟩,fun _ _ _ _ => rfl⟩

def G : GrothAbCat where
  cat := trivialCat
  colimObj := fun _ => PUnit.unit
  colimCocone := fun _ => ⟨fun _ => (),fun _ => rfl⟩
  colim_isColimit := fun D => trivialColim D _
  ab5_ker_jointly_epi := by intros; rfl

def approx : NoetherianApprox G G where
  pullObj := id
  pullMap := fun f => f
  pull_id := fun _ => rfl
  pull_comp := fun _ _ => rfl
  pushObj := id
  pushMap := fun f => f
  push_id := fun _ => rfl
  push_comp := fun _ _ => rfl
  adjTo := fun f => f
  adjFrom := fun f => f
  adj_left_inv := fun _ => rfl
  adj_right_inv := fun _ => rfl
  adj_nat_right := fun _ _ => rfl
  adj_nat_left := fun _ _ => rfl
  counit_epi := by intros; intro Z a b _; rfl
  push_preserves_colim := by intros; apply trivialColim

lemma trivialLfp : IsLocallyFinitelyPresentable G := by
  intro X
  let K : DirectedPoset := ⟨Unit,fun _ _ => True,(),fun _ => trivial,
    fun _ _ => trivial,fun _ _ => (),fun _ _ => trivial,fun _ _ => trivial⟩
  let D : DirectedDiagram G.cat K := ⟨fun _ => X,fun _ => (),fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨K,D,⟨fun _ => (),fun _ => rfl⟩,fun _ => zfp G,trivialColim _ _⟩

def ringWitness : NonNoetherianRing where
  carrier := ℕ → Bool
  zero := fun _ => false
  one := fun _ => true
  add := fun a b i => xor (a i) (b i)
  mul := fun a b i => a i && b i
  ideal := fun n a => ∀ i ≥ n, a i = false
  ideal_zero := fun _ _ _ => rfl
  ideal_add := by
    intro n a b ha hb i hi
    change xor (a i) (b i) = false
    rw [ha i hi,hb i hi]
    rfl
  ideal_mul := by
    intro n r a ha i hi
    simp [ha i hi]
  ideal_mono := fun _ _ ha i hi => ha i (Nat.le_of_succ_le hi)
  ideal_strict := by
    intro n
    refine ⟨fun i => decide (i = n),?_,?_⟩
    · intro i hi
      simp [show i ≠ n by omega]
    · intro h
      simpa using h n (Nat.le_refl n)

end OMA.Aux_mo_83041

open OMA.Aux_mo_83041

theorem OMA.solution : type_of% @OMA.S_mo_83041.main := by
  refine ⟨fun C => ⟨zfp C,bfp,fun u => cfp u⟩,?_,
    ⟨ringWitness,G,G,approx,trivialLfp,trivialLfp⟩⟩
  intro C B h
  refine ⟨pfp h,lfp h,?_⟩
  intro hb X hx
  obtain ⟨I,D,c,hf,hc⟩ := lfp h hb X
  obtain ⟨i,hi⟩ := hx I D c hc
  exact ⟨_,_,hf i,hi⟩
