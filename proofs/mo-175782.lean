import OMAStatements.S_mo_175782
import Mathlib

-- Problem: mo-175782
-- Upstream: https://mathoverflow.net/questions/175782
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_175782
namespace OMA.Aux_mo_175782
variable {C D : SmallCat} {Y : Presheaf C} (X : SimplicialPresheaf C)
variable {S B T : SimplicialSet}

lemma extH {Z : Presheaf C} {a b : PShHom Y Z} (h : ∀ c y, a.app c y = b.app c y) : a = b := by
  cases a; cases b; congr 1; exact funext fun c => funext (h c)

lemma compat (f : SimplicialMap S B) {n} {k : Fin (n+2)} {fs}
    (h : HornCompat S k fs) : HornCompat B k (fun i hi => f.map n (fs i hi)) := by
  cases n with
  | zero => trivial
  | succ m =>
    intro i j e a b
    rw [← f.map_face, ← f.map_face, h i j e a b]

lemma transfer (e : IsSimplicialIso S B) (h : IsKanComplex B) : IsKanComplex S := by
  obtain ⟨f,g,l,_⟩ := e
  intro n k fs hc
  obtain ⟨x,hx⟩ := h n k _ (compat f hc)
  exact ⟨g.map _ x, fun i hi => (g.map_face i x).symm.trans
    ((congrArg (g.map n) (hx i hi)).trans (l _ _))⟩

structure Free (Y : Presheaf C) {I : Type} (c : I → C.Obj) where
  gen : ∀ i, Y.obj (c i)
  dec : ∀ a, Y.obj a → Σ i, C.Hom a (c i)
  left : ∀ a y, Y.map (dec a y).2 (gen (dec a y).1) = y
  right : ∀ a i (f : C.Hom a (c i)), dec a (Y.map f (gen i)) = ⟨i,f⟩

variable {I : Type} {c : I → C.Obj} (F : Free Y c)
include F in
lemma decMap {a b} (u : C.Hom a b) (y : Y.obj b) :
    F.dec a (Y.map u y) = ⟨(F.dec b y).1, C.comp u (F.dec b y).2⟩ := by
  have h := F.right a (F.dec b y).1 (C.comp u (F.dec b y).2)
  rw [Y.map_comp, F.left] at h
  exact h

def build (n : Nat) (x : ∀ i, (X.obj (c i)).obj n) (G : Free Y c) :
    PShHom Y (levelPresheaf X n) where
  app a y := (X.res (G.dec a y).2).map n (x (G.dec a y).1)
  naturality {a b} u y := by
    rw [decMap]
    exact (X.res_comp u _ n _).symm

lemma recover {n} (x : (NaiveMapSpace Y X).obj n) (G : Free Y c) :
    build X n (fun i => x.app _ (G.gen i)) G = x := by
  apply extH
  intro a y
  exact (x.naturality _ _).trans (congrArg (x.app a) (G.left a y))

include F in
lemma freeIso : IsSimplicialIso (NaiveMapSpace Y X) (ProdSSet I (fun i => X.obj (c i))) := by
  refine ⟨⟨fun _ x i => x.app _ (F.gen i), fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun n x => build X n x F, ?_, ?_⟩, fun _ x => recover X x F, ?_⟩
  · intro n j x
    exact extH fun a y => (X.res (F.dec a y).2).map_face j _
  · intro n j x
    exact extH fun a y => (X.res (F.dec a y).2).map_degen j _
  · intro n x
    funext i
    have h := F.right (c i) i (C.id _)
    rw [Y.map_id] at h
    change (X.res (F.dec _ (F.gen i)).2).map n (x (F.dec _ (F.gen i)).1) = x i
    rw [h]
    exact X.res_id _ _ _

include F in
lemma coneInv : ∃ inv : HoConePi0 Y X → Pi0 (NaiveMapSpace Y X),
    (∀ a, inv (naiveToHoConePi0 Y X a) = a) ∧
    (∀ b, naiveToHoConePi0 Y X (inv b) = b) := by
  let r := fun α : HoCone Y X => build X 0 (fun i => α.pt _ (F.gen i)) F
  have rel : ∀ α β, HoConeRel Y X α β → EdgeRel (NaiveMapSpace Y X) (r α) (r β) := by
    intro α β h
    obtain ⟨e,l,t,_⟩ := h
    refine ⟨build X 1 (fun i => e _ (F.gen i)) F, extH ?_, extH ?_⟩
    · intro a y
      exact ((X.res (F.dec a y).2).map_face 1 _).symm.trans
        (congrArg ((X.res (F.dec a y).2).map 0) (l _ _))
    · intro a y
      exact ((X.res (F.dec a y).2).map_face 0 _).symm.trans
        (congrArg ((X.res (F.dec a y).2).map 0) (t _ _))
  refine ⟨Quot.lift (fun α => Quot.mk _ (r α)) (fun α β h => Quot.sound (rel α β h)),
    Quot.ind (fun x => congrArg (Quot.mk _) (recover X x F)), Quot.ind ?_⟩
  intro α
  apply Quot.sound
  let e := fun a y => α.coh (F.dec a y).2 (F.gen (F.dec a y).1)
  refine ⟨e, fun a y => α.coh_src _ _, fun a y =>
    (α.coh_tgt _ _).trans (congrArg (α.pt a) (F.left a y)), ?_⟩
  intro a b u y
  refine ⟨(X.obj a).degen 0 (e a (Y.map u y)),
    α.coh2 u (F.dec b y).2 (F.gen (F.dec b y).1), ?_,
    (X.obj a).face_degen_eq_left 0 _, α.coh2_d2 _ _ _, ?_, ?_⟩
  · exact ((X.obj a).face_degen_gt (n := 0) 1 0 (by decide) _).trans
      (congrArg ((X.obj a).degen 0) (α.coh_src _ _))
  · exact (α.coh2_d0 _ _ _).trans (congrArg (α.coh u) (F.left b y))
  · refine ((X.obj a).face_degen_eq_right 0 _).trans ?_
    unfold e
    rw [decMap]
    exact (α.coh2_d1 _ _ _).symm

lemma single {a : C.Obj} (G : Free Y (fun _ : Unit => a)) :
    IsSimplicialIso (NaiveMapSpace Y X) (X.obj a) := by
  obtain ⟨f,g,l,r⟩ := freeIso X G
  exact ⟨⟨fun n x => f.map n x (), fun i x => congrFun (f.map_face i x) (),
    fun i x => congrFun (f.map_degen i x) ()⟩,
    ⟨fun n x => g.map n (fun _ => x), fun i x => g.map_face i (fun _ => x),
      fun i x => g.map_degen i (fun _ => x)⟩,
    l, fun n x => congrFun (r n (fun _ => x)) ()⟩

lemma prodKan (h : IsObjectwiseKan X) (d : I → C.Obj) :
    IsKanComplex (ProdSSet I (fun i => X.obj (d i))) := by
  intro n k fs hc
  have H := fun i => h (d i) n k _ (compat
    (S := ProdSSet I (fun i => X.obj (d i))) (B := X.obj (d i)) ⟨fun _ x => x i, fun _ _ => rfl, fun _ _ => rfl⟩ hc)
  exact ⟨fun i => Classical.choose (H i),
    fun j hj => funext fun i => Classical.choose_spec (H i) j hj⟩

lemma pullKan (f : SimplicialMap S T) (p : SimplicialMap B T)
    (h : IsKanComplex S) (hp : IsKanFibration p) : IsKanComplex (PullbackSSet f p) := by
  intro n k fs hc
  obtain ⟨s,hs⟩ := h n k _ (compat (S := PullbackSSet f p) (B := S)
    ⟨fun _ x => x.val.1, fun _ _ => rfl, fun _ _ => rfl⟩ hc)
  obtain ⟨b,hb,hb'⟩ := hp n k (f.map _ s) _ (compat (S := PullbackSSet f p) (B := B)
    ⟨fun _ x => x.val.2, fun _ _ => rfl, fun _ _ => rfl⟩ hc)
    (fun i hi => (fs i hi).property.symm.trans
      ((congrArg (f.map n) (hs i hi).symm).trans (f.map_face i s)))
  exact ⟨⟨(s,b),hb.symm⟩, fun i hi => Subtype.ext (Prod.ext (hs i hi) (hb' i hi))⟩

variable {z a b : C.Obj} (u : C.Hom z a) (v : C.Hom z b)
def takePair (n) (x : (NaiveMapSpace (PushoutRep C u v) X).obj n) :
    (PullbackSSet (X.res u) (X.res v)).obj n :=
  ⟨(x.app a (Quot.mk _ (.inl (C.id a))), x.app b (Quot.mk _ (.inr (C.id b)))), by
    refine (x.naturality u _).trans (Eq.trans (congrArg (x.app z) ?_) (x.naturality v _).symm)
    change Quot.mk (PushoutRel u v z) (.inl (C.comp u (C.id a))) =
      Quot.mk _ (.inr (C.comp v (C.id b)))
    have e := Quot.sound (PushoutRel.glue (u := u) (v := v) (C.id z))
    rw [C.id_comp, C.id_comp] at e
    rw [C.comp_id, C.comp_id]
    exact e⟩

def joinPair (n) (x : (PullbackSSet (X.res u) (X.res v)).obj n) :
    PShHom (PushoutRep C u v) (levelPresheaf X n) where
  app d := Quot.lift (Sum.elim (fun g : C.Hom d a => (X.res g).map n x.val.1)
    (fun g : C.Hom d b => (X.res g).map n x.val.2)) (by
      intro _ _ e
      cases e with
      | glue w =>
        exact (X.res_comp w u n _).trans
          ((congrArg ((X.res w).map n) x.property).trans (X.res_comp w v n _).symm))
  naturality f := Quot.ind (fun s => by
    cases s with
    | inl g => exact (X.res_comp f g n _).symm
    | inr g => exact (X.res_comp f g n _).symm)

lemma pushIso : IsSimplicialIso (NaiveMapSpace (PushoutRep C u v) X)
    (PullbackSSet (X.res u) (X.res v)) := by
  refine ⟨⟨takePair X u v, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨joinPair X u v, ?_, ?_⟩, ?_, fun n x =>
      Subtype.ext (Prod.ext (X.res_id a n _) (X.res_id b n _))⟩
  · intro n i x
    apply extH
    intro d
    apply Quot.ind
    rintro (g|g) <;> exact (X.res g).map_face i _
  · intro n i x
    apply extH
    intro d
    apply Quot.ind
    rintro (g|g) <;> exact (X.res g).map_degen i _
  · intro n x
    apply extH
    intro d
    apply Quot.ind
    rintro (g|g)
    · exact (x.naturality g (Quot.mk _ (.inl (C.id a)))).trans
        (congrArg (x.app d) (congrArg (Quot.mk _) (congrArg Sum.inl (C.comp_id g))))
    · exact (x.naturality g (Quot.mk _ (.inr (C.id b)))).trans
        (congrArg (x.app d) (congrArg (Quot.mk _) (congrArg Sum.inr (C.comp_id g))))

variable {f : SimplicialMap S T} {p : SimplicialMap B T} (hp : IsKanFibration p)
include hp
lemma liftEnd (w : HoPullbackObj f p) :
    ∃ e, p.map 1 e = w.edge ∧ B.face 0 e = w.x := by
  obtain ⟨e,h,l⟩ := hp 0 1 w.edge (fun _ _ => w.x) trivial (by
    intro i hi
    have : i = 0 := by revert hi; revert i; decide
    subst i; exact w.tgt.symm)
  exact ⟨e,h,l 0 (by decide)⟩

lemma triA (t : T.obj 2) (x y : B.obj 1) (h : B.face 0 x = B.face 1 y)
    (hx : p.map 1 x = T.face 2 t) (hy : p.map 1 y = T.face 0 t) :
    ∃ e, p.map 1 e = T.face 1 t ∧ B.face 1 e = B.face 1 x ∧ B.face 0 e = B.face 0 y := by
  obtain ⟨q,hq,l⟩ := hp 1 1 t (fun i _ => if i = 0 then y else x) (by
    intro i j hij hi hj
    have ei : i = 0 := by revert hij hi hj; revert i j; decide
    have ej : j = 1 := by revert hij hi hj; revert i j; decide
    subst i; subst j; exact h) (by
    intro i hi
    have : i = 0 ∨ i = 2 := by revert hi; revert i; decide
    rcases this with rfl|rfl
    · exact hy
    · exact hx)
  have a : B.face 2 q = x := l 2 (by decide)
  have b : B.face 0 q = y := l 0 (by decide)
  exact ⟨B.face 1 q, (p.map_face 1 q).trans (congrArg (T.face 1) hq),
    (B.face_face 1 1 (by decide) q).symm.trans (congrArg (B.face 1) a),
    (B.face_face 0 0 (by decide) q).trans (congrArg (B.face 0) b)⟩

lemma triB (t : T.obj 2) (x y : B.obj 1) (h : B.face 0 x = B.face 0 y)
    (hx : p.map 1 x = T.face 1 t) (hy : p.map 1 y = T.face 0 t) :
    ∃ e, p.map 1 e = T.face 2 t ∧ B.face 1 e = B.face 1 x ∧ B.face 0 e = B.face 1 y := by
  obtain ⟨q,hq,l⟩ := hp 1 2 t (fun i _ => if i = 0 then y else x) (by
    intro i j hij hi hj
    have ei : i = 0 := by revert hij hi hj; revert i j; decide
    have ej : j = 0 := by revert hij hi hj; revert i j; decide
    subst i; subst j; exact h) (by
    intro i hi
    have : i = 0 ∨ i = 1 := by revert hi; revert i; decide
    rcases this with rfl|rfl
    · exact hy
    · exact hx)
  have a : B.face 1 q = x := l 1 (by decide)
  have b : B.face 0 q = y := l 0 (by decide)
  exact ⟨B.face 2 q, (p.map_face 2 q).trans (congrArg (T.face 2) hq),
    (B.face_face 1 1 (by decide) q).trans (congrArg (B.face 1) a),
    (B.face_face 0 1 (by decide) q).trans (congrArg (B.face 1) b)⟩

lemma pullInv (f : SimplicialMap S T) :
    ∃ inv : HoPullbackPi0 f p → Pi0 (PullbackSSet f p),
      (∀ x, inv (strictToHoPullbackPi0 f p x) = x) ∧
      (∀ y, strictToHoPullbackPi0 f p (inv y) = y) := by
  let e := fun w : HoPullbackObj f p => Classical.choose (liftEnd hp w)
  have he : ∀ w, p.map 1 (e w) = w.edge ∧ B.face 0 (e w) = w.x :=
    fun w => Classical.choose_spec (liftEnd hp w)
  let r := fun w : HoPullbackObj f p =>
    (⟨(w.s, B.face 1 (e w)), ((p.map_face 1 (e w)).trans
      ((congrArg (T.face 1) (he w).1).trans w.src)).symm⟩ : (PullbackSSet f p).obj 0)
  have rel : ∀ w z, HoPullbackEdge f p w z → EdgeRel (PullbackSSet f p) (r w) (r z) := by
    intro w z h
    obtain ⟨s,x,t,q,hs,hs',hx,hx',a,b,c,d,k⟩ := h
    obtain ⟨y,hy,l,m⟩ := triA hp t (e w) x ((he w).2.trans hx.symm)
      ((he w).1.trans a.symm) b.symm
    obtain ⟨j,hj,g,i⟩ := triB hp q y (e z) (m.trans (hx'.trans (he z).2.symm))
      (hy.trans k) ((he z).1.trans d.symm)
    exact ⟨⟨(s,j),(hj.trans c).symm⟩, Subtype.ext (Prod.ext hs (g.trans l)),
      Subtype.ext (Prod.ext hs' i)⟩
  refine ⟨Quot.lift (fun w => Quot.mk _ (r w)) (fun w z h => Quot.sound (rel w z h)),
    Quot.ind ?_, Quot.ind ?_⟩
  · intro x
    let w : HoPullbackObj f p := ⟨x.val.1,x.val.2,T.degen 0 (f.map 0 x.val.1),
      T.face_degen_eq_right 0 _, (T.face_degen_eq_left 0 _).trans x.property⟩
    apply Quot.sound
    exact ⟨⟨(S.degen 0 x.val.1,e w),(f.map_degen 0 _).trans (he w).1.symm⟩,
      Subtype.ext (Prod.ext (S.face_degen_eq_right 0 _) rfl),
      Subtype.ext (Prod.ext (S.face_degen_eq_left 0 _) (he w).2)⟩
  · intro w
    apply Quot.sound
    have d := (T.face_degen_gt (n := 0) 1 0 (by decide) w.edge).trans
      (congrArg (T.degen 0) w.src)
    exact ⟨S.degen 0 w.s,e w,T.degen 0 w.edge,T.degen 0 w.edge,
      S.face_degen_eq_right 0 _, S.face_degen_eq_left 0 _, rfl, (he w).2,
      d, (T.face_degen_eq_left 0 _).trans (he w).1.symm,
      d.trans (f.map_degen 0 _).symm, T.face_degen_eq_left 0 _, rfl⟩
omit hp

lemma ordered {n} {k : Fin (n+2)} {fs : ∀ i : Fin (n+2), i ≠ k → Fin (n+1) → Bool}
    (h : HornCompat IndiscreteBool k fs) {i j : Fin (n+2)} (hi : i ≠ k) (hj : j ≠ k)
    (u v : Fin (n+1)) (e : coface i u = coface j v) (lt : i.val < j.val) :
    fs i hi u = fs j hj v := by
  have E := congrArg Fin.val e
  simp only [coface] at E
  cases n with
  | zero => split at E <;> split at E <;> dsimp only at E <;> omega
  | succ m =>
    let a : Fin (m+2) := ⟨i.val, by omega⟩
    let b : Fin (m+2) := ⟨j.val-1, by omega⟩
    have H : ∃ w : Fin (m+1), coface b w = u ∧ coface a w = v := by
      refine ⟨⟨if u.val < b.val then u.val else u.val-1, ?_⟩, ?_, ?_⟩
      all_goals
        try apply Fin.ext
        simp only [coface, a, b]
        split at E <;> split at E <;> dsimp only at E
        all_goals repeat (any_goals (split; all_goals try dsimp only at *))
        all_goals omega
    obtain ⟨w,r,s⟩ := H
    have ai : a.castSucc = i := rfl
    have bj : b.succ = j := Fin.ext (by simp only [b,Fin.val_succ]; omega)
    have L := congrFun (h a b (by dsimp [a,b]; omega)
      (ai.symm ▸ hi) (bj.symm ▸ hj)) w
    change fs b.succ _ (coface a w) = fs a.castSucc _ (coface b w) at L
    rw [s,r] at L
    simpa only [ai,bj] using L.symm

lemma boolKan : IsKanComplex IndiscreteBool := by
  intro n k fs h
  change ∀ i : Fin (n+2), i ≠ k → Fin (n+1) → Bool at fs
  refine ⟨fun t => @decide (∃ i hi u, coface i u = t ∧ fs i hi u = true)
    (Classical.propDecidable _), ?_⟩
  intro i hi
  funext u
  apply Bool.eq_iff_iff.mpr
  change (@decide (∃ j hj v, coface j v = coface i u ∧ fs j hj v = true) (Classical.propDecidable _) = true) ↔ _
  apply Iff.intro
  · intro l
    obtain ⟨j,hj,v,e,t⟩ := @of_decide_eq_true _ (Classical.propDecidable _) l
    have g : fs i hi u = fs j hj v := by
      by_cases a : i.val < j.val
      · exact ordered h hi hj u v e.symm a
      by_cases b : j.val < i.val
      · exact (ordered h hj hi v u e b).symm
      have : j = i := Fin.ext (by omega)
      subst j
      have : v = u := by
        apply Fin.ext
        have E := congrArg Fin.val e
        simp only [coface] at E
        split at E <;> split at E <;> dsimp only at E <;> omega
      subst v; rfl
    exact g.trans t
  · intro l
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨i,hi,u,rfl,l⟩

lemma full : IsFullyFaithful cospanToCone := by
  intro x y
  constructor
  · intro f g _
    cases f <;> cases g <;> rfl
  · intro h
    cases x <;> cases y <;> change ConeHom _ _ at h <;> dsimp [cospanToCone] at h <;>
      cases h
    all_goals first | exact ⟨CospanHom.id _,rfl⟩ | exact ⟨CospanHom.u,rfl⟩ | exact ⟨CospanHom.v,rfl⟩

lemma uniq : ∃ p : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v),
    ∀ q : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v), q = p := by
  let w : HoPullbackObj (CounterX.res CospanHom.u) (CounterX.res CospanHom.v) :=
    ⟨PUnit.unit,PUnit.unit,fun i => decide (i = 1),by
      funext i
      have : i = 0 := by revert i; decide
      subst i; rfl, by
      funext i
      have : i = 0 := by revert i; decide
      subst i; rfl⟩
  refine ⟨Quot.mk _ w, Quot.ind ?_⟩
  rintro ⟨s,x,e,l,r⟩
  have E : e = w.edge := by
    funext i
    have : i = 0 ∨ i = 1 := by revert i; decide
    rcases this with rfl|rfl
    · exact congrFun l 0
    · exact congrFun r 0
  subst e
  rfl

end OMA.Aux_mo_175782
open OMA.Aux_mo_175782

theorem OMA.solution : type_of% @OMA.S_mo_175782.main := by
  refine ⟨?_, ?_, ?_, ?_, full, ?_, ?_, uniq⟩
  · intro C X
    constructor
    · intro a
      exact single X ⟨fun _ => C.id a, fun _ y => ⟨(),y⟩,
        fun _ y => C.comp_id y, fun _ _ f => congrArg (Sigma.mk ()) (C.comp_id f)⟩
    · intro I c
      let F : Free (coprodRep C I c) c :=
        ⟨fun i => ⟨i,C.id _⟩, fun _ y => y,
          fun _ y => Sigma.ext rfl (heq_of_eq (C.comp_id y.2)),
          fun _ _ f => Sigma.ext rfl (heq_of_eq (C.comp_id f))⟩
      exact ⟨freeIso X F, fun h => transfer (freeIso X F) (prodKan X h c), coneInv X F⟩
  · intro C D k X d
    exact ⟨⟨fun _ x => x, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨fun _ x => x, fun _ _ => rfl, fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro C D k h X a
    let F : Free (restrictPSh k (yoneda D (k.obj a))) (fun _ : Unit => a) :=
      ⟨fun _ => D.id _, fun b y => ⟨(),Classical.choose ((h b a).2 y)⟩,
        fun b y => (D.comp_id _).trans (Classical.choose_spec ((h b a).2 y)), by
          intro b i f
          change (Sigma.mk () (Classical.choose ((h b a).2 (D.comp (k.map f) (D.id _)))) :
            Σ _ : Unit, C.Hom b a) = ⟨i,f⟩
          rw [D.comp_id]
          exact Sigma.ext rfl (heq_of_eq ((h b a).1 _ _ (Classical.choose_spec ((h b a).2 _))))⟩
    exact ⟨single X F,coneInv X F⟩
  · intro C z a b u v X
    exact ⟨pushIso X u v, fun h hp =>
      ⟨transfer (pushIso X u v) (pullKan _ _ (h a) hp), pullInv hp _⟩⟩
  · intro x
    cases x
    · exact boolKan
    all_goals intro n k fs h; exact ⟨PUnit.unit,fun _ _ => rfl⟩
  · intro n x
    have h := (x.naturality CospanHom.u ConeHom.ad).trans
      (x.naturality CospanHom.v ConeHom.bd).symm
    exact Bool.false_ne_true (congrFun h 0)
