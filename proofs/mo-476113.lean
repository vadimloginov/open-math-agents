import OMAStatements.S_mo_476113
import Mathlib

-- Problem: mo-476113
-- Upstream: https://mathoverflow.net/questions/476113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476113
open OMA.S_mo_476113
variable {C : Cat} {F : FiberFunctor C} {R : RingData}
variable (S : EtaleFiberSite C F) (M : ModPresheaf C R)

theorem equivRel (D : EtaleFiberSite C F) : Equivalence (StalkRel (F := F) M) := by
  constructor
  · intro a
    exact ⟨_, a.y, C.id _, C.id _, F.map_id _ _, F.map_id _ _, rfl⟩
  · rintro a b ⟨Z,z,p,q,h,k,e⟩
    exact ⟨Z,z,q,p,k,h,e.symm⟩
  · rintro a b c ⟨Z,z,p,q,h,k,e⟩ ⟨U,u,f,g,i,j,d⟩
    obtain ⟨W,w,r,s,l,m,n⟩ := D.pullback q f z u (k.trans i.symm)
    refine ⟨W,w,C.comp r p,C.comp s g,?_,?_,?_⟩
    · rw [F.map_comp,l,h]
    · rw [F.map_comp,m,j]
    · rw [M.res_comp, e, ← M.res_comp, n, M.res_comp, d, ← M.res_comp]

def germ {X : C.Obj} (x : F.obj X) (t : M.obj X) : Stalk (F := F) M :=
  Quot.mk _ ⟨X,x,t⟩

theorem restrictG {X Y : C.Obj} (x : F.obj X) (y : F.obj Y)
    (f : C.Hom X Y) (h : F.map f x = y) (t : M.obj Y) :
    germ M x ((M.res f).toFun t) = germ M y t :=
  Quot.sound ⟨_,x,C.id _,f,F.map_id _ _,h,M.res_id _ _⟩

def sumRep (a b : GermRep (F := F) M) :=
  germ M (S.prodPt a.y b.y) ((M.mod _).add ((M.res S.fst).toFun a.t)
    ((M.res S.snd).toFun b.t))

theorem sumAt (a b : GermRep (F := F) M) {Z : C.Obj} (z : F.obj Z)
    (p : C.Hom Z a.Y) (q : C.Hom Z b.Y) (h : F.map p z = a.y) (k : F.map q z = b.y) :
    sumRep S M a b = germ M z ((M.mod _).add ((M.res p).toFun a.t) ((M.res q).toFun b.t)) := by
  have hp : F.map (S.pair p q) z = S.prodPt a.y b.y := by
    apply S.prodPt_uniq
    · rw [← F.map_comp,S.pair_fst,h]
    · rw [← F.map_comp,S.pair_snd,k]
  unfold sumRep
  rw [← restrictG M z _ _ hp, (M.res _).map_add, ← M.res_comp, ← M.res_comp,
    S.pair_fst,S.pair_snd]

theorem sumCompat (a b c d : GermRep (F := F) M)
    (h : StalkRel M a c) (k : StalkRel M b d) : sumRep S M a b = sumRep S M c d := by
  obtain ⟨Z,z,p,q,i,j,e⟩ := h
  obtain ⟨W,w,f,g,l,m,u⟩ := k
  rw [sumAt S M a b (S.prodPt z w) (C.comp S.fst p) (C.comp S.snd f)
        (by rw [F.map_comp,S.prodPt_fst,i]) (by rw [F.map_comp,S.prodPt_snd,l]),
      sumAt S M c d (S.prodPt z w) (C.comp S.fst q) (C.comp S.snd g)
        (by rw [F.map_comp,S.prodPt_fst,j]) (by rw [F.map_comp,S.prodPt_snd,m])]
  simp only [M.res_comp,e,u]

def plus : Stalk (F := F) M → Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift (fun a => Quot.lift (sumRep S M a)
    (fun b d k => sumCompat S M a b a d ((equivRel M S).refl a) k))
    (fun a c h => funext fun x => Quot.inductionOn x fun b =>
      sumCompat S M a b c b h ((equivRel M S).refl b))

theorem plusG {X : C.Obj} (x : F.obj X) (t u : M.obj X) :
    plus S M (germ M x t) (germ M x u) = germ M x ((M.mod X).add t u) := by
  exact (sumAt S M ⟨X,x,t⟩ ⟨X,x,u⟩ x (C.id _) (C.id _) (F.map_id _ _) (F.map_id _ _)).trans
    (by simp only [M.res_id])

theorem single (P : Stalk (F := F) M → Prop)
    (h : ∀ X (x : F.obj X) t, P (germ M x t)) (a) : P a :=
  Quot.inductionOn a fun r => h _ r.y r.t

theorem two (D : EtaleFiberSite C F) (P : Stalk (F := F) M → Stalk (F := F) M → Prop)
    (h : ∀ X (x : F.obj X) t u, P (germ M x t) (germ M x u)) (a b) : P a b := by
  induction a using single M with
  | h X x t =>
    induction b using single M with
    | h Y y u =>
      rw [← restrictG M _ _ _ (D.prodPt_fst x y), ← restrictG M _ y _ (D.prodPt_snd x y)]
      apply h

theorem three (D : EtaleFiberSite C F)
    (P : Stalk (F := F) M → Stalk (F := F) M → Stalk (F := F) M → Prop)
    (h : ∀ X (x : F.obj X) t u v, P (germ M x t) (germ M x u) (germ M x v))
    (a b c) : P a b c := by
  induction a, b using two M D with
  | h X x t u =>
    induction c using single M with
    | h Y y v =>
      rw [← restrictG M _ _ _ (D.prodPt_fst x y) t, ← restrictG M _ _ _ (D.prodPt_fst x y) u,
        ← restrictG M _ _ _ (D.prodPt_snd x y) v]
      apply h

def liftG (N : ModPresheaf C R) (σ : Pi1 F) (f : ∀ X, M.obj X → N.obj X)
    (hf : ∀ {X Y} (p : C.Hom X Y) t, (N.res p).toFun (f Y t) = f X ((M.res p).toFun t)) :
    Stalk (F := F) M → Stalk (F := F) N :=
  Quot.lift (fun a : GermRep (F := F) M => germ N (σ.app _ a.y) (f _ a.t)) (by
    rintro a b ⟨Z,z,p,q,h,k,e⟩
    apply Quot.sound
    exact ⟨Z,σ.app _ z,p,q,(σ.naturality p z).trans (congrArg _ h),
      (σ.naturality q z).trans (congrArg _ k),
      (hf p a.t).trans ((congrArg (f Z) e).trans (hf q b.t).symm)⟩)

theorem negMap {A B : Type} {L : ModStruct R A} {K : ModStruct R B}
    (f : ModHom L K) (x : A) : f.toFun (L.neg x) = K.neg (f.toFun x) := by
  have e : K.add (f.toFun (L.neg x)) (f.toFun x) = K.zero := by
    rw [← f.map_add,L.neg_add,f.map_zero]
  calc
    _ = K.add K.zero (f.toFun (L.neg x)) := (K.zero_add _).symm
    _ = _ := by rw [← K.neg_add (f.toFun x),K.add_assoc,K.add_comm (f.toFun x),e,
                    K.add_comm,K.zero_add]

def opposite (G : FiberFunctor C) :=
  liftG M M (pi1Id G) (fun X => (M.mod X).neg) (fun p t => negMap (M.res p) t)

def scale (G : FiberFunctor C) (r : R.Carrier) :=
  liftG M M (pi1Id G) (fun X => (M.mod X).smul r) (fun p t => (M.res p).map_smul r t)

theorem scaleG {X : C.Obj} (x : F.obj X) (r : R.Carrier) (t : M.obj X) :
    scale M F r (germ M x t) = germ M x ((M.mod X).smul r t) := rfl

def origin := germ M S.basePt (M.mod _).zero

theorem zeroG {X : C.Obj} (x : F.obj X) : origin S M = germ M x (M.mod _).zero := by
  unfold origin
  rw [← restrictG M _ _ _ (S.prodPt_fst S.basePt x),
      ← restrictG M _ x _ (S.prodPt_snd S.basePt x), (M.res _).map_zero, (M.res _).map_zero]

def moduleG : ModStruct R (Stalk (F := F) M) where
  zero := origin S M
  add := plus S M
  neg := opposite M F
  smul := scale M F
  add_assoc := three M S _ (by
    intro X x t u v
    simp only [plusG,(M.mod X).add_assoc])
  add_comm := two M S _ (by
    intro X x t u
    rw [plusG,plusG,(M.mod X).add_comm])
  zero_add := single M _ (by
    intro X x t
    rw [zeroG S M x,plusG,(M.mod X).zero_add])
  neg_add := single M _ (by
    intro X x t
    change plus S M (germ M x ((M.mod X).neg t)) (germ M x t) = origin S M
    rw [plusG,(M.mod X).neg_add,zeroG S M x])
  one_smul := single M _ (by
    intro X x t
    rw [scaleG,(M.mod X).one_smul])
  mul_smul r s := single M _ (by
    intro X x t
    simp only [scaleG,(M.mod X).mul_smul])
  smul_add r := two M S _ (by
    intro X x t u
    simp only [scaleG,plusG,(M.mod X).smul_add])
  add_smul r s := single M _ (by
    intro X x t
    simp only [scaleG,plusG,(M.mod X).add_smul])
  zero_smul := single M _ (by
    intro X x t
    rw [scaleG,(M.mod X).zero_smul,zeroG S M x])

variable {M} {N : ModPresheaf C R}

def induced (σ : Pi1 F) (φ : ModPresheafHom M N) :
    ModHom (moduleG S M) (moduleG S N) where
  toFun := liftG M N σ (fun X => (φ.app X).toFun) φ.naturality
  map_zero := by
    change germ N (σ.app _ S.basePt) ((φ.app _).toFun (M.mod _).zero) = origin S N
    rw [(φ.app _).map_zero, zeroG S N (σ.app _ S.basePt)]
  map_add := two M S _ (by
    intro X x t u
    let f := liftG M N σ (fun Y => (φ.app Y).toFun) φ.naturality
    change f (plus S M (germ M x t) (germ M x u)) =
      plus S N (germ N (σ.app X x) ((φ.app X).toFun t)) (germ N (σ.app X x) ((φ.app X).toFun u))
    rw [plusG,plusG,← (φ.app X).map_add]
    rfl)
  map_smul r := single M _ (by
    intro X x t
    change germ N (σ.app X x) ((φ.app X).toFun ((M.mod X).smul r t)) =
      germ N (σ.app X x) ((N.mod X).smul r ((φ.app X).toFun t))
    rw [(φ.app X).map_smul])

def action (A : ModPresheaf C R) (σ : Pi1 F) : ModHom (moduleG S A) (moduleG S A) :=
  induced S σ ⟨fun _ => ⟨id,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def evaluate (G : FiberFunctor C) (X : C.Obj) : RepStalk G X → G.obj X :=
  Quot.lift (fun a : RepGerm G X => G.map a.f a.y) (by
    rintro a b ⟨Z,z,p,q,h,k,e⟩
    rw [← h,← k,← G.map_comp,← G.map_comp,e])

def sectionG (G : FiberFunctor C) (X : C.Obj) (x : G.obj X) : RepStalk G X :=
  Quot.mk _ ⟨X,x,C.id X⟩

theorem retractG (G : FiberFunctor C) (X : C.Obj) (q : RepStalk G X) :
    sectionG G X (evaluate G X q) = q := by
  refine Quot.inductionOn q fun a => Quot.sound ?_
  exact ⟨_,a.y,a.f,C.id _,rfl,G.map_id _ _,(C.comp_id a.f).trans (C.id_comp a.f).symm⟩

end OMA.Aux_mo_476113

open OMA.S_mo_476113 OMA.Aux_mo_476113 in
theorem OMA.solution : type_of% @OMA.S_mo_476113.main := by
  intro C F S R
  constructor
  · refine ⟨moduleG S, action S, fun M => equivRel M S, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro M x
      exact Quot.inductionOn x fun _ => rfl
    · intro M σ τ x
      exact Quot.inductionOn x fun _ => rfl
    · intro M σ x
      refine Quot.inductionOn x fun a => ?_
      change germ M (σ.inv _ (σ.app _ a.y)) a.t = germ M a.y a.t ∧
        germ M (σ.app _ (σ.inv _ a.y)) a.t = germ M a.y a.t
      rw [σ.inv_app,σ.app_inv]
      exact ⟨rfl,rfl⟩
    · intro M N φ
      refine ⟨induced S (pi1Id F) φ, fun _ => rfl, ?_⟩
      intro σ x
      exact Quot.inductionOn x fun _ => rfl
  · intro X
    refine ⟨evaluate F X, sectionG F X, fun σ q => sectionG F X (σ.app X (evaluate F X q)),
      fun _ => rfl, F.map_id X, retractG F X, ?_, fun _ _ => F.map_id X _⟩
    intro σ a
    change sectionG F X (σ.app X (F.map a.f a.y)) = _
    rw [← σ.naturality]
    exact retractG F X (Quot.mk _ ⟨a.Y,σ.app _ a.y,a.f⟩)
