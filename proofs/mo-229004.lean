import OMAStatements.S_mo_229004
import Mathlib

-- Problem: mo-229004
-- Upstream: https://mathoverflow.net/questions/229004
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped unitInterval


namespace OMA.Aux_mo_229004
open OMA.S_mo_229004
variable {X Y Z W : PointedSpace}

lemma me {f g : PointedMap X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  exact ContinuousMap.ext h

lemma eqc {f g : PointedMap X Y} :
    pointedClass f = pointedClass g ↔ PointedHomotopic f g :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma family (f g : PointedMap X Y) (F : I → PointedMap X Y)
    (hc : Continuous fun p : I × X.carrier => (F p.1).toFun p.2)
    (h0 : F 0 = f) (h1 : F 1 = g) : PointedHomotopic f g := by
  subst f g
  exact ⟨{ toFun := fun p => (F p.1).toFun p.2
           continuous_toFun := hc
           map_zero_left := fun _ => rfl
           map_one_left := fun _ => rfl
           prop' := by
             intro t x hx
             obtain rfl : x = X.pt := hx
             exact (F t).map_pt.trans (F 0).map_pt.symm }⟩

def slice {f g : PointedMap X Y}
    (H : f.toFun.HomotopyRel g.toFun {X.pt}) (t : I) : PointedMap X Y :=
  ⟨⟨fun x => H (t,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    (H.prop' t X.pt rfl).trans f.map_pt⟩

lemma pre {f g : PointedMap X Y} (h : PointedHomotopic f g) (k : PointedMap W X) :
    PointedHomotopic (f.comp k) (g.comp k) := by
  obtain ⟨H⟩ := h
  exact family _ _ (fun t => (slice H t).comp k)
    (H.continuous.comp (continuous_fst.prodMk (k.toFun.continuous.comp continuous_snd)))
    (me fun x => H.map_zero_left _) (me fun x => H.map_one_left _)

lemma post {f g : PointedMap X Y} (h : PointedHomotopic f g) (k : PointedMap Y Z) :
    PointedHomotopic (k.comp f) (k.comp g) :=
  eqc.mp (congrArg (postCompClass k) (eqc.mpr h))

lemma wc {f f' : PointedMap X Z} {g g' : PointedMap Y Z}
    (a : PointedHomotopic f f') (b : PointedHomotopic g g') :
    PointedHomotopic (wedgeCod f g) (wedgeCod f' g') := by
  obtain ⟨H⟩ := a
  obtain ⟨K⟩ := b
  refine family _ _ (fun t => wedgeCod (slice H t) (slice K t)) ?_
    (congrArg₂ wedgeCod (me (H.map_zero_left)) (me (K.map_zero_left)))
    (congrArg₂ wedgeCod (me (H.map_one_left)) (me (K.map_one_left)))
  let _ := wedgeSetoid X Y
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  let e : I × (X.carrier ⊕ Y.carrier) ≃ₜ _ := Homeomorph.prodSumDistrib
  apply e.symm.isQuotientMap.continuous_iff.mpr
  convert H.continuous.sumElim K.continuous using 1
  funext p
  cases p <;> rfl

lemma back (f : PointedMap (ReducedSusp Y) Z) : suspAdjFrom (suspAdjTo f) = f := by
  apply me
  intro x
  induction x using Quotient.inductionOn
  rfl

lemma forth (g : PointedMap Y (LoopSpacePt Z)) : suspAdjTo (suspAdjFrom g) = g := rfl

lemma pc {A : Type} [TopologicalSpace A] {B : Type} [TopologicalSpace B] {b : B} (f : A → Path b b) (h : Continuous fun p : A × I => f p.1 p.2) : Continuous f := by
  rw [continuous_induced_rng]
  exact ContinuousMap.continuous_of_continuous_uncurry _ h

lemma toH {f g : PointedMap (ReducedSusp Y) Z} (h : PointedHomotopic f g) :
    PointedHomotopic (suspAdjTo f) (suspAdjTo g) := by
  obtain ⟨H⟩ := h
  refine family _ _ (fun t => suspAdjTo (slice H t)) ?_
    (congrArg suspAdjTo (me H.map_zero_left)) (congrArg suspAdjTo (me H.map_one_left))
  apply pc
  exact (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))

lemma fromH {f g : PointedMap Y (LoopSpacePt Z)} (h : PointedHomotopic f g) :
    PointedHomotopic (suspAdjFrom f) (suspAdjFrom g) := by
  obtain ⟨H⟩ := h
  refine family _ _ (fun t => suspAdjFrom (slice H t)) ?_
    (congrArg suspAdjFrom (me H.map_zero_left)) (congrArg suspAdjFrom (me H.map_one_left))
  let _ := suspSetoid Y
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_eval.comp ((continuous_induced_dom.comp
    (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd))


lemma we {f g : PointedMap (WedgeSum X Y) Z}
    (l : f.comp (wedgeInl X Y) = g.comp (wedgeInl X Y))
    (r : f.comp (wedgeInr X Y) = g.comp (wedgeInr X Y)) : f = g := by
  apply me
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    cases x with
    | inl a => exact congrArg (fun m => PointedMap.toFun m a) l
    | inr b => exact congrArg (fun m => PointedMap.toFun m b) r

lemma mulNat (d : PointedMap X (WedgeSum X X)) (k : PointedMap Z W)
    (a b : PointedMap X Z) :
    k.comp ((wedgeCod a b).comp d) = (wedgeCod (k.comp a) (k.comp b)).comp d :=
  congrArg (fun m => PointedMap.comp m d)
    (show k.comp (wedgeCod a b) = wedgeCod (k.comp a) (k.comp b) from we rfl rfl)

def mag (C : CoHSpace X) : NaturalUnitalMagma X where
  mul Z := Quotient.lift₂ (fun a b => pointedClass ((wedgeCod a b).comp C.comul))
    fun _ _ _ _ h k => eqc.mpr (pre (wc h k) _)
  one_mul Z a := by
    induction a using Quotient.inductionOn with
    | _ a =>
      have e : wedgeCod (PointedMap.const X Z) a = a.comp (wedgeProj₂ X X) :=
        we (me fun _ => a.map_pt.symm) rfl
      change pointedClass ((wedgeCod _ a).comp C.comul) = _
      rw [e]
      exact eqc.mpr (post C.counit_right a)
  mul_one Z a := by
    induction a using Quotient.inductionOn with
    | _ a =>
      have e : wedgeCod a (PointedMap.const X Z) = a.comp (wedgeProj₁ X X) :=
        we rfl (me fun _ => a.map_pt.symm)
      change pointedClass ((wedgeCod a _).comp C.comul) = _
      rw [e]
      exact eqc.mpr (post C.counit_left a)
  natural k a b := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact congrArg pointedClass (mulNat C.comul k a b)

lemma recover (M : NaturalUnitalMagma X) (d : PointedMap X (WedgeSum X X))
    (hd : pointedClass d = M.mul _ (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))
    (a b : PointedMap X Z) :
    pointedClass ((wedgeCod a b).comp d) = M.mul Z (pointedClass a) (pointedClass b) := by
  exact (congrArg (postCompClass (wedgeCod a b)) hd).trans (M.natural _ _ _)

lemma makeC (M : NaturalUnitalMagma X) (d : PointedMap X (WedgeSum X X))
    (hd : pointedClass d = M.mul _ (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X))) :
    Nonempty (CoHSpace X) :=
  ⟨⟨d, eqc.mp ((recover M d hd (PointedMap.id X) (PointedMap.const X X)).trans
    (M.mul_one _ _)), eqc.mp ((recover M d hd (PointedMap.const X X) (PointedMap.id X)).trans
    (M.one_mul _ _))⟩⟩

lemma makeG (M : NaturalGroupStructure X) : Nonempty (HomotopyCoGroup X) := by
  obtain ⟨d,hd⟩ := Quotient.exists_rep
    (M.mul _ (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))
  obtain ⟨i,hi⟩ := Quotient.exists_rep (M.inv X (pointedClass (PointedMap.id X)))
  change pointedClass i = _ at hi
  have E := @recover X
  have R := fun {Z} (a b : PointedMap X Z) => E M.toNaturalUnitalMagma d hd a b
  refine ⟨⟨⟨d, eqc.mp ((R (PointedMap.id X) (PointedMap.const X X)).trans
    (M.mul_one _ _)), eqc.mp ((R (PointedMap.const X X) (PointedMap.id X)).trans
    (M.one_mul _ _))⟩, ?_, i, ?_, ?_⟩⟩
  · let a := wedgeInl X (WedgeSum X X)
    let b := (wedgeInr X (WedgeSum X X)).comp (wedgeInl X X)
    let c := (wedgeInr X (WedgeSum X X)).comp (wedgeInr X X)
    have l : (wedgeAssoc X X X).comp (wedgeMap d (PointedMap.id X)) =
        wedgeCod ((wedgeCod a b).comp d) c := we rfl rfl
    have r : wedgeMap (PointedMap.id X) d =
        wedgeCod a ((wedgeCod b c).comp d) := by
      refine we rfl ?_
      exact congrArg (fun m => PointedMap.comp m d)
        (show wedgeInr X (WedgeSum X X) = wedgeCod b c from we rfl rfl)
    apply eqc.mp
    change pointedClass (((wedgeAssoc X X X).comp (wedgeMap d (PointedMap.id X))).comp d) =
      pointedClass ((wedgeMap (PointedMap.id X) d).comp d)
    rw [l,r,R,R,R,R,M.mul_assoc]
  · have l : (wedgeFold X).comp (wedgeMap i (PointedMap.id X)) =
        wedgeCod i (PointedMap.id X) := we rfl rfl
    apply eqc.mp
    exact (congrArg (fun m => pointedClass (PointedMap.comp m d)) l).trans
      ((R i (PointedMap.id X)).trans (hi.symm ▸ M.inv_mul_cancel X (pointedClass (PointedMap.id X))))
  · have r : (wedgeFold X).comp (wedgeMap (PointedMap.id X) i) =
        wedgeCod (PointedMap.id X) i := we rfl rfl
    apply eqc.mp
    exact (congrArg (fun m => pointedClass (PointedMap.comp m d)) r).trans
      ((R (PointedMap.id X) i).trans (hi.symm ▸ M.mul_inv_cancel X (pointedClass (PointedMap.id X))))


def grp (C : HomotopyCoGroup X) : NaturalGroupStructure X where
  toNaturalUnitalMagma := mag C.toCoHSpace
  inv Z := Quotient.lift (fun a => pointedClass (a.comp C.coinv))
    fun _ _ h => eqc.mpr (pre h _)
  mul_assoc Z a b c := by
    induction a using Quotient.inductionOn with
    | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
    induction c using Quotient.inductionOn with
    | _ c =>
    let k := wedgeCod a (wedgeCod b c)
    let d := C.comul
    have l : (k.comp (wedgeAssoc X X X)).comp (wedgeMap d (PointedMap.id X)) =
        wedgeCod ((wedgeCod a b).comp d) c := by
      refine we ?_ rfl
      exact congrArg (fun m => PointedMap.comp m d)
        (show (k.comp (wedgeAssoc X X X)).comp (wedgeInl (WedgeSum X X) X) =
          wedgeCod a b from we rfl rfl)
    have r : k.comp (wedgeMap (PointedMap.id X) d) =
        wedgeCod a ((wedgeCod b c).comp d) := we rfl rfl
    change pointedClass ((wedgeCod ((wedgeCod a b).comp d) c).comp d) =
      pointedClass ((wedgeCod a ((wedgeCod b c).comp d)).comp d)
    rw [← l, ← r]
    exact eqc.mpr (post C.coassoc k)
  inv_mul_cancel Z a := by
    induction a using Quotient.inductionOn with
    | _ a =>
    have e : (a.comp (wedgeFold X)).comp (wedgeMap C.coinv (PointedMap.id X)) =
        wedgeCod (a.comp C.coinv) a := we rfl rfl
    change pointedClass ((wedgeCod (a.comp C.coinv) a).comp C.comul) = _
    rw [← e]
    exact (eqc.mpr (post C.coinv_left a)).trans
      (congrArg pointedClass (me fun _ => a.map_pt))
  mul_inv_cancel Z a := by
    induction a using Quotient.inductionOn with
    | _ a =>
    have e : (a.comp (wedgeFold X)).comp (wedgeMap (PointedMap.id X) C.coinv) =
        wedgeCod a (a.comp C.coinv) := we rfl rfl
    change pointedClass ((wedgeCod a (a.comp C.coinv)).comp C.comul) = _
    rw [← e]
    exact (eqc.mpr (post C.coinv_right a)).trans
      (congrArg pointedClass (me fun _ => a.map_pt))

def adj (Y Z : PointedSpace) :
    PointedHomotopyClasses (ReducedSusp Y) Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z) where
  toFun := Quotient.lift (fun f => pointedClass (suspAdjTo f)) fun _ _ h => eqc.mpr (toH h)
  invFun := Quotient.lift (fun g => pointedClass (suspAdjFrom g)) fun _ _ h => eqc.mpr (fromH h)
  left_inv a := Quotient.inductionOn a fun f => congrArg pointedClass (back f)
  right_inv a := Quotient.inductionOn a fun g => congrArg pointedClass (forth g)

def pull (f : PointedMap Y X) : PointedHomotopyClasses X Z → PointedHomotopyClasses Y Z :=
  Quotient.lift (fun a => pointedClass (a.comp f)) fun _ _ h => eqc.mpr (pre h f)

def tr (e : PointedHomotopyEquiv X (ReducedSusp Y)) (Z : PointedSpace) :
    PointedHomotopyClasses X Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z) :=
  Equiv.trans
    { toFun := pull e.invFun
      invFun := pull e.toFun
      left_inv := fun a => Quotient.inductionOn a fun f => eqc.mpr (post e.left_inv f)
      right_inv := fun a => Quotient.inductionOn a fun f => eqc.mpr (post e.right_inv f) }
    (adj Y Z)


abbrev L (Y Z : PointedSpace) := PointedMap Y (LoopSpacePt Z)
abbrev Q (Y Z : PointedSpace) := PointedHomotopyClasses Y (LoopSpacePt Z)
def path (a : L Y Z) (y : Y.carrier) : Path Z.pt Z.pt := a.toFun y

noncomputable def cat (a b : L Y Z) : L Y Z where
  toFun := ⟨fun y => (path a y).trans (path b y),
    Path.continuous_trans.comp (a.toFun.continuous.prodMk b.toFun.continuous)⟩
  map_pt := by
    change (path a Y.pt).trans (path b Y.pt) = Path.refl Z.pt
    rw [show path a Y.pt = Path.refl Z.pt from a.map_pt,
      show path b Y.pt = Path.refl Z.pt from b.map_pt, Path.refl_trans_refl]

def rev (a : L Y Z) : L Y Z where
  toFun := ⟨fun y => (path a y).symm, Path.continuous_symm.comp a.toFun.continuous⟩
  map_pt := congrArg Path.symm (show path a Y.pt = Path.refl Z.pt from a.map_pt)

noncomputable def mulQ : Q Y Z → Q Y Z → Q Y Z :=
  Quotient.lift₂ (fun a b => pointedClass (cat a b)) fun a a' b b' h k => by
    obtain ⟨H⟩ := h
    obtain ⟨K⟩ := k
    exact eqc.mpr (family _ _ (fun t => cat (slice H t) (slice K t))
      (Path.continuous_trans.comp (H.continuous.prodMk K.continuous))
      (congrArg₂ cat (me H.map_zero_left) (me K.map_zero_left))
      (congrArg₂ cat (me H.map_one_left) (me K.map_one_left)))

def invQ : Q Y Z → Q Y Z :=
  Quotient.lift (fun a => pointedClass (rev a)) fun _ _ h => by
    obtain ⟨H⟩ := h
    exact eqc.mpr (family _ _ (fun t => rev (slice H t))
      (Path.continuous_symm.comp H.continuous)
      (congrArg rev (me H.map_zero_left)) (congrArg rev (me H.map_one_left)))

lemma slide (a b c : L Y Z) (H : ∀ y, (path a y).Homotopy (path b y))
    {i j : I} (u v : Path i j) (U : u.Homotopy v)
    (hu : ∀ y p, H y p = path c y (U p)) : pointedClass a = pointedClass b := by
  have hc : Continuous fun p : I × Y.carrier => (H p.2).eval p.1 := by
    apply pc
    simp only [Path.Homotopy.eval, Path.coe_mk_mk]
    change Continuous fun p : (I × Y.carrier) × I => H p.1.2 (p.1.1,p.2)
    simp_rw [hu]
    have h : Continuous fun y => (path c y).toContinuousMap :=
      continuous_induced_dom.comp c.toFun.continuous
    exact continuous_eval.comp ((h.comp (continuous_snd.comp continuous_fst)).prodMk
      (U.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  let F : I → L Y Z := fun t =>
    ⟨⟨fun y => (H y).eval t, hc.comp (continuous_const.prodMk continuous_id)⟩, by
      apply Path.ext
      funext s
      change H Y.pt (t,s) = Z.pt
      rw [hu, show path c Y.pt = Path.refl Z.pt from c.map_pt]
      rfl⟩
  exact eqc.mpr (family a b F hc
    (me fun y => Path.ext (funext fun s => (H y).map_zero_left s))
    (me fun y => Path.ext (funext fun s => (H y).map_one_left s)))

def line : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩

lemma rightQ (a : Q Y Z) : mulQ a (constClass Y (LoopSpacePt Z)) = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
  exact slide (cat a (PointedMap.const _ _)) a a
    (fun y => Path.Homotopy.transRefl (path a y)) _ _ (Path.Homotopy.transRefl line)
    (fun _ _ => rfl)

lemma cancelQ (a : Q Y Z) : mulQ a (invQ a) = constClass Y (LoopSpacePt Z) := by
  induction a using Quotient.inductionOn with
  | _ a =>
  exact (slide (PointedMap.const _ _) (cat a (rev a)) a
    (fun y => Path.Homotopy.reflTransSymm (path a y)) _ _ (Path.Homotopy.reflTransSymm line)
    (fun _ _ => rfl)).symm

lemma assocQ (a b c : Q Y Z) : mulQ (mulQ a b) c = mulQ a (mulQ b c) := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction b using Quotient.inductionOn with
  | _ b =>
  induction c using Quotient.inductionOn with
  | _ c =>
  let d := cat a (cat b c)
  exact slide (cat (cat a b) c) d d
    (fun y => Path.Homotopy.transAssoc (path a y) (path b y) (path c y)) _ _
    (Path.Homotopy.reparam line
      (fun t => ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩)
      (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)).symm (fun _ _ => rfl)


lemma cancelL (a : Q Y Z) : mulQ (invQ a) a = constClass Y (LoopSpacePt Z) := by
  have h : invQ (invQ a) = a := by
    induction a using Quotient.inductionOn with
    | _ a => exact congrArg pointedClass (show rev (rev a) = a from me fun y => Path.symm_symm (path a y))
  simpa only [h] using cancelQ (invQ a)

lemma leftQ (a : Q Y Z) : mulQ (constClass Y (LoopSpacePt Z)) a = a := by
  rw [← cancelQ a, assocQ, cancelL, rightQ]

lemma natQ (h : PointedMap Z W) (a b : Q Y Z) :
    postCompClass (loopMap h) (mulQ a b) =
      mulQ (postCompClass (loopMap h) a) (postCompClass (loopMap h) b) := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction b using Quotient.inductionOn with
  | _ b =>
  change pointedClass ((loopMap h).comp (cat a b)) =
    pointedClass (cat ((loopMap h).comp a) ((loopMap h).comp b))
  apply congrArg pointedClass
  apply me
  intro y
  apply Path.ext
  funext t
  change h.toFun (((path a y).trans (path b y)) t) =
    ((path ((loopMap h).comp a) y).trans (path ((loopMap h).comp b) y)) t
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

lemma natT (e : PointedHomotopyEquiv X (ReducedSusp Y)) (h : PointedMap Z W)
    (a : PointedHomotopyClasses X Z) :
    tr e W (postCompClass h a) = postCompClass (loopMap h) (tr e Z a) :=
  Quotient.inductionOn a fun _ => rfl

noncomputable def transferred (e : PointedHomotopyEquiv X (ReducedSusp Y)) :
    NaturalGroupStructure X where
  mul Z a b := (tr e Z).symm (mulQ (tr e Z a) (tr e Z b))
  inv Z a := (tr e Z).symm (invQ (tr e Z a))
  one_mul Z a := by
    apply (tr e Z).injective
    rw [Equiv.apply_symm_apply]
    exact leftQ _
  mul_one Z a := by
    apply (tr e Z).injective
    rw [Equiv.apply_symm_apply]
    exact rightQ _
  natural {Z W} h a b := by
    apply (tr e W).injective
    rw [natT, Equiv.apply_symm_apply, Equiv.apply_symm_apply, natT, natT, natQ]
  mul_assoc Z a b c := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, assocQ]
  inv_mul_cancel Z a := by
    apply (tr e Z).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cancelL _
  mul_inv_cancel Z a := by
    apply (tr e Z).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cancelQ _

lemma diagonal (C : CoHSpace X) :
    PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) := by
  obtain ⟨H⟩ := C.counit_left
  obtain ⟨K⟩ := C.counit_right
  have w (x : (WedgeSum X X).carrier) : (wedgeIncl X X).toFun x =
      ((wedgeProj₁ X X).toFun x, (wedgeProj₂ X X).toFun x) := by
    induction x using Quotient.inductionOn with
    | _ x => cases x <;> rfl
  refine ⟨{ toFun := fun p => (H p,K p)
            continuous_toFun := H.continuous.prodMk K.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    exact (congrArg₂ Prod.mk (H.map_zero_left x) (K.map_zero_left x)).trans (w (C.comul.toFun x)).symm
  · intro x
    exact congrArg₂ Prod.mk (H.map_one_left x) (K.map_one_left x)
  · intro t x hx
    exact (congrArg₂ Prod.mk (H.prop' t x hx) (K.prop' t x hx)).trans (w (C.comul.toFun x)).symm

lemma retractC (s : PointedMap X Y) (r : PointedMap Y X)
    (h : PointedHomotopic (r.comp s) (PointedMap.id X)) (C : CoHSpace Y) :
    Nonempty (CoHSpace X) := by
  refine ⟨⟨(wedgeMap r r).comp (C.comul.comp s), ?_, ?_⟩⟩
  · have l : (wedgeProj₁ X X).comp (wedgeMap r r) = r.comp (wedgeProj₁ Y Y) :=
      we rfl (me fun _ => r.map_pt.symm)
    change PointedHomotopic (((wedgeProj₁ X X).comp (wedgeMap r r)).comp (C.comul.comp s)) _
    rw [l]
    exact ContinuousMap.HomotopicRel.trans (post (pre C.counit_left s) r) h
  · have l : (wedgeProj₂ X X).comp (wedgeMap r r) = r.comp (wedgeProj₂ Y Y) :=
      we (me fun _ => r.map_pt.symm) rfl
    change PointedHomotopic (((wedgeProj₂ X X).comp (wedgeMap r r)).comp (C.comul.comp s)) _
    rw [l]
    exact ContinuousMap.HomotopicRel.trans (post (pre C.counit_right s) r) h


lemma counitEq (f : PointedMap (ReducedSusp Y) X) :
    (suspCounit X).comp (suspMap (suspAdjTo f)) = f := by
  apply me
  intro x
  induction x using Quotient.inductionOn
  rfl

lemma sectionH (e : PointedHomotopyEquiv X (ReducedSusp Y)) :
    ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
      PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X) := by
  refine ⟨(suspMap (suspAdjTo e.invFun)).comp e.toFun, ?_⟩
  change PointedHomotopic (((suspCounit X).comp (suspMap (suspAdjTo e.invFun))).comp e.toFun) _
  rw [counitEq]
  exact e.left_inv

end OMA.Aux_mo_229004

open OMA.S_mo_229004 OMA.Aux_mo_229004

theorem OMA.solution : type_of% @OMA.S_mo_229004.main := by
  refine ⟨fun Y Z => ⟨back, forth, adj Y Z, fun _ => rfl⟩,
    fun Y => counitEq (PointedMap.id (ReducedSusp Y)), fun _ => rfl,
    fun _ _ h => h.elim fun e => makeG (transferred e), ?_, ?_,
    fun _ _ h => h.elim sectionH, ?_⟩
  · intro X
    refine ⟨⟨Nonempty.map mag, ?_⟩, ⟨Nonempty.map grp, fun h => h.elim makeG⟩⟩
    rintro ⟨M⟩
    obtain ⟨d,hd⟩ := Quotient.exists_rep
      (M.mul _ (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))
    exact makeC M d hd
  · intro X C
    refine ⟨diagonal C, ?_⟩
    intro R a b
    rw [R.cup_eq_diag, ← R.map_homotopic (diagonal C), R.map_comp,
      R.wedge_vanish, R.map_zero]
  · rintro X ⟨s,h⟩
    let A := ReducedSusp (LoopSpacePt X)
    let e : PointedHomotopyEquiv A (ReducedSusp (LoopSpacePt X)) :=
      ⟨PointedMap.id A, PointedMap.id A, ContinuousMap.HomotopicRel.refl _,
        ContinuousMap.HomotopicRel.refl _⟩
    obtain ⟨C⟩ := makeG (transferred e)
    exact retractC s _ h C.toCoHSpace

