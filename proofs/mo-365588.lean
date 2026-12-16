import OMAStatements.S_mo_365588
import Mathlib

-- Problem: mo-365588
-- Upstream: https://mathoverflow.net/questions/365588
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_365588
open OMA.S_mo_365588

variable {B E G : Cat}

def rev {X Y : B.Obj} (i : CatIso B X Y) : CatIso B Y X :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

def chain {X Y Z : B.Obj} (i : CatIso B X Y) (j : CatIso B Y Z) : CatIso B X Z :=
  ⟨B.comp j.hom i.hom, B.comp i.inv j.inv, by
    rw [← B.comp_assoc, B.comp_assoc i.hom, i.hom_inv, B.id_comp, j.hom_inv], by
    rw [← B.comp_assoc, B.comp_assoc j.inv, j.inv_hom, B.id_comp, i.inv_hom]⟩

def image (P : CatFunctor B E) {X Y : B.Obj} (i : CatIso B X Y) :
    CatIso E (P.mapObj X) (P.mapObj Y) :=
  ⟨P.mapHom i.hom, P.mapHom i.inv, by rw [← P.map_comp, i.hom_inv, P.map_id],
    by rw [← P.map_comp, i.inv_hom, P.map_id]⟩

theorem cancel {X Y Z : B.Obj} (i : CatIso B X Y) {f g : B.Hom Y Z}
    (h : B.comp f i.hom = B.comp g i.hom) : f = g := by
  have t := congrArg (fun k => B.comp k i.inv) h
  simpa only [← B.comp_assoc, i.hom_inv, B.comp_id] using t

variable {C D : MonoidalCat} (F : StrongMonoidalFunctor C D)
variable {X Y Z : C.Obj} {U V W : D.Obj}

def pair (i : CatIso D.toCat U (F.mapObj X)) (j : CatIso D.toCat V (F.mapObj Y)) :
    CatIso D.toCat (D.tensorObj U V) (F.mapObj (C.tensorObj X Y)) :=
  chain (B := D.toCat)
    ⟨D.tensorHom i.hom j.hom, D.tensorHom i.inv j.inv,
      by rw [← D.tensor_comp, i.hom_inv, j.hom_inv, D.tensor_id],
      by rw [← D.tensor_comp, i.inv_hom, j.inv_hom, D.tensor_id]⟩
    ⟨F.mu X Y, F.muInv X Y, F.mu_inv X Y, F.inv_mu X Y⟩

def unitI : CatIso D.toCat D.unitObj (F.mapObj C.unitObj) :=
  ⟨F.eps, F.epsInv, F.eps_inv, F.inv_eps⟩

def Rel (i : CatIso D.toCat U (F.mapObj X)) (j : CatIso D.toCat V (F.mapObj Y))
    (f : C.Hom X Y) (g : D.Hom U V) : Prop :=
  D.comp (F.mapHom f) i.hom = D.comp j.hom g

variable {F} {i : CatIso D.toCat U (F.mapObj X)} {j : CatIso D.toCat V (F.mapObj Y)}
  {k : CatIso D.toCat W (F.mapObj Z)}

theorem rid (a : CatIso D.toCat U (F.mapObj X)) : Rel F a a (C.id X) (D.id U) := by
  unfold Rel
  rw [F.map_id, D.id_comp, D.comp_id]

theorem rc {f : C.Hom X Y} {g : D.Hom U V} {p : C.Hom Y Z} {q : D.Hom V W}
    (a : Rel F j k p q) (b : Rel F i j f g) : Rel F i k (C.comp p f) (D.comp q g) := by
  unfold Rel at *
  rw [F.map_comp, ← D.comp_assoc, b, D.comp_assoc, a, D.comp_assoc]

theorem rt {X' Y' : C.Obj} {U' V' : D.Obj}
    {i' : CatIso D.toCat U' (F.mapObj X')} {j' : CatIso D.toCat V' (F.mapObj Y')}
    {f : C.Hom X Y} {g : D.Hom U V} {p : C.Hom X' Y'} {q : D.Hom U' V'}
    (a : Rel F i j f g) (b : Rel F i' j' p q) :
    Rel F (pair F i i') (pair F j j') (C.tensorHom f p) (D.tensorHom g q) := by
  unfold Rel at *
  dsimp only [pair, chain]
  rw [D.comp_assoc, ← F.mu_nat, ← D.comp_assoc, ← D.tensor_comp, a, b,
    D.tensor_comp, D.comp_assoc]

theorem ra (a : CatIso D.toCat U (F.mapObj X)) (b : CatIso D.toCat V (F.mapObj Y))
    (c : CatIso D.toCat W (F.mapObj Z)) :
    Rel F (pair F (pair F a b) c) (pair F a (pair F b c)) (C.assoc X Y Z) (D.assoc U V W) := by
  dsimp only [Rel, pair, chain]
  have l := D.tensor_comp (F.mu X Y) (D.tensorHom a.hom b.hom) (D.id _) c.hom
  have r := D.tensor_comp (D.id _) a.hom (F.mu Y Z) (D.tensorHom b.hom c.hom)
  rw [D.id_comp] at l r
  rw [l, r, D.comp_assoc (F.mu _ Z), D.comp_assoc, F.mu_assoc]
  simp only [← D.comp_assoc, D.assoc_nat]

theorem ru (a : CatIso D.toCat U (F.mapObj X)) :
    Rel F (pair F (unitI F) a) a (C.leftUnitor X) (D.leftUnitor U) := by
  dsimp only [Rel, pair, chain, unitI]
  have l := D.tensor_comp F.eps (D.id _) (D.id _) a.hom
  rw [D.comp_id, D.id_comp] at l
  rw [l, D.comp_assoc (F.mu _ _), D.comp_assoc, F.mu_leftUnitor, D.leftUnitor_nat]

theorem liftMap (h : IsEquiv F.toCatFunctor) (a : CatIso D.toCat U (F.mapObj X))
    (b : CatIso D.toCat V (F.mapObj Y)) (g : D.Hom U V) : ∃ f, Rel F a b f g := by
  obtain ⟨f, hf⟩ := h.1 (D.comp (D.comp b.hom g) a.inv)
  exact ⟨f, by unfold Rel; rw [hf, ← D.comp_assoc, a.inv_hom, D.comp_id]⟩

theorem reflectEq (h : IsEquiv F.toCatFunctor) {f p : C.Hom X Y} {g q : D.Hom U V}
    (a : Rel F i j f g) (b : Rel F i j p q) (e : g = q) : f = p := by
  subst q
  exact h.2.1 _ _ (cancel i (a.trans b.symm))

theorem backwards {f : C.Hom X Y} {g : D.Hom U V} (a : Rel F i j f g) :
    D.comp j.inv (F.mapHom f) = D.comp g i.inv := by
  apply cancel i
  unfold Rel at a
  rw [← D.comp_assoc, a, D.comp_assoc, j.inv_hom, D.id_comp,
    ← D.comp_assoc, i.inv_hom, D.comp_id]

theorem backPair {f : C.Hom (C.tensorObj X Y) Z} {g : D.Hom (D.tensorObj U V) W}
    (a : Rel F (pair F i j) k f g) :
    D.comp k.inv (D.comp (F.mapHom f) (F.mu X Y)) =
      D.comp g (D.tensorHom i.inv j.inv) := by
  have t := backwards a
  dsimp only [pair, chain] at t
  rw [D.comp_assoc, t, ← D.comp_assoc, ← D.comp_assoc, F.inv_mu, D.comp_id]

theorem algebra (h : IsEquiv F.toCatFunctor) (A : AlgObj D) :
    ∃ B, Nonempty (AlgIso D (pushAlg F B) A) := by
  obtain ⟨T, ⟨s⟩⟩ := h.2.2 A.carrier
  let a := rev s
  obtain ⟨m, hm⟩ := liftMap h (pair F a a) a A.mul
  obtain ⟨u, hu⟩ := liftMap h (unitI F) a A.one
  have e := rid (F := F) a
  let B : AlgObj C := ⟨T, m, u,
    reflectEq h (rc hm (rt hm e)) (rc (rc hm (rt e hm)) (ra a a a)) A.mul_assoc,
    reflectEq h (rc hm (rt hu e)) (ru a) A.one_mul⟩
  refine ⟨B, ⟨⟨s, backPair hm, ?_⟩⟩⟩
  change D.comp a.inv (D.comp (F.mapHom u) F.eps) = A.one
  unfold Rel at hu
  dsimp only [unitI] at hu
  rw [hu, D.comp_assoc, a.inv_hom, D.id_comp]

def reflI (T : D.Obj) : CatIso D.toCat T T := ⟨D.id T, D.id T, D.id_comp _, D.id_comp _⟩

theorem modules (h : IsEquiv F.toCatFunctor) (A : AlgObj C) (M : ModObj D (pushAlg F A)) :
    ∃ N, Nonempty (ModIso D (pushAlg F A) (pushMod F A N) M) := by
  obtain ⟨T, ⟨s⟩⟩ := h.2.2 M.carrier
  let a := reflI (D := D) (F.mapObj A.carrier)
  let b := rev s
  have hm : Rel F (pair F a a) a A.mul (pushAlg F A).mul := by
    dsimp only [Rel, a, pair, chain, reflI, pushAlg]
    rw [D.tensor_id, D.comp_id, D.id_comp]
  have hu : Rel F (unitI F) a A.one (pushAlg F A).one := by
    dsimp only [Rel, a, reflI, unitI, pushAlg]
    rw [D.id_comp]
  obtain ⟨m, em⟩ := liftMap h (pair F a b) b M.act
  let N : ModObj C A := ⟨T, m,
    reflectEq h (rc em (rt hm (rid b))) (rc (rc em (rt (rid a) em)) (ra a a b)) M.act_assoc,
    reflectEq h (rc em (rt hu (rid b))) (ru b) M.one_act⟩
  exact ⟨N, ⟨⟨s, backPair em⟩⟩⟩

theorem modExt {A : AlgObj C} {M N : ModObj C A} {f g : ModHom C A M N}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

def modIsoCat {A : AlgObj C} {M N : ModObj C A} (s : ModIso C A M N) :
    CatIso (modCat C A) M N := by
  have inv : C.comp s.iso.inv N.act = C.comp M.act (C.tensorHom (C.id A.carrier) s.iso.inv) := by
    have e := congrArg (fun t => C.comp s.iso.inv t) s.hom_act
    rw [C.comp_assoc, s.iso.inv_hom, C.id_comp, C.comp_assoc] at e
    rw [e, ← C.comp_assoc, ← C.tensor_comp, s.iso.hom_inv, C.id_comp, C.tensor_id, C.comp_id]
  exact ⟨⟨s.iso.hom, s.hom_act⟩, ⟨s.iso.inv, inv⟩,
    modExt s.iso.hom_inv, modExt s.iso.inv_hom⟩

theorem modEquiv (h : IsEquiv F.toCatFunctor) (A : AlgObj C) :
    IsEquiv (pushModFunctor F A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N g
    change ModHom D _ (pushMod F A M) (pushMod F A N) at g
    obtain ⟨f, hf⟩ := h.1 (X := M.carrier) (Y := N.carrier) g.hom
    have act := g.hom_act
    dsimp only [pushMod, pushAlg] at act
    have e : C.comp f M.act = C.comp N.act (C.tensorHom (C.id A.carrier) f) := by
      apply h.2.1
      apply cancel (CatIso.mk (C := D.toCat) (F.mu A.carrier M.carrier)
        (F.muInv _ _) (F.mu_inv _ _) (F.inv_mu _ _))
      dsimp only
      rw [F.map_comp, F.map_comp, ← D.comp_assoc, ← D.comp_assoc (F.mapHom N.act),
        ← F.mu_nat, F.map_id, hf, D.comp_assoc (F.mapHom N.act)]
      exact act
    exact ⟨⟨f, e⟩, modExt hf⟩
  · intro M N f g e
    apply modExt
    apply h.2.1
    exact congrArg ModHom.hom e
  · intro M
    obtain ⟨N, ⟨s⟩⟩ := modules h A M
    exact ⟨N, ⟨modIsoCat s⟩⟩

theorem composite {P : CatFunctor B E} {Q : CatFunctor E G}
    (p : IsEquiv P) (q : IsEquiv Q) : IsEquiv (compFunctor Q P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y g
    obtain ⟨f, hf⟩ := q.1 (X := P.mapObj x) (Y := P.mapObj y) g
    obtain ⟨u, rfl⟩ := p.1 f
    exact ⟨u, hf⟩
  · intro x y f g e
    exact p.2.1 _ _ (q.2.1 _ _ e)
  · intro z
    obtain ⟨y, ⟨s⟩⟩ := q.2.2 z
    obtain ⟨x, ⟨t⟩⟩ := p.2.2 y
    exact ⟨x, ⟨chain (image Q t) s⟩⟩

theorem transfer {P Q : CatFunctor B E} (s : NatIso P Q) (q : IsEquiv Q) : IsEquiv P := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y g
    obtain ⟨f, hf⟩ := q.1 (E.comp (E.comp (s.app y).hom g) (s.app x).inv)
    have t := s.naturality f
    rw [hf, ← E.comp_assoc, (s.app x).inv_hom, E.comp_id] at t
    have e := congrArg (fun u => E.comp (s.app y).inv u) t
    rw [E.comp_assoc, E.comp_assoc, (s.app y).inv_hom, E.id_comp, E.id_comp] at e
    exact ⟨f, e⟩
  · intro x y f g e
    apply q.2.1
    apply cancel (s.app x)
    rw [← s.naturality, ← s.naturality, e]
  · intro y
    obtain ⟨x, ⟨t⟩⟩ := q.2.2 y
    exact ⟨x, ⟨chain (s.app x) t⟩⟩

theorem descend {P : CatFunctor B E} {Q : CatFunctor E G}
    (q : IsEquiv Q) (r : IsEquiv (compFunctor Q P)) : IsEquiv P := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y g
    obtain ⟨f, hf⟩ := r.1 (X := x) (Y := y) (Q.mapHom g)
    exact ⟨f, q.2.1 _ _ hf⟩
  · intro x y f g e
    exact r.2.1 _ _ (congrArg Q.mapHom e)
  · intro y
    obtain ⟨x, ⟨t⟩⟩ := r.2.2 (Q.mapObj y)
    change CatIso G (Q.mapObj (P.mapObj x)) (Q.mapObj y) at t
    obtain ⟨f, hf⟩ := q.1 (X := P.mapObj x) (Y := y) t.hom
    obtain ⟨g, hg⟩ := q.1 (X := y) (Y := P.mapObj x) t.inv
    refine ⟨x, ⟨⟨f, g, q.2.1 _ _ ?_, q.2.1 _ _ ?_⟩⟩⟩
    · rw [Q.map_comp, hf, hg, t.hom_inv, Q.map_id]
    · rw [Q.map_comp, hf, hg, t.inv_hom, Q.map_id]

theorem polyEq {d : Int} {p q : HomogPoly d}
    (h : ∀ n : Nat, (n : Int) ≤ d → p.coeff n = q.coeff n) : p = q := by
  have e : p.coeff = q.coeff := by
    funext n
    by_cases hn : (n : Int) ≤ d
    · exact h n hn
    · rw [p.vanish n (by omega), q.vanish n (by omega)]
  cases p
  cases q
  congr

end OMA.Aux_mo_365588

open OMA.S_mo_365588 OMA.Aux_mo_365588 in
theorem OMA.solution : type_of% @OMA.S_mo_365588.main := by
  have l : hmul ellipticFactorL ellipticFactorR = ellipticQuartic := by
    apply polyEq
    intro n hn
    have : n ≤ 4 := by omega
    interval_cases n <;> rfl
  have r : hmul ellipticFactorR ellipticFactorL = ellipticQuartic := by
    apply polyEq
    intro n hn
    have : n ≤ 4 := by omega
    interval_cases n <;> rfl
  refine ⟨fun _ _ _ h => algebra h, fun _ _ _ h => modules h,
    fun _ _ _ h => modEquiv h, ?_, ?_, ⟨l, r⟩, ?_, ?_, ?_⟩
  · intro S
    exact descend S.pushAnEquiv (transfer S.commIso
      (composite S.pushAlgEquiv (modEquiv S.baseEquiv S.algStruct)))
  · intro d hd p
    apply polyEq
    intros
    omega
  · intro a b
    rw [l, r]
    exact ⟨rfl, rfl⟩
  · intro k
    omega
  · intro φ h
    have u := congrArg (fun p => p.coeff 0) h.1
    have v := congrArg (fun p => p.coeff 1) h.1
    have d := congrArg (fun p => p.coeff 0) h.2.2.1
    simp [hmul, sumRange, linearForm, ellipticFactorL, constPoly, hzero] at u v d
    exact ⟨u, v, d.symm⟩
