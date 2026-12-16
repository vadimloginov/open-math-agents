import OMAStatements.S_mo_256639
import Mathlib

-- Problem: mo-256639
-- Upstream: https://mathoverflow.net/questions/256639
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_256639
open OMA.S_mo_256639

theorem rh {A : RelCat} {n} {a b : RObj A} {f g : RHom A n a b}
    (h : ∀ {k} (σ : SimplexMap k n), f.app σ = g.app σ) : f = g := by
  cases f; cases g
  congr 1
  funext k σ
  exact h σ

variable {X : SimpCat} {A : RelCat}

def c (X : SimpCat) (x : X.Obj) {m n} (α : SimplexMap n m) :
    (relCatOfSimp X).cat.Hom (m,x) (n,x) := (α, X.id n x)

def v (X : SimpCat) {n} {x y : X.Obj} (f : X.Hom n x y) :
    (relCatOfSimp X).cat.Hom (n,x) (n,y) := (SimplexMap.id n, f)

def up (F : RelFunctor (relCatOfSimp X) A) : SimpFunctor X (rightAdjOfRel A) where
  obj x :=
    { obj := fun n => F.toFunctor.obj (n,x)
      map := fun α => F.toFunctor.map (c X x α)
      map_W := fun α => F.map_W (RelW.cart _ _ x α)
      map_id := fun n => F.toFunctor.map_id (n,x)
      map_comp := fun α β => by
        erw [← F.toFunctor.map_comp]
        simp only [c, relCatOfSimp, X.reindex_map_id, X.id_comp] }
  map := fun {n x y} f =>
    { app := fun σ => F.toFunctor.map (v X (X.reindex σ f))
      nat := fun σ β => by
        change A.cat.comp _ (F.toFunctor.map (c X x β)) =
          A.cat.comp (F.toFunctor.map (c X y β)) _
        erw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
        simp only [c, v, relCatOfSimp, X.reindex_map_id,
          X.comp_id, X.id_comp, X.reindex_comp]
        rfl }
  map_id := fun n x => by
    apply rh
    intro k σ
    change F.toFunctor.map (v X (X.reindex σ (X.id n x))) = _
    rw [X.reindex_map_id]
    exact F.toFunctor.map_id (k,x)
  map_comp := fun g f => by
    apply rh
    intro k σ
    change F.toFunctor.map (v X (X.reindex σ (X.comp g f))) =
      A.cat.comp (F.toFunctor.map (v X (X.reindex σ g))) (F.toFunctor.map (v X (X.reindex σ f)))
    erw [← F.toFunctor.map_comp, X.reindex_map_comp]
    simp only [v, relCatOfSimp, X.reindex_id]
    rfl
  map_reindex := fun α f => by
    apply rh
    intro k σ
    change F.toFunctor.map (v X (X.reindex σ (X.reindex α f))) = _
    rw [← X.reindex_comp]
    rfl

def down (G : SimpFunctor X (rightAdjOfRel A)) : RelFunctor (relCatOfSimp X) A where
  toFunctor :=
    { obj := fun a => (G.obj a.2).obj a.1
      map := fun {a b} f => A.cat.comp ((G.map f.2).app (SimplexMap.id b.1))
        ((G.obj a.2).map f.1)
      map_id := fun a => by
        change A.cat.comp ((G.map (X.id a.1 a.2)).app _) ((G.obj a.2).map (SimplexMap.id a.1)) = _
        rw [G.map_id, (G.obj a.2).map_id, A.cat.comp_id]
        rfl
      map_comp := fun {a b d} g f => by
        change A.cat.comp ((G.map (X.comp g.2 (X.reindex g.1 f.2))).app _)
          ((G.obj a.2).map (SimplexMap.comp f.1 g.1)) = _
        rw [G.map_comp, G.map_reindex, (G.obj a.2).map_comp]
        simp only [rightAdjOfRel, A.cat.assoc]
        erw [← A.cat.assoc ((G.map f.2).app _), (G.map f.2).nat (SimplexMap.id b.1) g.1,
          A.cat.assoc] }
  map_W := fun hf => by
    cases hf with
    | cart m n x α =>
      change A.W (A.cat.comp ((G.map (X.id n x)).app _) ((G.obj x).map α))
      rw [G.map_id]
      exact A.W_comp (A.W_id _) ((G.obj x).map_W α)


theorem se {Y : SimpCat} {F G : SimpFunctor X Y}
    (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ {n x y} (f : X.Hom n x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G
  have e := funext ho
  dsimp only at e
  cases e
  congr 1
  funext n x y f
  exact eq_of_heq (hm f)

theorem re {B : RelCat} {F G : RelFunctor A B}
    (ho : ∀ x, F.toFunctor.obj x = G.toFunctor.obj x)
    (hm : ∀ {x y} (f : A.cat.Hom x y), HEq (F.toFunctor.map f) (G.toFunctor.map f)) :
    F = G := by
  obtain ⟨⟨_,_,_,_⟩,_⟩ := F
  obtain ⟨⟨_,_,_,_⟩,_⟩ := G
  have e := funext ho
  dsimp only at e
  cases e
  congr 2
  funext x y f
  exact eq_of_heq (hm f)

theorem rhe {n} {a b a' b' : RObj A} {f : RHom A n a b} {g : RHom A n a' b'}
    (ha : a = a') (hb : b = b')
    (h : ∀ {k} (σ : SimplexMap k n), HEq (f.app σ) (g.app σ)) : HEq f g := by
  cases ha; cases hb
  exact heq_of_eq (rh fun σ => eq_of_heq (h σ))

theorem back (G : SimpFunctor X (rightAdjOfRel A)) (x : X.Obj) :
    (up (down G)).obj x = G.obj x := by
  change RObj.mk (G.obj x).obj _ _ _ _ = (G.obj x : RObj A)
  change RObj.mk _ _ _ _ _ = RObj.mk (G.obj x).obj (G.obj x).map (G.obj x).map_W (G.obj x).map_id (G.obj x).map_comp
  congr 1
  funext m n α
  change A.cat.comp ((G.map (X.id n x)).app _) ((G.obj x).map α) = _
  rw [G.map_id]
  exact A.cat.id_comp _

def adj : LeftAdjointToR where
  obj := relCatOfSimp
  map := relMapOfSimp
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  toRight := up
  toLeft := down
  left_inv := fun {X A} F => by
    apply re
    · intro; rfl
    intro a b f
    apply heq_of_eq
    change A.cat.comp (F.toFunctor.map (v X (X.reindex (SimplexMap.id b.1) f.2)))
      (F.toFunctor.map (c X a.2 f.1)) = _
    erw [← F.toFunctor.map_comp, X.reindex_id]
    simp only [v,c,relCatOfSimp,X.reindex_map_id,X.comp_id]
    rfl
  right_inv := fun {X A} G => by
    apply se (back G)
    intro n x y f
    apply rhe (back G x) (back G y)
    intro k σ
    change HEq (A.cat.comp ((G.map (X.reindex σ f)).app (SimplexMap.id k))
      ((G.obj x).map (SimplexMap.id k))) _
    rw [G.map_reindex, (G.obj x).map_id, A.cat.comp_id]
    rfl
  nat_left := fun {X Y A} H F => by
    have e (x : X.Obj) : (up (RelFunctor.comp F (relMapOfSimp H))).obj x =
        (up F).obj (H.obj x) := by
      simp only [up, RelFunctor.comp, CatFunctor.comp, relMapOfSimp,c,H.map_id]
      rfl
    apply se e
    intro n x y f
    apply rhe (e x) (e y)
    intro k σ
    simp only [up, RelFunctor.comp, CatFunctor.comp, relMapOfSimp,v,H.map_reindex,
      SimpFunctor.comp]
    rfl
  nat_right := fun _ _ => rfl

def cmp (L M : LeftAdjointToR) (X : SimpCat) : RelFunctor (L.obj X) (M.obj X) :=
  L.toLeft (M.toRight (RelFunctor.id (M.obj X)))

theorem inj (L : LeftAdjointToR) {F G : RelFunctor (L.obj X) A}
    (h : L.toRight F = L.toRight G) : F = G :=
  (L.left_inv F).symm.trans ((congrArg L.toLeft h).trans (L.left_inv G))

theorem cmp_eq (L M : LeftAdjointToR) (F : RelFunctor (M.obj X) A) :
    L.toRight (RelFunctor.comp F (cmp L M X)) = M.toRight F := by
  rw [L.nat_right, cmp, L.right_inv, ← M.nat_right]
  rfl

def uniqueIso (L M : LeftAdjointToR) (X : SimpCat) : RelIso (L.obj X) (M.obj X) where
  toFun := cmp L M X
  invFun := cmp M L X
  left_inv := inj L ((cmp_eq L M _).trans (M.right_inv _))
  right_inv := inj M ((cmp_eq M L _).trans (L.right_inv _))

theorem natural (L M : LeftAdjointToR) {Y : SimpCat} (F : SimpFunctor X Y) :
    RelFunctor.comp (cmp L M Y) (L.map F) = RelFunctor.comp (M.map F) (cmp L M X) := by
  apply inj L
  rw [L.nat_left, cmp_eq, cmp, L.right_inv, ← M.nat_left]
  rfl

def zero (n : Nat) : SimplexMap n 0 := ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _⟩
def vertex (n : Nat) : SimplexMap 0 n := ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _⟩

variable (C : SmallCat)

def ev : SimpFunctor (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  obj a := a.obj 0
  map := fun {n _ _} f => f.app (vertex n)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun {m n a b} α f => by
    have e (σ : SimplexMap 0 n) :
        C.comp (f.app σ) (a.map σ) = C.comp (b.map σ) (f.app (SimplexMap.id n)) :=
      f.nat (SimplexMap.id n) σ
    have u {x y} {i j : C.Hom x y} (hi : IsIdHom C i) (hj : IsIdHom C j) : i = j := by
      cases hi; cases hj; rfl
    have h := e (SimplexMap.comp α (vertex m))
    rw [u (a.map_W _) (a.map_W (vertex n)), u (b.map_W _) (b.map_W (vertex n)),
        ← e (vertex n)] at h
    have cancel {x y z} {i : C.Hom x y} (hi : IsIdHom C i) {f g : C.Hom y z}
        (he : C.comp f i = C.comp g i) : f = g := by
      cases hi
      rwa [C.comp_id,C.comp_id] at he
    exact cancel (a.map_W _) h

def constD (x : C.Obj) : RObj (minRelCat C) where
  obj _ := x
  map _ := C.id x
  map_W _ := IsIdHom.refl _
  map_id _ := rfl
  map_comp _ _ := (C.id_comp _).symm

def diag : SimpFunctor (constSimpCat C) (rightAdjOfRel (minRelCat C)) where
  obj := constD C
  map := fun f => { app := fun _ => f
                    nat := fun _ _ => (C.comp_id f).trans (C.id_comp f).symm }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun _ _ => rfl

theorem ro {a b : RObj A} (h : ∀ n, a.obj n = b.obj n)
    (e : ∀ {m n} (α : SimplexMap n m), HEq (a.map α) (b.map α)) : a = b := by
  cases a; cases b
  have t := funext h
  dsimp only at t
  cases t
  congr 1
  funext m n α
  exact eq_of_heq (e α)

theorem constEq (a : RObj (minRelCat C)) : constD C (a.obj 0) = a := by
  have u {x y} {i : C.Hom x y} (hi : IsIdHom C i) : x = y := by cases hi; rfl
  have v' {x y} {i : C.Hom x y} (hi : IsIdHom C i) : HEq (C.id x) i := by cases hi; rfl
  apply ro
  · intro n
    exact u (a.map_W (zero n))
  intro m n α
  have t (x y : C.Obj) (h : x = y) : HEq (C.id x) (C.id y) := by cases h; rfl
  exact (t _ _ (u (a.map_W (zero m)))).trans (v' (a.map_W α))

def discrete : SimpIso (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  toFun := ev C
  invFun := diag C
  right_inv := rfl
  left_inv := by
    apply se (constEq C)
    intro n a b f
    apply rhe (constEq C a) (constEq C b)
    intro k σ
    have t {x y z w} {i : C.Hom x y} {j : C.Hom z w}
        (hi : IsIdHom C i) (hj : IsIdHom C j) {p : C.Hom y w} {q : C.Hom x z}
        (h : C.comp p i = C.comp j q) : HEq p q := by
      cases hi; cases hj
      rw [C.comp_id,C.id_comp] at h
      exact heq_of_eq h
    have e {l} (ρ : SimplexMap l n) : HEq (f.app ρ) (f.app (SimplexMap.id n)) :=
      t (a.map_W ρ) (b.map_W ρ) (f.nat (SimplexMap.id n) ρ)
    exact (e (vertex n)).trans (e σ).symm

def proj : RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C) where
  toFunctor :=
    { obj := fun a => a.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun h => by cases h; exact IsIdHom.refl _

def incl : RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C)) where
  toFunctor :=
    { obj := fun x => (0,x)
      map := fun f => (SimplexMap.id 0,f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun h => by
    change IsIdHom C _ at h
    cases h
    exact RelW.cart _ _ _ _

def retractW : RelNatTransW (RelFunctor.comp (incl C) (proj C))
    (RelFunctor.id (relCatOfSimp (constSimpCat C))) where
  app a := (zero a.1, C.id a.2)
  app_W a := RelW.cart _ _ _ _
  naturality := fun {a b} f => by
    apply Prod.ext
    · rfl
    · exact (C.id_comp f.2).trans (C.comp_id f.2).symm

theorem ends (n : Nat) (s : SimplexMap n 1) :
    SimplexMap.minOne (SimplexMap.constZero n) s = SimplexMap.constZero n ∧
    SimplexMap.minOne (SimplexMap.constOne n) s = s := by
  constructor
  · rfl
  · cases s with
    | mk f h =>
      unfold SimplexMap.minOne
      congr 1
      funext i
      change (if 1 ≤ (f i).val then (⟨1,by decide⟩ : Fin 2) else f i) = f i
      split
      · apply Fin.ext
        exact Nat.le_antisymm (by assumption) (Nat.lt_succ_iff.mp (f i).isLt)
      · rfl

def strong (X : SimpCat) : StrongDKEquiv (perturbProj X) where
  obj_inv := fun x => x
  obj_left_inv := fun _ => rfl
  obj_right_inv := fun _ => rfl
  hom_equiv := fun x y => by
    refine ⟨{ toFun := homSimpSetMap (perturbProj X) x y
              invFun := { app := fun n f => (f,SimplexMap.constZero n)
                          nat := fun _ _ => rfl }
              left_homotopy := ?_
              right_homotopy := ?_ }, rfl⟩
    · exact { homotopy := fun _ f t => (f.1, SimplexMap.minOne t f.2)
              nat := fun _ _ _ => rfl
              at_zero := fun n f => Prod.ext rfl (ends n f.2).1
              at_one := fun n f => Prod.ext rfl (ends n f.2).2 }
    · exact { homotopy := fun _ f _ => f
              nat := fun _ _ _ => rfl
              at_zero := fun _ _ => rfl
              at_one := fun _ _ => rfl }

theorem faithful {Y : SimpCat} (e : SimpIso X Y) {n x y} (f g : X.Hom n x y)
    (h : e.toFun.map f = e.toFun.map g) : f = g := by
  have p : ∀ F : SimpFunctor X X, F = SimpFunctor.id X → F.map f = F.map g → f = g := by
    intro F he
    cases he
    exact fun h => h
  exact p _ e.left_inv (congrArg (fun u => e.invFun.map (n := n)
    (x := e.toFun.obj x) (y := e.toFun.obj y) u) h)

theorem impossibleIso (e : SimpIso X (constSimpCat terminalCat)) :
    ¬ Nonempty (SimpIso (perturbSimpCat X) X) := by
  rintro ⟨i⟩
  let x := e.invFun.obj ()
  let f : (perturbSimpCat X).Hom 0 x x := (X.id 0 x, SimplexMap.constZero 0)
  let g : (perturbSimpCat X).Hom 0 x x := (X.id 0 x, SimplexMap.constOne 0)
  have h := faithful i f g (faithful e _ _ rfl)
  have bad : (0 : Nat) = 1 := congrArg
    (fun u : (perturbSimpCat X).Hom 0 x x => (u.2.toFun 0).val) h
  cases bad

end OMA.Aux_mo_256639

open OMA.S_mo_256639 OMA.Aux_mo_256639

theorem OMA.solution : type_of% @OMA.S_mo_256639.main := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩,
    ⟨⟨adj, rfl, fun _ => HEq.rfl⟩, fun L => ⟨uniqueIso L adj, fun F => natural L adj F⟩⟩,
    ⟨⟨discrete, fun _ => rfl⟩, fun C => ⟨proj C, incl C, rfl, ⟨retractW C⟩⟩⟩,
    fun X => ⟨strong X⟩, fun _ => rfl, ?_, ?_⟩
  · exact impossibleIso ⟨SimpFunctor.id _, SimpFunctor.id _, rfl, rfl⟩
  · rintro L ⟨e⟩
    exact ⟨fun A => ⟨strong (L A)⟩, impossibleIso e⟩
