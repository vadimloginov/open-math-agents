import OMAStatements.S_mo_219524
import Mathlib

-- Problem: mo-219524
-- Upstream: https://mathoverflow.net/questions/219524
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_219524
open OMA.S_mo_219524
variable {C D : ClosedSymMonCat}

def standard (C : ClosedSymMonCat) (X E : C.Obj) (d : IsDualizable C X) :=
  C.comp (C.rightUnitor E).hom (C.comp (C.tensorMap (C.id E) d.eval)
    (C.assoc E d.dual X).hom)

def Universal (C : ClosedSymMonCat) {X E A : C.Obj}
    (f : C.Hom (C.tensorObj A X) E) :=
  ∀ Z, Function.Bijective (fun g : C.Hom Z A => C.comp f (C.tensorMap g (C.id X)))

section
open CategoryTheory MonoidalCategory

def Ob (C : ClosedSymMonCat) := C.Obj

local instance cat (C : ClosedSymMonCat) : Category (Ob C) where
  Hom := C.Hom
  id := C.id
  comp f g := C.comp g f
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc f g h := (C.comp_assoc h g f).symm

def iso {X Y : C.Obj} (i : CatIso C.Hom C.id C.comp X Y) : @Iso (Ob C) _ X Y :=
  ⟨i.hom, i.inv, i.inv_hom, i.hom_inv⟩

local instance ms (C : ClosedSymMonCat) : MonoidalCategoryStruct (Ob C) where
  tensorObj := C.tensorObj
  tensorHom := C.tensorMap
  whiskerLeft X _ _ f := C.tensorMap (C.id X) f
  whiskerRight f Y := C.tensorMap f (C.id Y)
  tensorUnit := C.unit
  associator X Y Z := iso (C.assoc X Y Z)
  leftUnitor X := iso (C.leftUnitor X)
  rightUnitor X := iso (C.rightUnitor X)

local instance mc (C : ClosedSymMonCat) : MonoidalCategory (Ob C) :=
  MonoidalCategory.ofTensorHom C.tensor_id (by intros; rfl) (by intros; rfl)
    (fun f g h i => (C.tensor_comp h f i g).symm)
    (fun f g h => C.assoc_nat f g h) (fun f => C.leftUnitor_nat f)
    (fun f => C.rightUnitor_nat f) (fun a b c d => (C.comp_assoc _ _ _).trans (C.pentagon a b c d).symm)
    C.triangle

theorem std (X E : C.Obj) (d : IsDualizable C X) : Universal C (standard C X E d) := by
  let x : Ob C := X
  let y : Ob C := d.dual
  let e : Ob C := E
  let pair : ExactPairing x y := {
    coevaluation' := d.coev
    evaluation' := d.eval
    coevaluation_evaluation' := by
      apply (cancel_epi (ρ_ y).inv).mp
      apply (cancel_mono (λ_ y).hom).mp
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact d.zag
    evaluation_coevaluation' := by
      apply (cancel_epi (λ_ x).inv).mp
      apply (cancel_mono (ρ_ x).hom).mp
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact d.zig }
  intro Z
  let z : Ob C := Z
  have h := (tensorRightHomEquiv z x y e).symm.bijective
  suffices hh : (fun g : C.Hom Z (C.tensorObj E d.dual) => C.comp (standard C X E d) (C.tensorMap g (C.id X))) = (tensorRightHomEquiv z x y e).symm.toFun by rw [hh]; exact h
  funext g
  unfold standard
  rw [← C.comp_assoc]
  rfl

end

variable {X Y Z W : C.Obj} {A B G H : D.Obj} {N : StrongSymMonFunctor C D}

def Sq (N : StrongSymMonFunctor C D) (a : D.Hom A (N.obj X)) (b : D.Hom B (N.obj Y))
    (f : C.Hom X Y) (g : D.Hom A B) := D.comp (N.map f) a = D.comp b g

def tens (N : StrongSymMonFunctor C D) (a : D.Hom A (N.obj X)) (b : D.Hom B (N.obj Y)) :=
  D.comp (N.mu X Y).hom (D.tensorMap a b)

variable {a : D.Hom A (N.obj X)} {b : D.Hom B (N.obj Y)}
  {c : D.Hom G (N.obj Z)} {k : D.Hom H (N.obj W)}
  {f : C.Hom X Y} {g : D.Hom A B}

theorem Sq.chain {u : C.Hom Y Z} {v : D.Hom B G}
    (p : Sq N b c u v) (q : Sq N a b f g) : Sq N a c (C.comp u f) (D.comp v g) := by
  unfold Sq at *
  rw [N.map_comp, D.comp_assoc, q, ← D.comp_assoc, p, D.comp_assoc]

theorem Sq.prod {u : C.Hom Z W} {v : D.Hom G H}
    (p : Sq N a b f g) (q : Sq N c k u v) :
    Sq N (tens N a c) (tens N b k) (C.tensorMap f u) (D.tensorMap g v) := by
  unfold Sq at *
  unfold tens
  rw [← D.comp_assoc, ← N.mu_nat, D.comp_assoc, ← D.tensor_comp, p, q,
    D.tensor_comp, D.comp_assoc]

theorem Sq.rev {i : CatIso C.Hom C.id C.comp X Y} {j : CatIso D.Hom D.id D.comp A B}
    (p : Sq N a b i.hom j.hom) : Sq N b a i.inv j.inv := by
  unfold Sq at *
  rw [← D.comp_id b, ← j.hom_inv, ← D.comp_assoc b, ← p, ← D.comp_assoc,
    ← D.comp_assoc, ← N.map_comp, i.inv_hom, N.map_id, D.id_comp]

variable (N)
def one (X : C.Obj) := D.id (N.obj X)
theorem tid (X Y : C.Obj) : tens N (one N X) (one N Y) = (N.mu X Y).hom := by
  unfold tens one
  rw [D.tensor_id, D.comp_id]

theorem sid (X : C.Obj) : Sq N (one N X) (one N X) (C.id X) (one N X) := by
  unfold Sq one
  rw [N.map_id]

theorem sa (X Y Z : C.Obj) :
    Sq N (tens N (tens N (one N X) (one N Y)) (one N Z))
      (tens N (one N X) (tens N (one N Y) (one N Z)))
      (C.assoc X Y Z).hom (D.assoc (N.obj X) (N.obj Y) (N.obj Z)).hom := by
  rw [tid, tid]
  unfold Sq tens one
  rw [D.comp_assoc (N.mu X _).hom, N.mu_assoc]

theorem sl (X : C.Obj) : Sq N (tens N N.eps.hom (one N X)) (one N X)
    (C.leftUnitor X).hom (D.leftUnitor (N.obj X)).hom := by
  unfold Sq one tens
  rw [D.id_comp, N.mu_leftUnitor]

theorem sr (X : C.Obj) : Sq N (tens N (one N X) N.eps.hom) (one N X)
    (C.rightUnitor X).hom (D.rightUnitor (N.obj X)).hom := by
  unfold Sq one tens
  rw [D.id_comp, N.mu_rightUnitor]

variable (d : IsDualizable C X)

def mev (d : IsDualizable C X) :=
  D.comp N.eps.inv (D.comp (N.map d.eval) (N.mu d.dual X).hom)

theorem se (d : IsDualizable C X) :
    Sq N (tens N (one N d.dual) (one N X)) N.eps.hom d.eval (mev N d) := by
  rw [tid]
  unfold Sq mev
  rw [← D.comp_assoc N.eps.hom, N.eps.hom_inv, D.id_comp]

theorem finishSq {u : C.Hom X X} {v : D.Hom (N.obj X) (N.obj X)}
    (p : Sq N (one N X) (one N X) u v) (q : u = C.id X) : v = D.id (N.obj X) := by
  unfold Sq one at p
  rw [q, N.map_id, D.id_comp, D.id_comp] at p
  exact p.symm

def mapped (d : IsDualizable C X) : IsDualizable D (N.obj X) := by
  let t := D.comp (N.mu X d.dual).inv (D.comp (N.map d.coev) N.eps.hom)
  have st : Sq N N.eps.hom (tens N (one N X) (one N d.dual)) d.coev t := by
    rw [tid]
    unfold Sq t
    rw [← D.comp_assoc (N.mu _ _).hom, (N.mu X d.dual).hom_inv, D.id_comp]
  refine ⟨N.obj d.dual, t, mev N d, ?_, ?_⟩
  · exact finishSq N ((sr N X).chain (((sid N X).prod (se N d)).chain
      ((sa N X d.dual X).chain ((st.prod (sid N X)).chain (sl N X).rev)))) d.zig
  · exact finishSq N ((sl N d.dual).chain (((se N d).prod (sid N d.dual)).chain
      ((sa N d.dual X d.dual).rev.chain (((sid N d.dual).prod st).chain
        (sr N d.dual).rev)))) d.zag

theorem uev (C : ClosedSymMonCat) (X E : C.Obj) : Universal C (C.ev X E) :=
  fun _ => ⟨Function.LeftInverse.injective (g := C.curry) C.curry_ev,
    fun f => ⟨C.curry f, C.ev_curry f⟩⟩

theorem ucomp {E : C.Obj} (r : C.Hom (C.tensorObj Z X) E)
    (i : C.Hom Y Z) (j : C.Hom W Y) :
    C.comp r (C.tensorMap (C.comp i j) (C.id X)) =
    C.comp (C.comp r (C.tensorMap i (C.id X))) (C.tensorMap j (C.id X)) := by
  rw [C.comp_assoc, ← C.tensor_comp, C.id_comp]

theorem compareU {E : C.Obj} {r : C.Hom (C.tensorObj Z X) E}
    {s : C.Hom (C.tensorObj Y X) E} (hr : Universal C r) (hs : Universal C s)
    (i : C.Hom Y Z) (hi : C.comp r (C.tensorMap i (C.id X)) = s) : IsIso C i := by
  obtain ⟨j,hj⟩ := (hs Z).2 r
  change C.comp s (C.tensorMap j (C.id X)) = r at hj
  refine ⟨j, (hs Y).1 ?_, (hr Z).1 ?_⟩
  · dsimp only
    rw [ucomp, hj, hi, C.tensor_id, C.comp_id]
  · dsimp only
    rw [ucomp, hi, hj, C.tensor_id, C.comp_id]

theorem positive (E : C.Obj) (d : IsDualizable C X) : IsIso D (hhrPhi C D N X E) := by
  let i := C.curry (standard C X E d)
  have hi : C.comp (C.ev X E) (C.tensorMap i (C.id X)) = standard C X E d := C.ev_curry _
  obtain ⟨j,hj,hk⟩ := compareU (uev C X E) (std X E d) i hi
  let m := N.mu E d.dual
  let u := D.comp (N.map i) m.hom
  let v := D.comp m.inv (N.map j)
  have uv : D.comp u v = D.id _ := by
    unfold u v
    rw [D.comp_assoc, ← D.comp_assoc m.hom, m.hom_inv, D.id_comp, ← N.map_comp, hk, N.map_id]
  have si : Sq N (tens N (one N E) (one N d.dual)) (one N _) i u := by
    rw [tid]
    unfold Sq one
    rw [D.id_comp]
  have sc := (sr N E).chain (((sid N E).prod (se N d)).chain (sa N E d.dual X))
  change Sq N (tens N (tens N (one N E) (one N d.dual)) (one N X)) (one N E) (standard C X E d)
    (standard D (N.obj X) (N.obj E) (mapped N d)) at sc
  rw [← hi] at sc
  have sp := si.prod (sid N X)
  unfold Sq at sc sp
  erw [N.map_comp, D.comp_assoc, sp, tid, ← D.comp_assoc] at sc
  unfold one at sc
  erw [D.id_comp] at sc
  let p := hhrPhi C D N X E
  have hp : D.comp (D.ev (N.obj X) (N.obj E))
      (D.tensorMap (D.comp p u) (D.id (N.obj X))) =
      standard D (N.obj X) (N.obj E) (mapped N d) := by
    rw [ucomp]
    unfold p hhrPhi
    rw [D.ev_curry]
    exact sc
  have ii : IsIso D (D.comp p u) := compareU (uev D _ _) (std _ _ (mapped N d)) _ hp
  obtain ⟨w, hw, hw'⟩ := ii
  change IsIso D p
  refine ⟨D.comp u w, ?_, ?_⟩
  · have h : D.comp w p = v := by
      calc
        _ = D.comp (D.comp w (D.comp p u)) v := by
          rw [D.comp_assoc, D.comp_assoc, uv, D.comp_id]
        _ = v := by rw [hw, D.id_comp]
    rw [D.comp_assoc, h, uv]
  · rw [← D.comp_assoc]
    exact hw'

def simple : ClosedSymMonCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp g f := g && f
  id_comp := by decide
  comp_id := by decide
  comp_assoc := by decide
  tensorObj _ _ := ()
  tensorMap f g := f && g
  tensor_id := by decide
  tensor_comp := by intro _ _ _ _ _ _; decide
  unit := ()
  assoc _ _ _ := ⟨true,true,rfl,rfl⟩
  assoc_nat := by intro _ _ _ _ _ _; decide
  leftUnitor _ := ⟨true,true,rfl,rfl⟩
  leftUnitor_nat := by decide
  rightUnitor _ := ⟨true,true,rfl,rfl⟩
  rightUnitor_nat := by decide
  pentagon := by decide
  triangle := by decide
  braiding _ _ := ⟨true,true,rfl,rfl⟩
  braiding_nat := by decide
  braiding_symm := by decide
  ihom _ _ := ()
  ev _ _ := true
  curry f := f
  ev_curry := by decide
  curry_ev := by decide

def ident (C : ClosedSymMonCat) : StrongSymMonFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  eps := ⟨_,_,C.id_comp (C.id _),C.id_comp (C.id _)⟩
  mu _ _ := ⟨_,_,C.id_comp (C.id _),C.id_comp (C.id _)⟩
  mu_nat := by intros; simp only [C.id_comp, C.comp_id]
  mu_assoc := by intros; simp only [C.tensor_id, C.id_comp, C.comp_id]
  mu_leftUnitor := by intros; simp only [C.tensor_id, C.id_comp, C.comp_id]
  mu_rightUnitor := by intros; simp only [C.tensor_id, C.id_comp, C.comp_id]
  mu_braiding := by intros; simp only [C.id_comp, C.comp_id]

abbrev Vt (I : Type) := f2Prod I f2Ground
abbrev T (I : Type) := F2Tensor (Vt I) (Vt I)
abbrev K := F2Tensor f2Ground f2Ground

def bit : K → Bool :=
  liftBilinear (A := f2Ground) (B := f2Ground) (Z := f2Ground)
    Bool.and (by simp only [f2Ground]; decide) (by simp only [f2Ground]; decide) (by simp only [f2Ground]; decide) (by simp only [f2Ground]; decide)

theorem bitCons (a b : Bool) (l : List (Bool × Bool)) :
    bit (Quot.mk (TensorRel f2Ground f2Ground) ((a,b)::l)) =
    xor (a && b) (bit (Quot.mk (TensorRel f2Ground f2Ground) l)) := rfl

theorem bitInv (t : K) : pureTensor (A := f2Ground) (B := f2Ground) true (bit t) = t := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact Quot.sound (TensorRel.zero_right (A := f2Ground) (B := f2Ground) true)
    | cons p l ih =>
      rcases p with ⟨a,b⟩
      erw [bitCons]
      have h : pureTensor (A := f2Ground) (B := f2Ground) true (a && b) =
          pureTensor (A := f2Ground) (B := f2Ground) a b := by
        cases a
        · exact (Quot.sound (TensorRel.zero_right (A := f2Ground) (B := f2Ground) true)).trans
            (Quot.sound (TensorRel.zero_left (A := f2Ground) (B := f2Ground) b)).symm
        · rfl
      refine (Quot.sound (TensorRel.add_right (A := f2Ground) (B := f2Ground) true
        (a && b) (bit (Quot.mk (TensorRel f2Ground f2Ground) l)))).trans ?_
      exact congrArg₂ f2TensorAdd h ih

theorem equivariant (I : Type) (V : F2Vec) (t : F2Tensor (f2Prod I V) (f2Prod I V)) :
    normPhi I V (swapTensor t) = swapProd I V (normPhi I V t) := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨a,b⟩
      funext q
      have h := congrFun ih q
      refine (congrArg (f2TensorAdd (pureTensor (A := V) (B := V) (b q.1) (a q.2))) h).trans ?_
      let t' := normPhi I V (Quot.mk (TensorRel (f2Prod I V) (f2Prod I V)) l) (q.2,q.1)
      change f2TensorAdd _ (swapTensor t') =
        swapTensor (f2TensorAdd (pureTensor (a q.2) (b q.1)) t')
      generalize t' = r
      induction r using Quot.ind
      rfl

theorem bitAdd (t u : K) : bit (f2TensorAdd t u) = xor (bit t) (bit u) := by
  induction t using Quot.ind with
  | _ l =>
    induction u using Quot.ind with
    | _ m =>
      change bit (Quot.mk (TensorRel f2Ground f2Ground) (l ++ m)) = _
      induction l with
      | nil => exact (f2Ground.zero_add _).symm
      | cons p l ih =>
        rcases p with ⟨a,b⟩
        erw [List.cons_append, bitCons, bitCons a b l, ih]
        exact (f2Ground.add_assoc _ _ _).symm

variable {I : Type}
def pt (a b : I → Bool) : T I := pureTensor (A := Vt I) (B := Vt I) a b
def plus (t u : T I) := f2TensorAdd t u
def nilT (I : Type) : T I := Quot.mk (TensorRel (Vt I) (Vt I)) []
def mat (t : T I) (i j : I) := bit (normPhi I f2Ground t (i,j))

theorem matCons (a b : I → Bool) (l : List ((I → Bool) × (I → Bool))) (i j : I) :
    mat (Quot.mk (TensorRel (Vt I) (Vt I)) ((a,b)::l)) i j =
    xor (a i && b j) (mat (Quot.mk (TensorRel (Vt I) (Vt I)) l) i j) := by
  exact (bitAdd (pureTensor (A := f2Ground) (B := f2Ground) (a i) (b j))
    (normPhi I f2Ground (Quot.mk (TensorRel (Vt I) (Vt I)) l) (i,j))).trans
      (by have h : ∀ a b : Bool, bit (pureTensor (A := f2Ground) (B := f2Ground) a b) = (a && b) := by decide
          rw [h]; rfl)

theorem matPlus (t u : T I) (i j : I) :
    mat (plus t u) i j = xor (mat t i j) (mat u i j) := by
  induction t using Quot.ind with
  | _ l =>
    induction u using Quot.ind with
    | _ m =>
      change mat (Quot.mk _ (l ++ m)) i j = _
      induction l with
      | nil => exact (f2Ground.zero_add _).symm
      | cons p l ih =>
        rcases p with ⟨a,b⟩
        erw [List.cons_append, matCons, matCons a b l, ih]
        exact (f2Ground.add_assoc _ _ _).symm

theorem matPt (a b : I → Bool) (i j : I) : mat (pt a b) i j = (a i && b j) := by
  unfold pt pureTensor
  erw [matCons]
  change xor _ false = _
  simp

theorem interchange (V : F2Vec) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b, V.add_comm b c, V.add_assoc, V.add_assoc]

theorem build [DecidableEq I] (s : Finset I) :
    ∃ R : (I → I → Bool) → T I,
      (∀ M L, R (fun i j => xor (M i j) (L i j)) = plus (R M) (R L)) ∧
      (∀ a b : I → Bool, R (fun i j => a i && b j) =
        pt (fun i => if i ∈ s then a i else false) b) ∧
      (∀ M i j, mat (R M) i j = if i ∈ s then M i j else false) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => nilT I, fun _ _ => rfl, ?_, ?_⟩
    · intro a b
      simp only [Finset.notMem_empty, if_false]
      exact (Quot.sound (TensorRel.zero_left (A := Vt I) (B := Vt I) b)).symm
    · intro M i j
      simp only [Finset.notMem_empty, if_false]
      rfl
  | @insert x s hx ih =>
    obtain ⟨R,hr,ha,hm⟩ := ih
    let e := fun i => if i = x then true else false
    refine ⟨fun M => plus (pt e (M x)) (R M), ?_, ?_, ?_⟩
    · intro M L
      have h : pt e (fun j => xor (M x j) (L x j)) = plus (pt e (M x)) (pt e (L x)) :=
        Quot.sound (TensorRel.add_right (A := Vt I) (B := Vt I) e (M x) (L x))
      dsimp only
      rw [hr, h]
      exact interchange (f2TensorVec (Vt I) (Vt I)) (pt e (M x)) (pt e (L x)) (R M) (R L)
    · intro a b
      let f := fun i => if i = x then a x else false
      let g := fun i => if i ∈ s then a i else false
      have h : pt e (fun j => a x && b j) = pt f b := by
        unfold f
        cases a x
        · simp only [Bool.false_and, ite_self]
          exact (Quot.sound (TensorRel.zero_right (A := Vt I) (B := Vt I) e)).trans
            (Quot.sound (TensorRel.zero_left (A := Vt I) (B := Vt I) b)).symm
        · simp only [Bool.true_and]
          rfl
      have he : (fun i => if i ∈ insert x s then a i else false) =
          fun i => xor (f i) (g i) := by
        funext i
        by_cases hi : i = x
        · subst i; simp [f,g,hx]
        · simp [f,g,hi]
      dsimp only
      rw [ha, h, he]
      exact (Quot.sound (TensorRel.add_left (A := Vt I) (B := Vt I) f g b)).symm
    · intro M i j
      dsimp only
      rw [matPlus, matPt, hm]
      by_cases hi : i = x
      · subst i; simp [e,hx]
      · simp [e,hi]

theorem finiteMat (n : Nat) : Function.Bijective (mat (I := Fin n)) := by
  obtain ⟨R,hr,ha,hm⟩ := build (Finset.univ : Finset (Fin n))
  simp only [Finset.mem_univ, if_true] at ha hm
  have inv : Function.LeftInverse R mat := by
    intro t
    induction t using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        have h := ha (fun _ => false) (fun _ => false)
        exact h.trans (Quot.sound (TensorRel.zero_left (A := Vt (Fin n)) (B := Vt (Fin n))
          (fun _ => false)))
      | cons p l ih =>
        rcases p with ⟨a,b⟩
        let u : T (Fin n) := Quot.mk _ l
        change R (mat (plus (pt a b) u)) = plus (pt a b) u
        have h : mat (plus (pt a b) u) = fun i j => xor (a i && b j) (mat u i j) := by
          funext i j
          erw [matPlus, matPt]
        erw [h, hr, ha a b]
        exact congrArg (plus (pt a b)) ih
  exact ⟨inv.injective, fun M => ⟨R M, funext fun i => funext (hm M i)⟩⟩

theorem finiteRows (t : T Nat) : (Set.range (mat t)).Finite := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil =>
      exact (Set.finite_singleton (fun _ : Nat => false)).subset (by
        rintro _ ⟨i,rfl⟩
        rfl)
    | cons p l ih =>
      rcases p with ⟨a,b⟩
      apply ((Set.finite_univ (α := Bool)).prod ih |>.image
        (fun q => fun j => xor (q.1 && b j) (q.2 j))).subset
      rintro _ ⟨i,rfl⟩
      exact ⟨(a i, mat (Quot.mk (TensorRel (Vt Nat) (Vt Nat)) l) i),
        ⟨Set.mem_univ _,⟨i,rfl⟩⟩, funext fun j => (matCons a b l i j).symm⟩

end OMA.Aux_mo_219524

open OMA.S_mo_219524 OMA.Aux_mo_219524

theorem OMA.solution : type_of% @OMA.S_mo_219524.main := by
  refine ⟨?_, fun _ _ N _ E d => positive N E d, equivariant, ?_, ?_, ?_⟩
  · exact ⟨simple, simple, ident simple, (), ⟨⟨(),true,true,rfl,rfl⟩⟩,
      true, false, Ne.symm Bool.false_ne_true⟩
  · intro n
    constructor
    · intro t u h
      apply (finiteMat n).1
      funext i j
      unfold mat
      rw [h]
    · intro M
      obtain ⟨t,ht⟩ := (finiteMat n).2 (fun i j => bit (M (i,j)))
      refine ⟨t, ?_⟩
      funext p
      rcases p with ⟨i,j⟩
      exact Function.LeftInverse.injective bitInv (congrFun (congrFun ht i) j)
  · funext p
    rcases p with ⟨i,j⟩
    by_cases h : i = j
    · subst j; simp only [swapProd, kroneckerDelta, if_true]; rfl
    · simp only [swapProd, kroneckerDelta, if_neg h, if_neg (Ne.symm h)]; rfl
  · rintro ⟨t,ht⟩
    apply (Set.infinite_range_of_injective (f := mat t) ?_) (finiteRows t)
    intro i j h
    by_contra hn
    have e := congrFun h j
    unfold mat at e
    rw [ht] at e
    simp only [kroneckerDelta, if_neg hn, if_true] at e
    exact Bool.false_ne_true e
