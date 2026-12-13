import OMAStatements.S_mo_503994
import Mathlib

-- Problem: mo-503994
-- Upstream: https://mathoverflow.net/questions/503994
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_503994.X503994

theorem comp_nil' {Q : Quiver} {u v : Q.V} (p : Path Q u v) : p.comp (Path.nil u) = p := by
  induction p with
  | nil => rfl
  | cons b q ih => exact congrArg (Path.cons b) ih

theorem comp_assoc' {Q : Quiver} {u v w x : Q.V} (r : Path Q w x) (q : Path Q v w)
    (p : Path Q u v) : (r.comp q).comp p = r.comp (q.comp p) := by
  induction r with
  | nil => rfl
  | cons b r ih => exact congrArg (Path.cons b) ih

theorem rev_comp' {Q : Quiver} {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) :
    (q.comp p).rev = p.rev.comp q.rev := by
  induction q with
  | nil => rw [Path.comp.eq_1, Path.rev.eq_1, comp_nil']
  | cons b q ih => rw [Path.comp.eq_2, Path.rev.eq_2, Path.rev.eq_2, ih, comp_assoc']

theorem evalPath_comp' {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q R S)
    {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) (x : (S u).carrier) :
    N.evalPath (q.comp p) x = N.evalPath q (N.evalPath p x) := by
  induction q with
  | nil => rw [Path.comp.eq_1, Rep.evalPath.eq_1]
  | cons b q ih => rw [Path.comp.eq_2, Rep.evalPath.eq_2, Rep.evalPath.eq_2, ih]

theorem evalPath_add' {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q R S)
    {u v : Q.V} (p : Path Q u v) (x y : (S u).carrier) :
    N.evalPath p ((S u).add x y) = (S v).add (N.evalPath p x) (N.evalPath p y) := by
  induction p with
  | nil => simp only [Rep.evalPath.eq_1]
  | cons b q ih => simp only [Rep.evalPath.eq_2, ih, N.arrMap_add]

theorem evalPath_smul' {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q R S)
    {u v : Q.V} (p : Path Q u v) (r : R) (x : (S u).carrier) :
    N.evalPath p ((S u).smul r x) = (S v).smul r (N.evalPath p x) := by
  induction p with
  | nil => simp only [Rep.evalPath.eq_1]
  | cons b q ih => simp only [Rep.evalPath.eq_2, ih, N.arrMap_smul]

theorem ev_single {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q.op R S)
    (a : Q.A) (x : (S (Q.tgt a)).carrier) :
    N.evalPath (Path.cons (Q := Q) a (Path.nil (Q := Q) (Q.src a))).rev x = N.arrMap a x := by
  rw [Path.rev.eq_2, Path.rev.eq_1, Path.comp.eq_1, Rep.evalPath.eq_2, Rep.evalPath.eq_1]

theorem sumR_eq {R : Type} [CommRing R] (l : List R) : sumR l = l.sum := by
  induction l with
  | nil => rfl
  | cons r t ih => simp [sumR, ih]

theorem evalCoeff_eq {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (x : PathLin Q R) (p : AnyPath Q) :
    evalCoeff x p = (x.map (fun t => if pathEqBool t.2.2.2 p.2.2 then t.1 else 0)).sum := by
  unfold evalCoeff
  rw [sumR_eq]

theorem evalCoeff_perm {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {x y : PathLin Q R} (h : x.Perm y) (p : AnyPath Q) : evalCoeff x p = evalCoeff y p := by
  rw [evalCoeff_eq, evalCoeff_eq]
  exact (h.map _).sum_eq

theorem sum_flatMap' {α β R : Type} [AddCommMonoid R] (L : List α) (F : α → List β)
    (g : β → R) : ((L.flatMap F).map g).sum = (L.map (fun a => ((F a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_swap' {α β R : Type} [AddCommMonoid R] (x : List α) (y : List β) (h : α → β → R) :
    (x.map (fun a => (y.map (h a)).sum)).sum =
      (y.map (fun b => (x.map (fun a => h a b)).sum)).sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add]

theorem flatMap_map' {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ) :
    (l.map f).flatMap g = l.flatMap (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun r => g (f a) ++ r) ih

theorem mulTerm_op {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V]
    (t₁ t₂ : R × AnyPath Q) :
    (mulTerm t₁ t₂).map (fun t => (t.1, opAnyPath t.2)) =
      mulTerm (t₂.1, opAnyPath t₂.2) (t₁.1, opAnyPath t₁.2) := by
  obtain ⟨c₁, s₁, e₁, p₁⟩ := t₁
  obtain ⟨c₂, s₂, e₂, p₂⟩ := t₂
  by_cases h : e₂ = s₁
  · subst e₂
    have hl : mulTerm (c₁, (⟨s₁, e₁, p₁⟩ : AnyPath Q)) (c₂, ⟨s₂, s₁, p₂⟩) =
        [(c₁ * c₂, ⟨s₂, e₁, p₁.comp p₂⟩)] := dif_pos rfl
    have hr : mulTerm (c₂, opAnyPath (⟨s₂, s₁, p₂⟩ : AnyPath Q)) (c₁, opAnyPath ⟨s₁, e₁, p₁⟩) =
        [(c₂ * c₁, ⟨e₁, s₂, p₂.rev.comp p₁.rev⟩)] := dif_pos rfl
    rw [hl, hr]
    show [(c₁ * c₂, (⟨e₁, s₂, (p₁.comp p₂).rev⟩ : AnyPath Q.op))] = _
    rw [rev_comp', mul_comm]
  · have hl : mulTerm (c₁, (⟨s₁, e₁, p₁⟩ : AnyPath Q)) (c₂, ⟨s₂, e₂, p₂⟩) = [] := dif_neg h
    have hr : mulTerm (c₂, opAnyPath (⟨s₂, e₂, p₂⟩ : AnyPath Q)) (c₁, opAnyPath ⟨s₁, e₁, p₁⟩) =
        [] := dif_neg (fun h' => h h'.symm)
    rw [hl, hr]
    rfl

theorem part1 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (x y : PathLin Q R) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (mulPathLin x y)) p =
      evalCoeff (mulPathLin (opPathLin y) (opPathLin x)) p := by
  have e1 : opPathLin (mulPathLin x y) = x.flatMap (fun t₁ => y.flatMap
      (fun t₂ => mulTerm (t₂.1, opAnyPath t₂.2) (t₁.1, opAnyPath t₁.2))) := by
    simp only [mulPathLin, opPathLin, List.map_flatMap, mulTerm_op]
  have e2 : mulPathLin (opPathLin y) (opPathLin x) = y.flatMap (fun t₂ => x.flatMap
      (fun t₁ => mulTerm (t₂.1, opAnyPath t₂.2) (t₁.1, opAnyPath t₁.2))) := by
    simp only [mulPathLin, opPathLin, flatMap_map']
  rw [e1, e2, evalCoeff_eq, evalCoeff_eq]
  simp only [sum_flatMap']
  exact sum_swap' x y _

theorem cda_cons {Q : Quiver} {R : Type} [DecidableEq Q.A] (k : R) (a : Q.A) {u : Q.V}
    (b : Q.A) (q : Path Q u (Q.src b)) (pref : Path Q (Q.tgt b) u) :
    cyclicDerivAux k a (Path.cons b q) pref =
      (if b = a then [(k, (⟨Q.tgt b, Q.src b, q.comp pref⟩ : AnyPath Q))] else []) ++
        cyclicDerivAux k a q (pref.comp (Path.cons b (Path.nil (Q.src b)))) := by
  rw [cyclicDerivAux.eq_2]
  by_cases h : b = a
  · simp only [if_pos h, List.singleton_append]
  · simp only [if_neg h, List.nil_append]

theorem cda_app {Q : Quiver} {R : Type} [DecidableEq Q.A] (k : R) (a : Q.A) {s w v : Q.V}
    (X : Path Q w v) (Z : Path Q s w) : ∀ (pref : Path Q v s),
    cyclicDerivAux k a (X.comp Z) pref =
      cyclicDerivAux k a X (Z.comp pref) ++ cyclicDerivAux k a Z (pref.comp X) := by
  induction X with
  | nil =>
    intro pref
    simp only [Path.comp.eq_1, comp_nil', cyclicDerivAux.eq_1, List.nil_append]
  | cons c X' ih =>
    intro pref
    have e1 := cda_cons k a c (X'.comp Z) pref
    have e2 := cda_cons k a c X' (Z.comp pref)
    have e3 := ih (pref.comp (Path.cons c (Path.nil (Q.src c))))
    rw [comp_assoc'] at e1 e2 e3
    refine e1.trans ?_
    rw [e3, e2, List.append_assoc]
    try rfl

theorem cda_single {Q : Quiver} {R : Type} [DecidableEq Q.A] (k : R) (a : Q.A) (b : Q.A)
    (P : Path Q (Q.tgt b) (Q.src b)) :
    cyclicDerivAux k a (Path.cons b (Path.nil (Q.src b))) P =
      (if b = a then [(k, (⟨Q.tgt b, Q.src b, P⟩ : AnyPath Q))] else []) := by
  rw [cda_cons, cyclicDerivAux.eq_1, List.append_nil, Path.comp.eq_1]

theorem cda_op {Q : Quiver} {R : Type} [DecidableEq Q.A] (k : R) (a : Q.A) {u v : Q.V}
    (cur : Path Q u v) : ∀ (pref : Path Q v u),
    (cyclicDerivAux k a cur pref).map (fun t => (t.1, opAnyPath t.2)) =
      (cyclicDerivAux (Q := Q.op) k a cur.rev pref.rev).reverse := by
  induction cur with
  | nil =>
    intro pref
    simp only [cyclicDerivAux.eq_1, Path.rev.eq_1, List.map_nil, List.reverse_nil]
  | cons b q ih =>
    intro pref
    rw [cda_cons, List.map_append, ih, Path.rev.eq_2]
    rw [cda_app (Q := Q.op), cda_single (Q := Q.op), List.reverse_append, rev_comp',
      Path.rev.eq_2, Path.rev.eq_1, Path.comp.eq_1]
    try congr 1
    try (by_cases h : b = a
         · simp only [if_pos h, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
             List.nil_append, opAnyPath, rev_comp']
         · simp only [if_neg h, List.map_nil, List.reverse_nil])

theorem perm_flatMap' {α β γ : Type} (W : List α) (g : α → γ) (F : α → List β)
    (G : γ → List β) (h : ∀ t, (F t).Perm (G (g t))) :
    (W.flatMap F).Perm ((W.map g).flatMap G) := by
  induction W with
  | nil => exact List.Perm.refl _
  | cons t W ih => exact (h t).append ih

theorem cdp_perm {Q : Quiver} {R : Type} [DecidableEq Q.A] (a : Q.A) (W : Potential Q R) :
    (opPathLin (cyclicDerivPot a W)).Perm (cyclicDerivPot (Q := Q.op) a (opPotential W)) := by
  unfold opPathLin cyclicDerivPot opPotential
  rw [List.map_flatMap]
  apply perm_flatMap'
  intro t
  rw [cda_op, Path.rev.eq_1]
  exact List.reverse_perm _

theorem part2 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (a : Q.A) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (cyclicDerivPot a W)) p =
      evalCoeff (cyclicDerivPot (Q := Q.op) a (opPotential W)) p :=
  evalCoeff_perm (cdp_perm a W) p

theorem foldr_perm_rmod {R : Type} [CommRing R] (Mo : RMod R) {α : Type}
    (f : α → Mo.carrier → Mo.carrier)
    (hf : ∀ t acc, f t acc = Mo.add (f t Mo.zero) acc)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (z : Mo.carrier) : l₁.foldr f z = l₂.foldr f z := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [List.foldr_cons, List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    rw [hf y (f x _), hf x (List.foldr f z l), hf x (f y _), hf y (List.foldr f z l)]
    rw [← Mo.add_assoc, Mo.add_comm (f y Mo.zero) (f x Mo.zero), Mo.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem jac_transfer {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (S : Q.V → RMod R) (N : Rep Q.op R S)
    (act : ∀ {u v : Q.V}, Path Q u v → (S v).carrier → (S u).carrier)
    (hact : ∀ {u v : Q.V} (P : Path Q u v) (y : (S v).carrier), act P y = N.evalPath P.rev y)
    (a : Q.A) (x : (S (Q.src a)).carrier) :
    N.evalLinAt (Q.src a) (Q.tgt a) (cyclicDerivPot (Q := Q.op) a (opPotential W)) x =
    (cyclicDerivPot a W).foldr
      (fun t acc =>
        if h₁ : t.2.1 = Q.tgt a then
          if h₂ : t.2.2.1 = Q.src a then
            (S (Q.tgt a)).add
              ((S (Q.tgt a)).smul t.1 (h₁ ▸ act t.2.2.2 (h₂ ▸ x)))
              acc
          else acc
        else acc)
      (S (Q.tgt a)).zero := by
  have key : ∀ (c : R) (s e : Q.V) (P : Path Q s e) (acc : (S (Q.tgt a)).carrier),
      (if h₁ : e = Q.src a then
        if h₂ : s = Q.tgt a then
          (S (Q.tgt a)).add ((S (Q.tgt a)).smul c (h₂ ▸ N.evalPath P.rev (h₁ ▸ x))) acc
        else acc
      else acc) =
      (if h₁ : s = Q.tgt a then
        if h₂ : e = Q.src a then
          (S (Q.tgt a)).add ((S (Q.tgt a)).smul c (h₁ ▸ act P (h₂ ▸ x))) acc
        else acc
      else acc) := by
    intro c s e P acc
    by_cases h₁ : s = Q.tgt a
    · subst s
      by_cases h₂ : e = Q.src a
      · subst e
        rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, hact]
        try rfl
      · rw [dif_neg h₂, dif_pos rfl, dif_neg h₂]
    · by_cases h₂ : e = Q.src a
      · subst e
        rw [dif_pos rfl, dif_neg h₁, dif_neg h₁]
      · rw [dif_neg h₂, dif_neg h₁]
  unfold Rep.evalLinAt
  refine (foldr_perm_rmod (S (Q.tgt a)) _ ?_ (cdp_perm a W).symm _).trans ?_
  · intro t acc
    by_cases h₁ : t.2.1 = Q.src a
    · by_cases h₂ : t.2.2.1 = Q.tgt a
      · simp only [dif_pos h₁, dif_pos h₂, RMod.add_zero]
      · simp only [dif_pos h₁, dif_neg h₂, RMod.zero_add]
    · simp only [dif_neg h₁, RMod.zero_add]
  · rw [opPathLin, List.foldr_map]
    congr 1
    funext t acc
    obtain ⟨c, s, e, P⟩ := t
    exact key c s e P acc

theorem key_rev {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S) {u v : Q.V}
    (P : Path Q u v) (y : (S v).carrier) :
    (rightJacModToOpRep M).evalPath P.rev y = M.actR P y := by
  induction P with
  | nil => rw [Path.rev.eq_1, Rep.evalPath.eq_1, M.actR_nil]
  | cons b q ih =>
    rw [Path.rev.eq_2, evalPath_comp', ih, Rep.evalPath.eq_2, Rep.evalPath.eq_1]
    exact (M.actR_comp (Path.cons b (Path.nil (Q.src b))) q y).symm

def toOpX {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S) :
    JacRep Q.op R (opPotential W) S where
  toRep := rightJacModToOpRep M
  jac_zero a x :=
    (jac_transfer W S (rightJacModToOpRep M) M.actR (fun P y => (key_rev M P y).symm) a x).trans
      (M.jac_zero a x)

def ofOpX {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (N : JacRep Q.op R (opPotential W) S) :
    RightJacMod Q R W S where
  actR p x := N.toRep.evalPath p.rev x
  actR_add p x y := evalPath_add' N.toRep p.rev x y
  actR_smul p r x := evalPath_smul' N.toRep p.rev r x
  actR_nil v x := by simp only [Path.rev.eq_1, Rep.evalPath.eq_1]
  actR_comp q p x := by
    show N.toRep.evalPath (q.comp p).rev x = N.toRep.evalPath p.rev (N.toRep.evalPath q.rev x)
    rw [rev_comp', evalPath_comp']
  jac_zero a x :=
    (jac_transfer W S N.toRep (fun P y => N.toRep.evalPath P.rev y) (fun P y => rfl) a x).symm.trans
      (N.jac_zero a x)

theorem rjm_ext {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M N : RightJacMod Q R W S)
    (h : ∀ (u v : Q.V) (p : Path Q u v) x, M.actR p x = N.actR p x) : M = N := by
  obtain ⟨f, _, _, _, _, _⟩ := M
  obtain ⟨g, _, _, _, _, _⟩ := N
  have hfg : @f = @g := by
    funext u v p x
    exact h u v p x
  subst hfg
  rfl

theorem jr_ext {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M N : JacRep Q R W S)
    (h : ∀ a x, M.arrMap a x = N.arrMap a x) : M = N := by
  obtain ⟨⟨f, _, _⟩, _⟩ := M
  obtain ⟨⟨g, _, _⟩, _⟩ := N
  have hfg : f = g := by
    funext a x
    exact h a x
  subst hfg
  rfl

theorem part3 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (S : Q.V → RMod R) :
    ∃ (toOp : RightJacMod Q R W S → JacRep Q.op R (opPotential W) S)
      (ofOp : JacRep Q.op R (opPotential W) S → RightJacMod Q R W S),
      (∀ M, (toOp M).toRep = rightJacModToOpRep M) ∧
      (∀ N u v (p : Path Q u v) x, (ofOp N).actR p x = opRepActR N.toRep p x) ∧
      (∀ M, ofOp (toOp M) = M) ∧
      (∀ N, toOp (ofOp N) = N) := by
  refine ⟨toOpX, ofOpX, fun M => rfl, fun N u v p x => rfl, fun M => ?_, fun N => ?_⟩
  · apply rjm_ext
    intro u v p x
    exact key_rev M p x
  · apply jr_ext
    intro a x
    exact ev_single N.toRep a x

theorem evalEnd_comp {Q : Quiver} {R : Type} [CommRing R] (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) {X : C.Obj}
    {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) (g : (C.Hom (T w) X).carrier) :
    C.comp g (evalEndPath C T phi (q.comp p)) =
      C.comp (C.comp g (evalEndPath C T phi q)) (evalEndPath C T phi p) := by
  induction q with
  | nil => rw [Path.comp.eq_1, evalEndPath.eq_1, C.comp_id]
  | cons b q ih =>
    rw [Path.comp.eq_2, evalEndPath.eq_2, evalEndPath.eq_2]
    rw [C.comp_assoc g (phi b) (evalEndPath C T phi (q.comp p)), ih,
      C.comp_assoc g (phi b) (evalEndPath C T phi q)]

theorem lc_comp_zero {R : Type} [CommRing R] (C : LinCat R) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).carrier) : C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  have h := C.comp_add_right g (C.Hom X Y).zero (C.Hom X Y).zero
  rw [(C.Hom X Y).add_zero] at h
  have h2 := congrArg (fun z => (C.Hom X Z).add ((C.Hom X Z).neg (C.comp g (C.Hom X Y).zero)) z) h
  simp only [← RMod.add_assoc, RMod.neg_add_cancel, RMod.zero_add] at h2
  exact h2.symm

theorem jac_end {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) (X : C.Obj) (a : Q.A)
    (x : (C.Hom (T (Q.src a)) X).carrier) (L : PathLin Q R) :
    L.foldr (fun t acc =>
        if h₁ : t.2.1 = Q.tgt a then
          if h₂ : t.2.2.1 = Q.src a then
            (C.Hom (T (Q.tgt a)) X).add
              ((C.Hom (T (Q.tgt a)) X).smul t.1
                (h₁ ▸ C.comp (h₂ ▸ x) (evalEndPath C T phi t.2.2.2)))
              acc
          else acc
        else acc) (C.Hom (T (Q.tgt a)) X).zero =
      C.comp x (evalEndLin C T phi (Q.tgt a) (Q.src a) L) := by
  unfold evalEndLin
  induction L with
  | nil => exact (lc_comp_zero C x).symm
  | cons t L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    obtain ⟨c, s, e, P⟩ := t
    dsimp only
    by_cases h₁ : s = Q.tgt a
    · subst s
      by_cases h₂ : e = Q.src a
      · subst e
        rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, C.comp_add_right,
          C.comp_smul_right]
      · rw [dif_pos rfl, dif_pos rfl, dif_neg h₂, dif_neg h₂]
    · rw [dif_neg h₁, dif_neg h₁]

theorem part4 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) :
    (∀ a : Q.A,
        evalEndLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) =
          (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero) →
      ∀ X : C.Obj,
        ∃ M : RightJacMod Q R W (fun v => C.Hom (T v) X),
          ∀ (a : Q.A) (g : (C.Hom (T (Q.tgt a)) X).carrier),
            (rightJacModToOpRep M).arrMap a g = C.comp g (phi a) := by
  intro hJ X
  refine ⟨{ actR := fun p g => C.comp g (evalEndPath C T phi p),
            actR_add := fun p x y => C.comp_add_left x y _,
            actR_smul := fun p r x => C.comp_smul_left r x _,
            actR_nil := fun v x => by simp only [evalEndPath.eq_1, C.comp_id],
            actR_comp := fun q p x => evalEnd_comp C T phi q p x,
            jac_zero := fun a x => (jac_end C T phi X a x (cyclicDerivPot a W)).trans
              ((congrArg (C.comp x) (hJ a)).trans (lc_comp_zero C x)) }, ?_⟩
  intro a g
  show C.comp g (evalEndPath C T phi (Path.cons a (Path.nil (Q.src a)))) = _
  rw [evalEndPath.eq_2, evalEndPath.eq_1, C.comp_id]

def arrMap3 (R : Type) [CommRing R] : ∀ a : A3,
    (space3 R (quiver3.op.src a)).carrier → (space3 R (quiver3.op.tgt a)).carrier
  | .alpha => fun x => x
  | .beta => fun _ => (0 : R)
  | .gamma => fun _ => PUnit.unit

theorem part5 (R : Type) [CommRing R] :
    cyclicDerivPot A3.alpha (pot3 R) = [(1, pathGammaBeta)] ∧
      cyclicDerivPot A3.beta (pot3 R) = [(1, pathAlphaGamma)] ∧
      cyclicDerivPot A3.gamma (pot3 R) = [(1, pathBetaAlpha)] ∧
      ∃ N : JacRep quiver3.op R (opPotential (pot3 R)) (space3 R),
        ∀ x : R, N.arrMap A3.alpha x = x := by
  refine ⟨?_, ?_, ?_, ⟨⟨arrMap3 R, ?_, ?_⟩, ?_⟩, fun x => rfl⟩
  · simp only [cyclicDerivPot, pot3, cycle3, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cyclicDerivAux.eq_2, cyclicDerivAux.eq_1]
    try rfl
  · simp only [cyclicDerivPot, pot3, cycle3, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cyclicDerivAux.eq_2, cyclicDerivAux.eq_1]
    try rfl
  · simp only [cyclicDerivPot, pot3, cycle3, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cyclicDerivAux.eq_2, cyclicDerivAux.eq_1]
    try rfl
  · intro a x y
    cases a
    · rfl
    · show (0 : R) = 0 + 0
      simp
    · rfl
  · intro a r x
    cases a
    · rfl
    · show (0 : R) = r * 0
      simp
    · rfl
  · intro a x
    cases a
    · simp only [Rep.evalLinAt, cyclicDerivPot, opPotential, pot3, cycle3, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Path.rev.eq_2,
        Path.rev.eq_1, Path.comp.eq_1, Path.comp.eq_2, cyclicDerivAux.eq_2,
        cyclicDerivAux.eq_1, List.foldr_cons, List.foldr_nil, Rep.evalPath.eq_1,
        Rep.evalPath.eq_2, ↓reduceIte, reduceCtorEq]
      show (1 : R) * 0 + 0 = 0
      simp
    · rfl
    · simp only [Rep.evalLinAt, cyclicDerivPot, opPotential, pot3, cycle3, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Path.rev.eq_2,
        Path.rev.eq_1, Path.comp.eq_1, Path.comp.eq_2, cyclicDerivAux.eq_2,
        cyclicDerivAux.eq_1, List.foldr_cons, List.foldr_nil, Rep.evalPath.eq_1,
        Rep.evalPath.eq_2, ↓reduceIte, reduceCtorEq]
      show (1 : R) * 0 + 0 = 0
      simp

end OMA.S_mo_503994.X503994

theorem OMA.solution : type_of% @OMA.S_mo_503994.main :=
  ⟨OMA.S_mo_503994.X503994.part1, OMA.S_mo_503994.X503994.part2,
    OMA.S_mo_503994.X503994.part3, OMA.S_mo_503994.X503994.part4,
    OMA.S_mo_503994.X503994.part5⟩
