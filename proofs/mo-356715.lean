import OMAStatements.S_mo_356715
import Mathlib

-- Problem: mo-356715
-- Upstream: https://mathoverflow.net/questions/356715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_356715.Aux

section adj
variable {C D : Cat} {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)

theorem rl {X Y} (g : C.Hom X (R.obj Y)) : adj.rightAdj (adj.leftAdj g) = g := by
  unfold Adjunction.rightAdj Adjunction.leftAdj
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc, adj.tri_right, C.comp_id]

theorem lr {X Y} (f : D.Hom (L.obj X) Y) : adj.leftAdj (adj.rightAdj f) = f := by
  unfold Adjunction.rightAdj Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc, adj.counit_nat, ← D.comp_assoc, adj.tri_left, D.id_comp]

theorem r_post {X Y Y'} (f : D.Hom (L.obj X) Y) (k : D.Hom Y Y') :
    adj.rightAdj (D.comp f k) = C.comp (adj.rightAdj f) (R.map k) := by
  unfold Adjunction.rightAdj
  rw [R.map_comp, C.comp_assoc]

theorem r_pre {X X' Y} (h : C.Hom X' X) (f : D.Hom (L.obj X) Y) :
    adj.rightAdj (D.comp (L.map h) f) = C.comp h (adj.rightAdj f) := by
  unfold Adjunction.rightAdj
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc]

theorem l_post {X Y Y'} (f : C.Hom X (R.obj Y)) (k : D.Hom Y Y') :
    adj.leftAdj (C.comp f (R.map k)) = D.comp (adj.leftAdj f) k := by
  unfold Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc, adj.counit_nat, D.comp_assoc]

theorem l_pre {X X' Y} (h : C.Hom X' X) (f : C.Hom X (R.obj Y)) :
    adj.leftAdj (C.comp h f) = D.comp (L.map h) (adj.leftAdj f) := by
  unfold Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc]

theorem r_inj {X Y} {f g : D.Hom (L.obj X) Y} (h : adj.rightAdj f = adj.rightAdj g) : f = g := by
  rw [← lr adj f, h, lr]

theorem l_inj {X Y} {f g : C.Hom X (R.obj Y)} (h : adj.leftAdj f = adj.leftAdj g) : f = g := by
  rw [← rl adj f, h, rl]

theorem r_id (X) : adj.rightAdj (D.id (L.obj X)) = adj.unit X := by
  unfold Adjunction.rightAdj
  rw [R.map_id, C.comp_id]

end adj

theorem pair_ext {C : Cat} (P : HasFiniteProd C) {Z X Y} {h k : C.Hom Z (P.prod X Y)}
    (h1 : C.comp h (P.proj1 X Y) = C.comp k (P.proj1 X Y))
    (h2 : C.comp h (P.proj2 X Y) = C.comp k (P.proj2 X Y)) : h = k := by
  rw [P.pair_unique h, h1, h2, ← P.pair_unique k]

def adjComp {C D E : Cat} {L1 : Functor C D} {R1 : Functor D C} {L2 : Functor D E}
    {R2 : Functor E D} (a : Adjunction L1 R1) (b : Adjunction L2 R2) :
    Adjunction (functorComp L1 L2) (functorComp R2 R1) where
  unit X := a.rightAdj (b.unit (L1.obj X))
  counit Y := b.leftAdj (a.counit (R2.obj Y))
  unit_nat {X X'} f := by
    show C.comp f (a.rightAdj _) = C.comp (a.rightAdj _) (R1.map (R2.map (L2.map (L1.map f))))
    rw [← r_pre, ← r_post, b.unit_nat]
  counit_nat {Y Y'} g := by
    show E.comp (L2.map (L1.map (R1.map (R2.map g)))) (b.leftAdj _) = E.comp (b.leftAdj _) g
    rw [← l_pre, ← l_post, a.counit_nat]
  tri_left X := by
    show E.comp (L2.map (L1.map (a.rightAdj _))) (b.leftAdj _) = E.id _
    have : D.comp (L1.map (a.rightAdj (b.unit (L1.obj X)))) (a.counit _) = b.unit (L1.obj X) :=
      lr a _
    exact (l_pre b _ _).symm.trans ((congrArg b.leftAdj this).trans (b.tri_left _))
  tri_right Y := by
    show C.comp (a.rightAdj _) (R1.map (R2.map (b.leftAdj _))) = C.id _
    have : D.comp (b.unit _) (R2.map (b.leftAdj (a.counit (R2.obj Y)))) = a.counit (R2.obj Y) :=
      rl b _
    exact (r_post a _ _).symm.trans ((congrArg a.rightAdj this).trans (a.tri_right _))

theorem natIso_of_adj {C D : Cat} {L1 L2 : Functor C D} {G : Functor D C}
    (a : Adjunction L1 G) (b : Adjunction L2 G) : Nonempty (NatIso L1 L2) := by
  have key : ∀ {L1 L2 : Functor C D} (a : Adjunction L1 G) (b : Adjunction L2 G) (X),
      D.comp (a.leftAdj (b.unit X)) (b.leftAdj (a.unit X)) = D.id (L1.obj X) := by
    intro L1 L2 a b X
    apply r_inj a
    rw [r_post, rl, r_id]
    exact rl b (a.unit X)
  refine ⟨⟨fun X => ⟨a.leftAdj (b.unit X), b.leftAdj (a.unit X), key a b X, key b a X⟩, ?_⟩⟩
  intro X Y f
  show D.comp (L1.map f) (a.leftAdj _) = D.comp (a.leftAdj _) (L2.map f)
  rw [← l_pre, ← l_post, b.unit_nat]

theorem presProd {C D : Cat} {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    (PC : HasFiniteProd C) (PD : HasFiniteProd D) : Nonempty (PreservesFinProd PD PC R) := by
  have b1 : ∀ X Y, C.comp (adj.rightAdj (PD.pair (adj.leftAdj (PC.proj1 (R.obj X) (R.obj Y)))
      (adj.leftAdj (PC.proj2 (R.obj X) (R.obj Y))))) (R.map (PD.proj1 X Y)) = PC.proj1 _ _ := by
    intro X Y
    rw [← r_post, PD.pair_proj1, rl]
  have b2 : ∀ X Y, C.comp (adj.rightAdj (PD.pair (adj.leftAdj (PC.proj1 (R.obj X) (R.obj Y)))
      (adj.leftAdj (PC.proj2 (R.obj X) (R.obj Y))))) (R.map (PD.proj2 X Y)) = PC.proj2 _ _ := by
    intro X Y
    rw [← r_post, PD.pair_proj2, rl]
  refine ⟨⟨⟨PC.toTerm _, adj.rightAdj (PD.toTerm _), ?_, PC.toTerm_unique _ _⟩,
    fun X Y => ⟨PC.pair (R.map (PD.proj1 X Y)) (R.map (PD.proj2 X Y)),
      adj.rightAdj (PD.pair (adj.leftAdj (PC.proj1 _ _)) (adj.leftAdj (PC.proj2 _ _))), ?_, ?_⟩,
    fun X Y => rfl⟩⟩
  · exact l_inj adj (PD.toTerm_unique _ _)
  · apply l_inj adj
    apply pair_ext PD
    · rw [← l_post, ← l_post, C.comp_assoc, b1, PC.pair_proj1, C.id_comp]
    · rw [← l_post, ← l_post, C.comp_assoc, b2, PC.pair_proj2, C.id_comp]
  · apply pair_ext PC
    · rw [C.comp_assoc, PC.pair_proj1, b1, C.id_comp]
    · rw [C.comp_assoc, PC.pair_proj2, b2, C.id_comp]

section lift
variable {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D} {R : Functor D C}
  (pR : PreservesFinProd PD PC R)

def mm (X Y : D.Obj) : C.Hom (PC.prod (R.obj X) (R.obj Y)) (R.obj (PD.prod X Y)) :=
  (pR.prodIso X Y).bwd

theorem mk {Z X Y} {a : C.Hom Z (R.obj X)} {b : C.Hom Z (R.obj Y)}
    (h : C.Hom Z (R.obj (PD.prod X Y))) (h1 : C.comp h (R.map (PD.proj1 X Y)) = a)
    (h2 : C.comp h (R.map (PD.proj2 X Y)) = b) : C.comp (PC.pair a b) (mm pR X Y) = h := by
  have : PC.pair a b = C.comp h (pR.prodIso X Y).fwd := by
    rw [pR.prodIso_fwd_eq]
    apply pair_ext PC
    · rw [PC.pair_proj1, C.comp_assoc, PC.pair_proj1, h1]
    · rw [PC.pair_proj2, C.comp_assoc, PC.pair_proj2, h2]
  rw [this, C.comp_assoc]
  unfold mm
  rw [(pR.prodIso X Y).fwd_bwd, C.comp_id]

theorem m1 (X Y) : C.comp (mm pR X Y) (R.map (PD.proj1 X Y)) = PC.proj1 _ _ := by
  have h := (pR.prodIso X Y).bwd_fwd
  rw [pR.prodIso_fwd_eq] at h
  have := congrArg (fun k => C.comp k (PC.proj1 _ _)) h
  simp only [C.comp_assoc, PC.pair_proj1, C.id_comp] at this
  exact this

theorem m2 (X Y) : C.comp (mm pR X Y) (R.map (PD.proj2 X Y)) = PC.proj2 _ _ := by
  have h := (pR.prodIso X Y).bwd_fwd
  rw [pR.prodIso_fwd_eq] at h
  have := congrArg (fun k => C.comp k (PC.proj2 _ _)) h
  simp only [C.comp_assoc, PC.pair_proj2, C.id_comp] at this
  exact this

theorem m1' (X Y) {Z} (k : C.Hom (R.obj X) Z) :
    C.comp (mm pR X Y) (C.comp (R.map (PD.proj1 X Y)) k) = C.comp (PC.proj1 _ _) k := by
  rw [← C.comp_assoc, m1]

theorem m2' (X Y) {Z} (k : C.Hom (R.obj Y) Z) :
    C.comp (mm pR X Y) (C.comp (R.map (PD.proj2 X Y)) k) = C.comp (PC.proj2 _ _) k := by
  rw [← C.comp_assoc, m2]

theorem p1' {C : Cat} (P : HasFiniteProd C) {Z X Y T} (f : C.Hom Z X) (g : C.Hom Z Y)
    (k : C.Hom X T) : C.comp (P.pair f g) (C.comp (P.proj1 X Y) k) = C.comp f k := by
  rw [← C.comp_assoc, P.pair_proj1]

theorem p2' {C : Cat} (P : HasFiniteProd C) {Z X Y T} (f : C.Hom Z X) (g : C.Hom Z Y)
    (k : C.Hom Y T) : C.comp (P.pair f g) (C.comp (P.proj2 X Y) k) = C.comp g k := by
  rw [← C.comp_assoc, P.pair_proj2]

theorem m_nat {X X' Y Y'} (f : D.Hom X X') (g : D.Hom Y Y') :
    C.comp (prodMap PC (R.map f) (R.map g)) (mm pR X' Y') =
      C.comp (mm pR X Y) (R.map (prodMap PD f g)) := by
  unfold prodMap
  apply mk
  · rw [C.comp_assoc, ← R.map_comp, PD.pair_proj1, R.map_comp, m1']
  · rw [C.comp_assoc, ← R.map_comp, PD.pair_proj2, R.map_comp, m2']

theorem mpair {Z X Y} (f : D.Hom Z X) (g : D.Hom Z Y) :
    C.comp (PC.pair (R.map f) (R.map g)) (mm pR X Y) = R.map (PD.pair f g) := by
  apply mk
  · rw [← R.map_comp, PD.pair_proj1]
  · rw [← R.map_comp, PD.pair_proj2]

theorem tt (X : D.Obj) : C.comp (PC.toTerm (R.obj X)) pR.termIso.bwd = R.map (PD.toTerm X) := by
  rw [PC.toTerm_unique (PC.toTerm (R.obj X)) (C.comp (R.map (PD.toTerm X)) pR.termIso.fwd),
    C.comp_assoc, pR.termIso.fwd_bwd, C.comp_id]

theorem tz {X Y : D.Obj} (z : D.Hom PD.term Y) :
    C.comp (PC.toTerm (R.obj X)) (C.comp pR.termIso.bwd (R.map z)) =
      R.map (D.comp (PD.toTerm X) z) := by
  rw [← C.comp_assoc, tt, R.map_comp]

theorem assoc_aux {X : D.Obj} (add : D.Hom (PD.prod X X) X)
    (h : D.comp (prodMap PD add (D.id X)) add =
      D.comp (assocMap PD X X X) (D.comp (prodMap PD (D.id X) add) add)) :
    C.comp (prodMap PC (C.comp (mm pR X X) (R.map add)) (C.id (R.obj X)))
      (C.comp (mm pR X X) (R.map add)) =
    C.comp (assocMap PC (R.obj X) (R.obj X) (R.obj X))
      (C.comp (prodMap PC (C.id (R.obj X)) (C.comp (mm pR X X) (R.map add)))
        (C.comp (mm pR X X) (R.map add))) := by
  let μ : C.Hom (PC.prod (PC.prod (R.obj X) (R.obj X)) (R.obj X))
      (R.obj (PD.prod (PD.prod X X) X)) :=
    C.comp (prodMap PC (mm pR X X) (C.id (R.obj X))) (mm pR _ _)
  have μ1 : C.comp μ (R.map (PD.proj1 _ _)) = C.comp (PC.proj1 _ _) (mm pR X X) := by
    show C.comp (C.comp _ _) _ = _
    rw [C.comp_assoc, m1]; exact PC.pair_proj1 _ _
  have μ2 : C.comp μ (R.map (PD.proj2 _ _)) = PC.proj2 _ _ := by
    show C.comp (C.comp _ _) _ = _
    rw [C.comp_assoc, m2]; exact (PC.pair_proj2 _ _).trans (C.comp_id _)
  have e1 : C.comp (prodMap PC (C.comp (mm pR X X) (R.map add)) (C.id (R.obj X))) (mm pR X X) =
      C.comp μ (R.map (prodMap PD add (D.id X))) := by
    refine mk pR _ ?_ ?_
    · unfold prodMap
      rw [C.comp_assoc, ← R.map_comp, PD.pair_proj1, R.map_comp, ← C.comp_assoc, μ1, C.comp_assoc]
    · unfold prodMap
      rw [C.comp_assoc, ← R.map_comp, PD.pair_proj2, D.comp_id, μ2, C.comp_id]
  have e2 : C.comp (PC.pair (C.comp (PC.proj1 (PC.prod (R.obj X) (R.obj X)) (R.obj X))
        (PC.proj2 _ _)) (PC.proj2 _ _)) (mm pR X X) =
      C.comp μ (R.map (PD.pair (D.comp (PD.proj1 (PD.prod X X) X) (PD.proj2 _ _))
        (PD.proj2 _ _))) := by
    refine mk pR _ ?_ ?_
    · rw [C.comp_assoc, ← R.map_comp, PD.pair_proj1, R.map_comp, ← C.comp_assoc, μ1,
        C.comp_assoc, m2]
    · rw [C.comp_assoc, ← R.map_comp, PD.pair_proj2, μ2]
  have e3 : C.comp (assocMap PC (R.obj X) (R.obj X) (R.obj X))
      (prodMap PC (C.id (R.obj X)) (C.comp (mm pR X X) (R.map add))) =
      PC.pair (C.comp (PC.proj1 _ _) (PC.proj1 _ _))
        (C.comp μ (R.map (D.comp (PD.pair (D.comp (PD.proj1 (PD.prod X X) X) (PD.proj2 _ _))
        (PD.proj2 _ _)) add))) := by
    unfold assocMap prodMap
    apply pair_ext PC
    · rw [C.comp_assoc, PC.pair_proj1, PC.pair_proj1, p1', C.comp_id]
    · rw [C.comp_assoc, PC.pair_proj2, PC.pair_proj2, p2', ← C.comp_assoc, e2, R.map_comp,
        C.comp_assoc]
  have e4 : C.comp (C.comp (assocMap PC (R.obj X) (R.obj X) (R.obj X))
      (prodMap PC (C.id (R.obj X)) (C.comp (mm pR X X) (R.map add)))) (mm pR X X) =
      C.comp μ (R.map (D.comp (assocMap PD X X X) (prodMap PD (D.id X) add))) := by
    rw [e3]
    unfold assocMap prodMap
    refine mk pR _ ?_ ?_
    · rw [C.comp_assoc, ← R.map_comp, D.comp_assoc, PD.pair_proj1, p1', D.comp_id, R.map_comp,
        ← C.comp_assoc, μ1, C.comp_assoc, m1]
    · rw [C.comp_assoc, ← R.map_comp, D.comp_assoc, PD.pair_proj2, p2']
  have e5 := congrArg (fun k => C.comp k (R.map add)) e4
  have e6 := congrArg (fun k => C.comp k (R.map add)) e1
  have e7 := congrArg (fun k => C.comp μ (R.map k)) h
  clear_value μ
  simp only [C.comp_assoc, D.comp_assoc, R.map_comp] at e5 e6 e7
  exact e6.trans (e7.trans e5.symm)

def RSobj (S : RingObj) (A : InternalModObj S D PD) : InternalModObj S C PC where
  obj := R.obj A.obj
  zeroMap := C.comp pR.termIso.bwd (R.map A.zeroMap)
  addMap := C.comp (mm pR _ _) (R.map A.addMap)
  negMap := R.map A.negMap
  smulMap r := R.map (A.smulMap r)
  add_assoc := assoc_aux pR _ A.add_assoc
  add_comm := by
    have : C.comp (swapMap PC (R.obj A.obj) (R.obj A.obj)) (mm pR _ _) =
        C.comp (mm pR _ _) (R.map (swapMap PD A.obj A.obj)) := by
      unfold swapMap
      apply mk
      · rw [C.comp_assoc, ← R.map_comp, PD.pair_proj1, m2]
      · rw [C.comp_assoc, ← R.map_comp, PD.pair_proj2, m1]
    rw [← C.comp_assoc, this, C.comp_assoc, ← R.map_comp, A.add_comm]
  zero_add := by
    rw [tz, ← R.map_id, ← C.comp_assoc, mpair, ← R.map_comp, A.zero_add]
  add_zero := by
    rw [tz, ← R.map_id, ← C.comp_assoc, mpair, ← R.map_comp, A.add_zero]
  add_left_neg := by
    rw [tz, ← R.map_id, ← C.comp_assoc, mpair, ← R.map_comp, A.add_left_neg]
  one_smul := by rw [A.one_smul, R.map_id]
  mul_smul r s := by rw [A.mul_smul, R.map_comp]
  smul_add r := by
    rw [← C.comp_assoc, m_nat, C.comp_assoc, C.comp_assoc, ← R.map_comp, ← R.map_comp, A.smul_add]
  add_smul r s := by
    rw [← C.comp_assoc, mpair, ← R.map_comp, A.add_smul]

theorem rs_zero {X Y : D.Obj} (a : D.Hom PD.term X) (b : D.Hom PD.term Y) (g : D.Hom X Y)
    (h : D.comp a g = b) : C.comp (C.comp pR.termIso.bwd (R.map a)) (R.map g) =
      C.comp pR.termIso.bwd (R.map b) := by
  rw [C.comp_assoc, ← R.map_comp, h]

theorem rs_add {X Y : D.Obj} (a : D.Hom (PD.prod X X) X) (b : D.Hom (PD.prod Y Y) Y)
    (g : D.Hom X Y) (h : D.comp a g = D.comp (prodMap PD g g) b) :
    C.comp (C.comp (mm pR X X) (R.map a)) (R.map g) =
      C.comp (prodMap PC (R.map g) (R.map g)) (C.comp (mm pR Y Y) (R.map b)) := by
  rw [← C.comp_assoc (prodMap PC _ _), m_nat, C.comp_assoc, C.comp_assoc, ← R.map_comp,
    ← R.map_comp, h]

def RSmap (S : RingObj) {A B : InternalModObj S D PD} (g : InternalModHom A B) :
    InternalModHom (RSobj pR S A) (RSobj pR S B) where
  hom := R.map g.hom
  map_zero := rs_zero pR _ _ _ g.map_zero
  map_add := rs_add pR _ _ _ g.map_add
  map_neg := by
    show C.comp (R.map _) _ = C.comp _ (R.map _)
    rw [← R.map_comp, ← R.map_comp, g.map_neg]
  map_smul r := by
    show C.comp (R.map _) _ = C.comp _ (R.map _)
    rw [← R.map_comp, ← R.map_comp, g.map_smul]

theorem hom_ext {S : RingObj} {C : Cat} {P : HasFiniteProd C} {A B : InternalModObj S C P}
    {f g : InternalModHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def RSf (S : RingObj) : Functor (internalModCat S D PD) (internalModCat S C PC) where
  obj := RSobj pR S
  map := RSmap pR S
  map_id X := hom_ext (R.map_id _)
  map_comp f g := hom_ext (R.map_comp _ _)

end lift

section quillen
variable {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {M : ModelStructure C PC} {N : ModelStructure D PD}
    {L : Functor C D} {R : Functor D C}

theorem refl_w (qa : QuillenAdjunction M N L R) (h : IsQuillenEquivalence qa) {A B : D.Obj}
    (g : D.Hom A B) (hA : N.IsFibrant A) (hB : N.IsFibrant B) (hg : M.W (R.map g)) : N.W g := by
  obtain ⟨Q, i, p, hi, _, hp, _⟩ := M.factor_cof_afib (M.fromInit (R.obj A))
  have hQ : M.IsCofibrant Q := by
    unfold ModelStructure.IsCofibrant
    rw [M.fromInit_unique (M.fromInit Q) i]; exact hi
  have h1 : N.W (qa.adj.leftAdj p) := by
    apply (h hQ hA _).2
    rw [rl]; exact hp
  have h2 : N.W (D.comp (qa.adj.leftAdj p) g) := by
    apply (h hQ hB _).2
    rw [r_post, rl]; exact M.w_two_of_three_comp hp hg
  exact N.w_two_of_three_left h1 h2

theorem brown (qa : QuillenAdjunction M N L R) {A B : D.Obj}
    (g : D.Hom A B) (hA : N.IsFibrant A) (hB : N.IsFibrant B) (hg : N.W g) : M.W (R.map g) := by
  obtain ⟨Z, i, p, _, hi, hp, hip⟩ := N.factor_acof_fib (PD.pair (D.id A) g)
  have f1 := N.fib_comp hp (N.fib_proj1_of_fib (X := A) hB)
  have f2 := N.fib_comp hp (N.fib_proj2_of_fib (Y := B) hA)
  have c1 : D.comp i (D.comp p (PD.proj1 A B)) = D.id A := by
    rw [← D.comp_assoc, hip, PD.pair_proj1]
  have c2 : D.comp i (D.comp p (PD.proj2 A B)) = g := by
    rw [← D.comp_assoc, hip, PD.pair_proj2]
  have w1 := N.w_two_of_three_left hi (by rw [c1]; exact N.w_id A)
  have w2 := N.w_two_of_three_left hi (by rw [c2]; exact hg)
  have r1 := qa.right_preserves_afib _ f1 w1
  have r2 := qa.right_preserves_afib _ f2 w2
  have ri : M.W (R.map i) := by
    apply M.w_two_of_three_right r1
    rw [← R.map_comp, c1, R.map_id]; exact M.w_id _
  rw [← c2, R.map_comp]
  exact M.w_two_of_three_comp ri r2

theorem bc_aux (qa : QuillenAdjunction M N L R) (h : IsQuillenEquivalence qa) {X : C.Obj}
    {Z Y : D.Obj} (hX : M.IsCofibrant X) (hY : N.IsFibrant Y) (u : C.Hom X (R.obj Z))
    (hu : N.W (qa.adj.leftAdj u)) (f : D.Hom Z Y) : N.W f ↔ M.W (C.comp u (R.map f)) := by
  have e := h hX hY (D.comp (qa.adj.leftAdj u) f)
  rw [r_post, rl] at e
  exact Iff.trans ⟨fun k => N.w_two_of_three_comp hu k, fun k => N.w_two_of_three_left hu k⟩ e

end quillen

theorem part1 (C D : Cat) (PC : HasFiniteProd C) (PD : HasFiniteProd D)
        (M : ModelStructure C PC) (N : ModelStructure D PD)
        (L : Functor C D) (R : Functor D C)
        (qa : QuillenAdjunction M N L R) (S : RingObj) (pR : PreservesFinProd PD PC R)
        (TM : TransferredModModel S M) (TN : TransferredModModel S N)
              (LS : Functor (internalModCat S C PC) (internalModCat S D PD))
              (adjS : Adjunction LS (RSf pR S))
              (h1 : ∀ {A B} (i : InternalModHom A B), TM.model.Cof i → TN.model.Cof (LS.map i))
              (h2 : ∀ {A B} (i : InternalModHom A B), TM.model.Cof i → TM.model.W i → TN.model.W (LS.map i))
              (h3 : ∀ {A}, TM.model.IsCofibrant A → TN.model.IsCofibrant (LS.obj A)) :
            ∃ (qaS : QuillenAdjunction TM.model TN.model LS (RSf pR S)),
              qaS.adj = adjS ∧
              (∀ (FM : Functor C (internalModCat S C PC))
                  (FN : Functor D (internalModCat S D PD))
                  (_ : Adjunction FM (forgetMod S C PC))
                  (_ : Adjunction FN (forgetMod S D PD)),
                Nonempty (NatIso (functorComp FM LS) (functorComp L FN))) ∧
              (IsQuillenEquivalence qa →
                ∀ {A B : InternalModObj S D PD} (g : InternalModHom A B),
                  TN.model.IsFibrant A → TN.model.IsFibrant B →
                  TM.model.W ((RSf pR S).map g) → TN.model.W g) ∧
              (IsQuillenEquivalence qa →
                (∀ (A : InternalModObj S C PC),
                  TM.model.IsCofibrant A →
                  M.IsCofibrant A.obj ∧
                  N.W (beckChevalleyMap qa.adj adjS (fun _ => rfl) A)) →
                IsQuillenEquivalence qaS) := by
  refine ⟨⟨adjS, ?_, ?_, fun i => h1 i, fun i => h2 i, fun h => h3 h, ?_⟩, rfl, ?_, ?_, ?_⟩
  · intro X Y p hp
    exact (TM.fib_iff _).2 (qa.right_preserves_fib _ ((TN.fib_iff _).1 hp))
  · intro X Y p hp hw
    exact (TM.w_iff _).2 (qa.right_preserves_afib _ ((TN.fib_iff _).1 hp) ((TN.w_iff _).1 hw))
  · intro Y hY
    exact (TM.fibrant_iff _).2 (qa.right_preserves_fibrant ((TN.fibrant_iff _).1 hY))
  · intro FM FN a b
    have x := adjComp a adjS
    have y := adjComp qa.adj b
    exact natIso_of_adj (G := functorComp (forgetMod S D PD) R) x y
  · intro h A B g hA hB hg
    exact (TN.w_iff _).2 (refl_w qa h _ ((TN.fibrant_iff _).1 hA) ((TN.fibrant_iff _).1 hB)
      ((TM.w_iff _).1 hg))
  · intro h hbc X Y hX hY f
    obtain ⟨hc, hw⟩ := hbc X hX
    have hw' : N.W (qa.adj.leftAdj (Y := (LS.obj X).obj) (adjS.unit X).hom) := hw
    exact (TN.w_iff _).trans ((bc_aux qa h hc ((TN.fibrant_iff _).1 hY) _ hw' f.hom).trans
      (TM.w_iff (adjS.rightAdj f)).symm)

section spectra
variable {C D : SuspModelCat} {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
  (adj : Adjunction L R) (α : NatIso (functorComp C.susp L) (functorComp L D.susp))

theorem s_ext {C : SuspModelCat} {E F : SpectrumObj C} {f g : SpectrumHom E F}
    (h : ∀ n, f.map n = g.map n) : f = g := by
  cases f; cases g; cases (funext h); rfl

def af (X : C.cat.Obj) : D.cat.Hom (L.obj (C.susp.obj X)) (D.susp.obj (L.obj X)) := (α.app X).fwd
def ab (X : C.cat.Obj) : D.cat.Hom (D.susp.obj (L.obj X)) (L.obj (C.susp.obj X)) := (α.app X).bwd
theorem afb (X) : D.cat.comp (af α X) (ab α X) = D.cat.id _ := (α.app X).fwd_bwd
theorem abf (X) : D.cat.comp (ab α X) (af α X) = D.cat.id _ := (α.app X).bwd_fwd
theorem afn {X Y} (f : C.cat.Hom X Y) : D.cat.comp (L.map (C.susp.map f)) (af α Y) =
    D.cat.comp (af α X) (D.susp.map (L.map f)) := α.naturality f
theorem abn {X Y} (f : C.cat.Hom X Y) : D.cat.comp (ab α X) (L.map (C.susp.map f)) =
    D.cat.comp (D.susp.map (L.map f)) (ab α Y) := by
  rw [← D.cat.comp_id (L.map (C.susp.map f)), ← afb α Y, ← D.cat.comp_assoc (L.map _), afn,
    ← D.cat.comp_assoc, ← D.cat.comp_assoc, abf, D.cat.id_comp]

def SpL : Functor (spectrumCat C) (spectrumCat D) where
  obj E := ⟨fun n => L.obj (E.level n), fun n => D.cat.comp (ab α _) (L.map (E.bond n))⟩
  map f := ⟨fun n => L.map (f.map n), fun n => by
    show D.cat.comp (D.cat.comp _ _) _ = D.cat.comp _ (D.cat.comp _ _)
    rw [D.cat.comp_assoc, ← L.map_comp, f.comm, L.map_comp, ← D.cat.comp_assoc, abn,
      D.cat.comp_assoc]⟩
  map_id X := s_ext fun n => L.map_id _
  map_comp f g := s_ext fun n => L.map_comp _ _

def SpR : Functor (spectrumCat D) (spectrumCat C) where
  obj F := ⟨fun n => R.obj (F.level n), fun n => adj.rightAdj
    (D.cat.comp (af α _) (D.cat.comp (D.susp.map (adj.counit _)) (F.bond n)))⟩
  map f := ⟨fun n => R.map (f.map n), fun n => by
    show C.cat.comp (adj.rightAdj _) _ = C.cat.comp _ (adj.rightAdj _)
    rw [← r_post, ← r_pre]
    congr 1
    rw [← D.cat.comp_assoc (L.map _), afn, D.cat.comp_assoc, D.cat.comp_assoc, D.cat.comp_assoc,
      f.comm, ← D.cat.comp_assoc (D.susp.map (L.map _)), ← D.susp.map_comp, adj.counit_nat,
      D.susp.map_comp, D.cat.comp_assoc]⟩
  map_id X := s_ext fun n => R.map_id _
  map_comp f g := s_ext fun n => R.map_comp _ _

theorem unit_comm {X X' : C.cat.Obj} (b : C.cat.Hom (C.susp.obj X) X') :
    C.cat.comp b (adj.unit X') = C.cat.comp (C.susp.map (adj.unit X))
      (adj.rightAdj (D.cat.comp (af α (R.obj (L.obj X))) (D.cat.comp
        (D.susp.map (adj.counit (L.obj X))) (D.cat.comp (ab α X) (L.map b))))) := by
  rw [← r_pre, adj.unit_nat, ← D.cat.comp_assoc (L.map _), afn, D.cat.comp_assoc,
    ← D.cat.comp_assoc (D.susp.map (L.map _)), ← D.susp.map_comp, adj.tri_left,
    D.susp.map_id, D.cat.id_comp, ← D.cat.comp_assoc, afb, D.cat.id_comp]
  rfl

theorem counit_comm {Y Y' : D.cat.Obj} (b : D.cat.Hom (D.susp.obj Y) Y') :
    D.cat.comp (D.cat.comp (ab α (R.obj Y)) (L.map (adj.rightAdj (D.cat.comp (af α (R.obj Y))
      (D.cat.comp (D.susp.map (adj.counit Y)) b))))) (adj.counit Y') =
    D.cat.comp (D.susp.map (adj.counit Y)) b := by
  rw [D.cat.comp_assoc]
  refine (congrArg (D.cat.comp _) (lr adj _)).trans ?_
  rw [← D.cat.comp_assoc, abf, D.cat.id_comp]

def spAdj : Adjunction (SpL α) (SpR adj α) where
  unit E := ⟨fun n => adj.unit _, fun n => unit_comm adj α (E.bond n)⟩
  counit F := ⟨fun n => adj.counit _, fun n => counit_comm adj α (F.bond n)⟩
  unit_nat f := s_ext fun n => adj.unit_nat _
  counit_nat f := s_ext fun n => adj.counit_nat _
  tri_left X := s_ext fun n => adj.tri_left _
  tri_right X := s_ext fun n => adj.tri_right _

def Phi {X : C.cat.Obj} {Y : D.cat.Obj} (h : C.cat.Hom X (R.obj (D.loop.obj Y))) :
    C.cat.Hom X (C.loop.obj (R.obj Y)) :=
  C.qa.adj.rightAdj (adj.rightAdj (D.cat.comp (af α X) (D.qa.adj.leftAdj (adj.leftAdj h))))

def Psi {X : C.cat.Obj} {Y : D.cat.Obj} (h : C.cat.Hom X (C.loop.obj (R.obj Y))) :
    C.cat.Hom X (R.obj (D.loop.obj Y)) :=
  adj.rightAdj (D.qa.adj.rightAdj (D.cat.comp (ab α X) (adj.leftAdj (C.qa.adj.leftAdj h))))

theorem PsiPhi {X Y} (h : C.cat.Hom X (R.obj (D.loop.obj Y))) : Psi adj α (Phi adj α h) = h := by
  unfold Psi Phi
  rw [lr, lr, ← D.cat.comp_assoc, abf, D.cat.id_comp, rl, rl]

theorem PhiPsi {X Y} (h : C.cat.Hom X (C.loop.obj (R.obj Y))) : Phi adj α (Psi adj α h) = h := by
  unfold Psi Phi
  rw [lr, lr, ← D.cat.comp_assoc, afb, D.cat.id_comp, rl, rl]

theorem Phi_nat {X X' Y} (z : C.cat.Hom X' X) (h : C.cat.Hom X (R.obj (D.loop.obj Y))) :
    Phi adj α (C.cat.comp z h) = C.cat.comp z (Phi adj α h) := by
  unfold Phi
  rw [l_pre, l_pre, ← D.cat.comp_assoc, ← afn, D.cat.comp_assoc, r_pre, r_pre]

theorem Psi_nat {X X' Y} (z : C.cat.Hom X' X) (h : C.cat.Hom X (C.loop.obj (R.obj Y))) :
    Psi adj α (C.cat.comp z h) = C.cat.comp z (Psi adj α h) := by
  unfold Psi
  rw [l_pre, l_pre, ← D.cat.comp_assoc, abn, D.cat.comp_assoc, r_pre, r_pre]

def theta (Y : D.cat.Obj) : Iso C.cat (R.obj (D.loop.obj Y)) (C.loop.obj (R.obj Y)) where
  fwd := Phi adj α (C.cat.id _)
  bwd := Psi adj α (C.cat.id _)
  fwd_bwd := by rw [← Psi_nat, C.cat.comp_id, PsiPhi]
  bwd_fwd := by rw [← Phi_nat, C.cat.comp_id, PhiPsi]

theorem bond_aux {X Y : D.cat.Obj} (b : D.cat.Hom (D.susp.obj X) Y) :
    C.qa.adj.rightAdj (adj.rightAdj (D.cat.comp (af α (R.obj X))
      (D.cat.comp (D.susp.map (adj.counit X)) b))) =
    C.cat.comp (R.map (D.qa.adj.rightAdj b)) (Phi adj α (C.cat.id (R.obj (D.loop.obj Y)))) := by
  rw [← Phi_nat, C.cat.comp_id]
  unfold Phi
  have : adj.leftAdj (R.map (D.qa.adj.rightAdj b)) =
      D.cat.comp (adj.counit _) (D.qa.adj.rightAdj b) := adj.counit_nat _
  rw [this, l_pre, lr]

theorem adjBond_eq(F : SpectrumObj D) (n : Nat) :
    ((SpR adj α).obj F).adjBond n =
      C.cat.comp (R.map (F.adjBond n)) (theta adj α (F.level (n + 1))).fwd :=
  bond_aux adj α (F.bond n)

theorem adjBond_W (F : SpectrumObj D) (n : Nat) :
    C.model.W (((SpR adj α).obj F).adjBond n) ↔ C.model.W (R.map (F.adjBond n)) := by
  rw [adjBond_eq]
  have := C.model.w_iso (theta adj α (F.level (n + 1)))
  exact ⟨fun h => C.model.w_two_of_three_right this h, fun h => C.model.w_two_of_three_comp h this⟩

theorem omega_of_levelW {C : SuspModelCat} {E G : SpectrumObj C} (g : SpectrumHom E G)
    (hg : LevelW g) (hE : IsOmegaSpectrum E) (hG : LevelFibrant G) : IsOmegaSpectrum G := by
  refine ⟨hG, fun n => ?_⟩
  have e : C.cat.comp (E.adjBond n) (C.loop.map (g.map (n+1))) =
      C.cat.comp (g.map n) (G.adjBond n) := by
    unfold SpectrumObj.adjBond
    rw [← r_post, ← r_pre, g.comm]
  apply C.model.w_two_of_three_left (hg n)
  rw [← e]
  exact C.model.w_two_of_three_comp (hE.2 n) (brown C.qa _ (hE.1 _) (hG _) (hg _))

theorem extend {C : Cat} {P : HasFiniteProd C} (M : ModelStructure C P) {A B F : C.Obj}
    (i : C.Hom A B) (hc : M.Cof i) (hw : M.W i) (hF : M.IsFibrant F) (f : C.Hom A F) :
    ∃ l, C.comp i l = f := by
  obtain ⟨l, h, _⟩ := M.lift_acof_fib i (P.toTerm F) f (P.toTerm B) hc hw hF (P.toTerm_unique _ _)
  exact ⟨l, h⟩

end spectra

theorem part2 (C D : SuspModelCat) (L : Functor C.cat D.cat)
        (R : Functor D.cat C.cat)
        (qa : QuillenAdjunction C.model D.model L R)
        (α : NatIso (functorComp C.susp L) (functorComp L D.susp)) :
      ∃ (SpL : Functor (spectrumCat C) (spectrumCat D))
        (SpR : Functor (spectrumCat D) (spectrumCat C))
        (spAdj : Adjunction SpL SpR),
        (∀ {E F} (p : SpectrumHom E F), LevelFib p → LevelFib (SpR.map p)) ∧
        (∀ {E F} (p : SpectrumHom E F), LevelFib p → LevelW p → LevelW (SpR.map p)) ∧
        (∀ E, IsOmegaSpectrum E → IsOmegaSpectrum (SpR.obj E)) ∧
        (IsQuillenEquivalence qa →
          (∀ {E F}, LevelCofibrant E → LevelFibrant F →
            ∀ (f : SpectrumHom (SpL.obj E) F), LevelW f ↔ LevelW (spAdj.rightAdj f)) ∧
          (∀ F, LevelFibrant F → IsOmegaSpectrum (SpR.obj F) → IsOmegaSpectrum F) ∧
          (∀ (SC : StableSpectrumModel C) (SD : StableSpectrumModel D)
              (sqa : QuillenAdjunction SC.model SD.model SpL SpR),
            sqa.adj = spAdj →
            IsQuillenEquivalence sqa)) := by
  have hR : ∀ E, IsOmegaSpectrum E → IsOmegaSpectrum ((SpR qa.adj α).obj E) := by
    intro E hE
    refine ⟨fun n => qa.right_preserves_fibrant (hE.1 n), fun n => ?_⟩
    rw [adjBond_W]
    exact brown qa _ (hE.1 _) (D.qa.right_preserves_fibrant (hE.1 _)) (hE.2 n)
  refine ⟨SpL α, SpR qa.adj α, spAdj qa.adj α, fun p h n => qa.right_preserves_fib _ (h n),
    fun p h h' n => qa.right_preserves_afib _ (h n) (h' n), hR, fun h => ?_⟩
  have lev : ∀ {E F}, LevelCofibrant E → LevelFibrant F →
      ∀ (f : SpectrumHom ((SpL α).obj E) F), LevelW f ↔ LevelW ((spAdj qa.adj α).rightAdj f) :=
    fun hE hF f => ⟨fun k n => (h (hE n) (hF n) (f.map n)).1 (k n),
      fun k n => (h (hE n) (hF n) (f.map n)).2 (k n)⟩
  have refl : ∀ F, LevelFibrant F → IsOmegaSpectrum ((SpR qa.adj α).obj F) →
      IsOmegaSpectrum F := by
    intro F hF hO
    refine ⟨hF, fun n => ?_⟩
    exact refl_w qa h _ (hF _) (D.qa.right_preserves_fibrant (hF _))
      ((adjBond_W qa.adj α F n).1 (hO.2 n))
  refine ⟨lev, refl, ?_⟩
  intro SC SD sqa hs E F hE hF f
  rw [hs]
  obtain ⟨E', i, p, hic, hiw, hp, _⟩ :=
    SC.model.factor_acof_fib (SC.finProd.toTerm E)
  have hE'f : SC.model.IsFibrant E' := by
    unfold ModelStructure.IsFibrant
    rw [SC.finProd.toTerm_unique (SC.finProd.toTerm E') p]; exact hp
  have hE'c : SC.model.IsCofibrant E' := by
    unfold ModelStructure.IsCofibrant
    rw [SC.model.fromInit_unique (SC.model.fromInit E')
      ((spectrumCat C).comp (SC.model.fromInit E) i)]
    exact SC.model.cof_comp hE hic
  have oE := (SC.fibrant_iff_omega _).1 hE'f
  have oF := (SD.fibrant_iff_omega _).1 hF
  have cE := SC.cofibrant_implies_levelCofibrant _ hE'c
  have wi := sqa.left_preserves_acof i hic hiw
  obtain ⟨f', hf'⟩ := extend SD.model _ (sqa.left_preserves_cof i hic) wi hF f
  subst hf'
  rw [r_pre]
  have a1 : SD.model.W f' ↔ SC.model.W ((spAdj qa.adj α).rightAdj f') := by
    refine Iff.trans ?_ ((lev cE oF.1 f').trans
      (SC.stableW_iff_levelW_of_omega _ oE (hR _ oF)).symm)
    refine ⟨fun hw => ?_, fun hw => SD.levelW_implies_stableW _ hw⟩
    obtain ⟨Z, q, qc, qw, hZ⟩ := SD.level_fib_repl ((SpL α).obj E')
    obtain ⟨sc, sw⟩ := SD.level_acof_is_stable_acof q qc qw
    have oZ : IsOmegaSpectrum Z := refl Z hZ
      (omega_of_levelW _ ((lev cE hZ q).1 qw) oE (fun n => qa.right_preserves_fibrant (hZ n)))
    obtain ⟨k, hk⟩ := extend SD.model q sc sw hF f'
    subst hk
    have kw := (SD.stableW_iff_levelW_of_omega k oZ oF).1 (SD.model.w_two_of_three_left sw hw)
    exact fun n => D.model.w_two_of_three_comp (qw n) (kw n)
  exact ⟨fun k => SC.model.w_two_of_three_comp hiw (a1.1 (SD.model.w_two_of_three_left wi k)),
    fun k => SD.model.w_two_of_three_comp wi (a1.2 (SC.model.w_two_of_three_left hiw k))⟩

/-! Concrete realization -/

def triv (C : Cat) (P : HasFiniteProd C) (i0 : C.Obj) (fi : ∀ X, C.Hom i0 X)
    (fu : ∀ {X} (f g : C.Hom i0 X), f = g) : ModelStructure C P where
  init := i0
  fromInit := fi
  fromInit_unique := fu
  W := fun _ => True
  Cof := fun {X Y} f => ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y
  Fib := fun _ => True
  w_id _ := trivial
  w_iso _ := trivial
  w_two_of_three_comp _ _ := trivial
  w_two_of_three_left _ _ := trivial
  w_two_of_three_right _ _ := trivial
  cof_id X := ⟨C.id X, C.id_comp _, C.id_comp _⟩
  cof_comp := by
    rintro X Y Z f g ⟨f', h1, h2⟩ ⟨g', h3, h4⟩
    refine ⟨C.comp g' f', ?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc g, h3, C.id_comp, h1]
    · rw [C.comp_assoc, ← C.comp_assoc f', h2, C.id_comp, h4]
  fib_id _ := trivial
  fib_comp _ _ := trivial
  fib_proj1_of_fib _ := trivial
  fib_proj2_of_fib _ := trivial
  factor_acof_fib {X Y} f :=
    ⟨X, C.id X, f, ⟨C.id X, C.id_comp _, C.id_comp _⟩, trivial, trivial, C.id_comp _⟩
  factor_cof_afib {X Y} f :=
    ⟨X, C.id X, f, ⟨C.id X, C.id_comp _, C.id_comp _⟩, trivial, trivial, C.id_comp _⟩
  lift_acof_fib := by
    rintro A B X Y i p u v ⟨g, h1, h2⟩ _ _ h
    refine ⟨C.comp g u, ?_, ?_⟩
    · rw [← C.comp_assoc, h1, C.id_comp]
    · rw [C.comp_assoc, h, ← C.comp_assoc, h2, C.id_comp]

inductive U : Type
  | e : U
  | u : U
  | z : U
  | p : U → U → U

def El : U → Type
  | .e => Empty
  | .u => Unit
  | .z => Int
  | .p a b => El a × El b

def cc : Cat where
  Obj := U
  Hom a b := El a → El b
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def pp : HasFiniteProd cc where
  term := U.u
  toTerm _ := fun _ => ()
  toTerm_unique _ _ := funext fun _ => rfl
  prod := U.p
  proj1 _ _ := fun x => x.1
  proj2 _ _ := fun x => x.2
  pair f g := fun x => (f x, g x)
  pair_proj1 _ _ := rfl
  pair_proj2 _ _ := rfl
  pair_unique _ := rfl

def mc : ModelStructure cc pp := triv cc pp U.e (fun _ x => nomatch (show Empty from x))
  (fun _ _ => funext fun x => nomatch (show Empty from x))

def idF (C : Cat) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def C0 : SuspModelCat where
  cat := cc
  finProd := pp
  model := mc
  susp := idF cc
  loop := idF cc
  qa :=
    { adj := ⟨fun X => cc.id X, fun X => cc.id X, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl⟩
      right_preserves_fib := fun _ h => h
      right_preserves_afib := fun _ _ h => h
      left_preserves_cof := fun _ h => h
      left_preserves_acof := fun _ _ h => h
      left_preserves_cofibrant := fun h => h
      right_preserves_fibrant := fun h => h }

abbrev MO := InternalModObj intRing cc pp

def zmod : MO where
  obj := U.u
  zeroMap := fun _ => ()
  addMap := fun _ => ()
  negMap := fun _ => ()
  smulMap _ := fun _ => ()
  add_assoc := rfl
  add_comm := rfl
  zero_add := rfl
  add_zero := rfl
  add_left_neg := rfl
  one_smul := rfl
  mul_smul _ _ := rfl
  smul_add _ := rfl
  add_smul _ _ := rfl

def pmod (A B : MO) : MO where
  obj := U.p A.obj B.obj
  zeroMap := fun x => (A.zeroMap x, B.zeroMap x)
  addMap := fun x => (A.addMap (x.1.1, x.2.1), B.addMap (x.1.2, x.2.2))
  negMap := fun x => (A.negMap x.1, B.negMap x.2)
  smulMap r := fun x => (A.smulMap r x.1, B.smulMap r x.2)
  add_assoc := funext fun x => Prod.ext
    (congrFun A.add_assoc ((x.1.1.1, x.1.2.1), x.2.1))
    (congrFun B.add_assoc ((x.1.1.2, x.1.2.2), x.2.2))
  add_comm := funext fun x => Prod.ext
    (congrFun A.add_comm (x.1.1, x.2.1)) (congrFun B.add_comm (x.1.2, x.2.2))
  zero_add := funext fun x => Prod.ext (congrFun A.zero_add x.1) (congrFun B.zero_add x.2)
  add_zero := funext fun x => Prod.ext (congrFun A.add_zero x.1) (congrFun B.add_zero x.2)
  add_left_neg := funext fun x => Prod.ext
    (congrFun A.add_left_neg x.1) (congrFun B.add_left_neg x.2)
  one_smul := funext fun x => Prod.ext (congrFun A.one_smul x.1) (congrFun B.one_smul x.2)
  mul_smul r s := funext fun x => Prod.ext
    (congrFun (A.mul_smul r s) x.1) (congrFun (B.mul_smul r s) x.2)
  smul_add r := funext fun x => Prod.ext
    (congrFun (A.smul_add r) (x.1.1, x.2.1)) (congrFun (B.smul_add r) (x.1.2, x.2.2))
  add_smul r s := funext fun x => Prod.ext
    (congrFun (A.add_smul r s) x.1) (congrFun (B.add_smul r s) x.2)

def modProd : HasFiniteProd (internalModCat intRing cc pp) where
  term := zmod
  toTerm _ := ⟨fun _ => (), rfl, rfl, rfl, fun _ => rfl⟩
  toTerm_unique _ _ := hom_ext (funext fun _ => rfl)
  prod := pmod
  proj1 _ _ := ⟨fun x => x.1, rfl, rfl, rfl, fun _ => rfl⟩
  proj2 _ _ := ⟨fun x => x.2, rfl, rfl, rfl, fun _ => rfl⟩
  pair f g := ⟨fun x => (f.hom x, g.hom x),
    funext fun x => Prod.ext (congrFun f.map_zero x) (congrFun g.map_zero x),
    funext fun x => Prod.ext (congrFun f.map_add x) (congrFun g.map_add x),
    funext fun x => Prod.ext (congrFun f.map_neg x) (congrFun g.map_neg x),
    fun r => funext fun x => Prod.ext (congrFun (f.map_smul r) x) (congrFun (g.map_smul r) x)⟩
  pair_proj1 _ _ := hom_ext rfl
  pair_proj2 _ _ := hom_ext rfl
  pair_unique _ := hom_ext rfl

def fromZ (X : MO) : InternalModHom zmod X where
  hom := fun _ => X.zeroMap ()
  map_zero := rfl
  map_add := funext fun _ => (congrFun X.zero_add (X.zeroMap ())).symm
  map_neg := funext fun _ =>
    (congrFun X.add_left_neg (X.zeroMap ())).symm.trans
      (congrFun X.add_zero (X.negMap (X.zeroMap ())))
  map_smul r := funext fun _ => by
    let a : El X.obj := X.smulMap r (X.zeroMap ())
    have h1 : a = X.addMap (a, a) :=
      (congrArg (X.smulMap r) (congrFun X.zero_add (X.zeroMap ()))).symm.trans
        (congrFun (X.smul_add r) (X.zeroMap (), X.zeroMap ()))
    have h2 : X.addMap (X.negMap a, a) = X.zeroMap () := congrFun X.add_left_neg a
    have h3 : X.addMap (X.addMap (X.negMap a, a), a) =
      X.addMap (X.negMap a, X.addMap (a, a)) := congrFun X.add_assoc ((X.negMap a, a), a)
    have h4 : X.addMap (X.zeroMap (), a) = a := congrFun X.zero_add a
    show X.zeroMap () = a
    rw [← h1, h2, h4] at h3
    exact h3.symm

def TM0 : TransferredModModel intRing C0.model where
  finProd := modProd
  model := triv _ modProd zmod fromZ (fun f g => hom_ext (f.map_zero.trans g.map_zero.symm))
  w_iff _ := Iff.rfl
  fib_iff _ := Iff.rfl
  fibrant_iff _ := Iff.rfl

def spProd : HasFiniteProd (spectrumCat C0) where
  term := ⟨fun _ => U.u, fun _ => fun _ => ()⟩
  toTerm _ := ⟨fun _ => fun _ => (), fun _ => rfl⟩
  toTerm_unique _ _ := s_ext fun _ => funext fun _ => rfl
  prod E F := ⟨fun n => U.p (E.level n) (F.level n), fun n => fun x => (E.bond n x.1, F.bond n x.2)⟩
  proj1 _ _ := ⟨fun _ => fun x => x.1, fun _ => rfl⟩
  proj2 _ _ := ⟨fun _ => fun x => x.2, fun _ => rfl⟩
  pair f g := ⟨fun n => fun x => (f.map n x, g.map n x),
    fun n => funext fun x => Prod.ext (congrFun (f.comm n) x) (congrFun (g.comm n) x)⟩
  pair_proj1 _ _ := s_ext fun _ => rfl
  pair_proj2 _ _ := s_ext fun _ => rfl
  pair_unique _ := s_ext fun _ => rfl

def sp0 : SpectrumObj C0 := ⟨fun _ => U.e, fun _ => fun x => x⟩

def SC0 : StableSpectrumModel C0 where
  finProd := spProd
  model := triv _ spProd sp0
    (fun _ => ⟨fun _ x => (nomatch (show Empty from x)),
      fun _ => funext fun x => nomatch (show Empty from x)⟩)
    (fun _ _ => s_ext fun _ => funext fun x => nomatch (show Empty from x))
  levelW_implies_stableW _ _ := trivial
  stableW_iff_levelW_of_omega _ _ _ := ⟨fun _ _ => trivial, fun _ => trivial⟩
  fibrant_iff_omega _ := ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun _ => trivial⟩
  cofibrant_implies_levelCofibrant := by
    rintro E ⟨g, h1, h2⟩ n
    exact ⟨g.map n, funext fun x => (nomatch (show Empty from x)),
      funext fun x => nomatch (show Empty from g.map n x)⟩
  level_acof_is_stable_acof := by
    intro E F f h _
    refine ⟨?_, trivial⟩
    have h1 := fun n => (h n).choose_spec.1
    have h2 := fun n => (h n).choose_spec.2
    refine ⟨⟨fun n => (h n).choose, fun n => funext fun x => ?_⟩, s_ext h1, s_ext h2⟩
    have a := congrFun (f.comm n) ((h n).choose x)
    have b := congrFun (h2 n) x
    have c := congrFun (h1 (n+1)) (E.bond n ((h n).choose x))
    refine Eq.trans ?_ c
    refine congrArg (h (n+1)).choose ?_
    exact (a.trans (congrArg (F.bond n) b)).symm
  level_fib_repl E := ⟨E, (spectrumCat C0).id E,
    fun _ => ⟨fun x => x, rfl, rfl⟩, fun _ => trivial, fun _ => trivial⟩

def zm : MO where
  obj := U.z
  zeroMap := fun _ => (0 : Int)
  addMap := fun x => Int.add x.1 x.2
  negMap := fun x => Int.neg x
  smulMap r := fun x => Int.mul r x
  add_assoc := funext fun x => Int.add_assoc x.1.1 x.1.2 x.2
  add_comm := funext fun x => Int.add_comm x.2 x.1
  zero_add := funext fun x => Int.zero_add x
  add_zero := funext fun x => Int.add_zero x
  add_left_neg := funext fun x => Int.add_left_neg x
  one_smul := funext fun x => Int.one_mul x
  mul_smul r s := funext fun x => Int.mul_assoc r s x
  smul_add r := funext fun x => Int.mul_add r x.1 x.2
  add_smul r s := funext fun x => Int.add_mul r s x

theorem ne01 : (fun _ => (0 : Int) : Unit → Int) ≠ fun _ => 1 := fun h =>
  absurd (congrFun h ()) (by decide)

end OMA.S_mo_356715.Aux

open OMA.S_mo_356715 OMA.S_mo_356715.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_356715.main := by
  refine ⟨?_, part2, ?_⟩
  · intro C D PC PD M N L R qa S
    refine ⟨presProd qa.adj PC PD, fun pR => ⟨RSf pR S, fun _ => rfl, fun _ => rfl, ?_⟩⟩
    intro TM TN LS adjS h1 h2 h3
    exact part1 C D PC PD M N L R qa S pR TM TN LS adjS h1 h2 h3
  · exact ⟨C0, TM0, SC0, zm, fun _ => (0 : Int), fun _ => (1 : Int),
      ⟨fun _ => U.z, fun _ => fun x => x⟩, ne01, ⟨fun _ => trivial, fun _ => trivial⟩,
      fun _ => (0 : Int), fun _ => (1 : Int), ne01⟩
