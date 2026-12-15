import OMAStatements.S_mo_273297
import Mathlib

-- Problem: mo-273297
-- Upstream: https://mathoverflow.net/questions/273297
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_273297
open OMA.S_mo_273297
noncomputable section

variable (X : PointedSpace)
def j : (JamesSpace X).carrier → List X.carrier :=
  Quotient.lift (jamesReduce X) fun _ _ h => h

lemma ji : Function.Injective (j X) := by
  intro a b
  refine Quotient.inductionOn₂ (s₁ := jamesSetoid X) (s₂ := jamesSetoid X) a b ?_
  exact fun _ _ h => Quotient.sound h

lemma jm (a b) : j X (jamesMul X a b) = j X a ++ j X b := by
  refine Quotient.inductionOn₂ (s₁ := jamesSetoid X) (s₂ := jamesSetoid X) a b ?_
  intro p q
  change jamesReduce X (jamesRawAppend p q) = jamesReduce X p ++ jamesReduce X q
  simp [jamesReduce, jamesRawAppend, List.ofFn_fin_append]

lemma jo : j X (jamesOne X) = [] := rfl

lemma jc (x) : j X (jamesIncl X x) = [x].filter (fun y => by classical exact decide (y ≠ X.pt)) := by
  change jamesReduce X ⟨1, fun _ => x⟩ = _
  simp [jamesReduce, List.ofFn_succ]

lemma cp {A M : Type} [TopologicalSpace A] [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] {n : ℕ} (f : Fin n → A → M) (h : ∀ i, Continuous (f i)) :
    Continuous (fun x => (List.ofFn fun i => f i x).prod) := by
  induction n with
  | zero => simp; exact continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (ih (fun i => f i.succ) fun i => h _)

lemma jp {M : Type} [Monoid M] (f : X.carrier → M) (hf : f X.pt = 1) (p : JamesRaw X) :
    ((jamesReduce X p).map f).prod = (List.ofFn fun i => f (p.2 i)).prod := by
  change _ = (List.ofFn (f ∘ p.2)).prod
  rw [← List.map_ofFn]
  unfold jamesReduce
  induction List.ofFn p.2 with
  | nil => rfl
  | cons x l ih =>
    simp at ih
    by_cases h : x = X.pt <;> simp [h, hf, ih]

lemma ju {M : Type} [Monoid M] (F : (JamesSpace X).carrier → M)
    (ho : F (jamesOne X) = 1) (hm : ∀ a b, F (jamesMul X a b) = F a * F b)
    (a) : F a = ((j X a).map (fun x => F (jamesIncl X x))).prod := by
  refine Quotient.inductionOn (s := jamesSetoid X) a ?_
  rintro ⟨n,v⟩
  have hp : F (jamesIncl X X.pt) = 1 := by
    rw [show jamesIncl X X.pt = jamesOne X from ji X (by simp [jc, jo]), ho]
  change _ = ((jamesReduce X ⟨n,v⟩).map _).prod
  rw [jp X _ hp]
  induction n with
  | zero =>
    have : v = Fin.elim0 := Subsingleton.elim _ _
    subst v
    exact ho
  | succ n ih =>
    have eq : Quotient.mk (jamesSetoid X) ⟨n+1,v⟩ =
        jamesMul X (jamesIncl X (v 0)) (Quotient.mk (jamesSetoid X) ⟨n,fun i => v i.succ⟩) := by
      apply ji X
      erw [jm X, jc X]
      change jamesReduce X ⟨n+1,v⟩ = _ ++ jamesReduce X ⟨n, fun i => v i.succ⟩
      unfold jamesReduce
      rw [show List.ofFn v = [v 0] ++ List.ofFn (fun i => v i.succ) from List.ofFn_succ, List.filter_append]
    erw [eq, hm, ih]
    simp [List.ofFn_succ]

lemma part1 :
(∀ X : PointedSpace,
      (∀ a b c : (JamesSpace X).carrier,
        jamesMul X (jamesMul X a b) c = jamesMul X a (jamesMul X b c)) ∧
      (∀ a : (JamesSpace X).carrier, jamesMul X (jamesOne X) a = a) ∧
      (∀ a : (JamesSpace X).carrier, jamesMul X a (jamesOne X) = a) ∧
      (∀ (M : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M]
          (f : C(X.carrier, M)), f X.pt = 1 →
        ∃! F : C((JamesSpace X).carrier, M),
          (∀ x : X.carrier, F (jamesIncl X x) = f x) ∧
          F (jamesOne X) = 1 ∧
          (∀ a b : (JamesSpace X).carrier, F (jamesMul X a b) = F a * F b))) := by
  intro X
  refine ⟨fun a b c => ji X (by simp [jm]), fun a => ji X (by simp [jm, jo]),
    fun a => ji X (by simp [jm, jo]), ?_⟩
  intro M _ _ _ f hf
  let F : C((JamesSpace X).carrier, M) :=
    ⟨fun a => ((j X a).map f).prod, by
      apply (isQuotientMap_quotient_mk' (s := jamesSetoid X)).continuous_iff.mpr
      apply continuous_sigma_iff.mpr
      intro n
      change Continuous (fun v : Fin n → X.carrier => ((jamesReduce X ⟨n,v⟩).map f).prod)
      simp only [jp X f hf]
      exact cp (n := n) (A := Fin n → X.carrier) (fun i v => f (v i)) fun i => f.continuous.comp (continuous_apply i)⟩
  refine ⟨F, ⟨?_, rfl, ?_⟩, ?_⟩
  · intro x
    change ((jamesReduce X ⟨1,fun _ => x⟩).map f).prod = _
    simp [jp X f hf, List.ofFn_succ]
  · intro a b
    change ((j X (jamesMul X a b)).map f).prod = ((j X a).map f).prod * ((j X b).map f).prod
    simp [jm]
  · rintro H ⟨h,ho,hm⟩
    ext a
    rw [ju X H ho hm a]
    simp only [h]
    rfl

abbrev Gen := {x : X.carrier // x ≠ X.pt}

lemma gi : Function.Injective (graevToFreeGroup X) := by
  intro a b
  refine Quotient.inductionOn₂ (s₁ := graevSetoid X) (s₂ := graevSetoid X) a b ?_
  exact fun _ _ h => Quotient.sound h

lemma gm (a b) : graevToFreeGroup X (graevMul X a b) =
    graevToFreeGroup X a * graevToFreeGroup X b := by
  refine Quotient.inductionOn₂ (s₁ := graevSetoid X) (s₂ := graevSetoid X) a b ?_
  intro a₁ b₁
  change graevEvalFree X (graevRawAppend a₁ b₁) = graevEvalFree X a₁ * graevEvalFree X b₁
  unfold graevEvalFree graevRawAppend
  have h1 : (fun i => graevLetterEval X (Fin.append a₁.2 b₁.2 i)) =
      Fin.append (fun i => graevLetterEval X (a₁.2 i)) (fun i => graevLetterEval X (b₁.2 i)) := by
    funext i
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  rw [h1, List.ofFn_fin_append, List.prod_append]

lemma gv (a) : graevToFreeGroup X (graevInv X a) = (graevToFreeGroup X a)⁻¹ := by
  refine Quotient.inductionOn (s := graevSetoid X) a ?_
  intro ⟨n, v⟩
  change graevEvalFree X (graevRawInv ⟨n,v⟩) = (graevEvalFree X ⟨n,v⟩)⁻¹
  unfold graevEvalFree graevRawInv
  have hletter : ∀ l : X.carrier × Bool,
      graevLetterEval X (l.1, !l.2) = (graevLetterEval X l)⁻¹ := by
    intro ⟨x, b⟩
    unfold graevLetterEval
    classical
    split_ifs with h
    · simp
    · cases b <;> rfl
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : List.ofFn (fun i : Fin (n + 1) =>
        graevLetterEval X ((v i.rev).1, !(v i.rev).2)) =
        graevLetterEval X ((v (Fin.last n)).1, !(v (Fin.last n)).2) ::
          List.ofFn (fun i : Fin n =>
            graevLetterEval X ((v i.rev.castSucc).1, !(v i.rev.castSucc).2)) := by
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons (by simp)
        (congrArg List.ofFn (funext fun i => by simp [Fin.rev_succ]))
    have hR : List.ofFn (fun i : Fin (n + 1) => graevLetterEval X (v i)) =
        List.ofFn (fun i : Fin n => graevLetterEval X (v i.castSucc)) ++
          [graevLetterEval X (v (Fin.last n))] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    change (List.ofFn (fun i : Fin (n + 1) =>
        graevLetterEval X ((v i.rev).1, !(v i.rev).2))).prod =
      (List.ofFn (fun i : Fin (n + 1) => graevLetterEval X (v i))).prod⁻¹
    rw [hL, hR, List.prod_cons, List.prod_append, List.prod_singleton, mul_inv_rev,
      hletter, ih (fun i => v i.castSucc)]

lemma go : graevToFreeGroup X (graevOne X) = 1 := rfl
lemma gc (x) : graevToFreeGroup X (graevIncl X x) = graevLetterEval X (x,true) := by
  change graevEvalFree X ⟨1,fun _ => (x,true)⟩ = _
  simp [graevEvalFree, List.ofFn_succ]

lemma gen (x : Gen X) : graevToFreeGroup X (graevIncl X x.val) = FreeGroup.of x := by
  rw [gc]
  simp [graevLetterEval, x.property, FreeGroup.of]

lemma gs : Function.Surjective (graevToFreeGroup X) := by
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨_,go X⟩
  | of a => exact ⟨_,gen X a⟩
  | inv_of a ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨graevInv X b, by rw [gv,h]⟩
  | mul a b ha hb =>
    obtain ⟨c,rfl⟩ := ha
    obtain ⟨d,rfl⟩ := hb
    exact ⟨_,gm X c d⟩

lemma part2 :
    (∀ X : PointedSpace,
      (∀ a b c : (GraevGroup X).carrier,
        graevMul X (graevMul X a b) c = graevMul X a (graevMul X b c)) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X (graevOne X) a = a) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X a (graevOne X) = a) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X (graevInv X a) a = graevOne X) ∧
      (∀ a : (GraevGroup X).carrier, graevMul X a (graevInv X a) = graevOne X) ∧
      Continuous (graevInv X) ∧
      Function.Bijective (graevToFreeGroup X) ∧
      (∀ a b : (GraevGroup X).carrier,
        graevToFreeGroup X (graevMul X a b) = graevToFreeGroup X a * graevToFreeGroup X b) ∧
      (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
          (f : C(X.carrier, G)), f X.pt = 1 →
        ∃! F : C((GraevGroup X).carrier, G),
          (∀ x : X.carrier, F (graevIncl X x) = f x) ∧
          F (graevOne X) = 1 ∧
          (∀ a b : (GraevGroup X).carrier, F (graevMul X a b) = F a * F b))) := by
  intro X
  refine ⟨fun a b c => gi X (by simp [gm,mul_assoc]), fun a => gi X (by simp [gm,go]),
    fun a => gi X (by simp [gm,go]), fun a => gi X (by simp [gm,gv,go]),
    fun a => gi X (by simp [gm,gv,go]), ?_, ⟨gi X,gs X⟩, gm X, ?_⟩
  · apply (isQuotientMap_quotient_mk' (s := graevSetoid X)).continuous_iff.mpr
    apply continuous_sigma_iff.mpr
    intro n
    have hn : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
    exact continuous_quotient_mk'.comp ((continuous_sigmaMk (i := n)).comp
      (continuous_pi fun i : Fin n => (continuous_apply (A := fun _ : Fin n => X.carrier × Bool) i.rev).fst.prodMk
        (hn.comp (continuous_apply i.rev).snd)))
  intro G _ _ _ f hf
  let L : FreeGroup (Gen X) →* G := FreeGroup.lift fun x => f x.val
  have hl (x : X.carrier) (b : Bool) :
      L (graevLetterEval X (x,b)) = if b then f x else (f x)⁻¹ := by
    by_cases h : x = X.pt
    · simp [graevLetterEval,h,hf]
    · unfold graevLetterEval
      rw [dif_neg h]
      cases b
      · change L (FreeGroup.of (⟨x,h⟩ : Gen X))⁻¹ = (f x)⁻¹
        rw [map_inv, FreeGroup.lift_apply_of]
      · exact FreeGroup.lift_apply_of
  have hc : Continuous (fun p : X.carrier × Bool => L (graevLetterEval X p)) := by
    apply continuous_prod_of_discrete_right.mpr
    intro b
    cases b <;> simp only [hl, Bool.false_eq_true, if_false, if_true]
    · exact f.continuous.inv
    · exact f.continuous
  let F : C((GraevGroup X).carrier,G) :=
    ⟨fun a => L (graevToFreeGroup X a), by
      apply (isQuotientMap_quotient_mk' (s := graevSetoid X)).continuous_iff.mpr
      apply continuous_sigma_iff.mpr
      intro n
      change Continuous (fun v : Fin n → X.carrier × Bool =>
        L (List.ofFn fun i => graevLetterEval X (v i)).prod)
      simp only [map_list_prod, List.map_ofFn]
      exact cp (n := n) (A := Fin n → X.carrier × Bool)
        (fun i v => L (graevLetterEval X (v i))) fun i => hc.comp (continuous_apply i)⟩
  refine ⟨F, ⟨?_,map_one L,?_⟩,?_⟩
  · intro x
    change L (graevToFreeGroup X (graevIncl X x)) = _
    rw [gc,hl]
    rfl
  · intro a b
    change L (graevToFreeGroup X (graevMul X a b)) = _
    rw [gm,map_mul]
    rfl
  rintro H ⟨hh,ho,hm⟩
  let E := Equiv.ofBijective (graevToFreeGroup X) ⟨gi X,gs X⟩
  have he (a) : graevToFreeGroup X (E.symm a) = a := E.apply_symm_apply a
  let D : FreeGroup (Gen X) →* G :=
    { toFun := fun a => H (E.symm a)
      map_one' := by rw [show E.symm 1 = graevOne X from gi X (by rw [he,go]),ho]
      map_mul' := by
        intro a b
        rw [show E.symm (a*b) = graevMul X (E.symm a) (E.symm b) from
          gi X (by rw [he,gm,he,he]),hm] }
  have hd : D = L := by
    apply FreeGroup.ext_hom
    intro x
    change H (E.symm (FreeGroup.of x)) = _
    rw [show E.symm (FreeGroup.of x) = graevIncl X x.val from gi X (by rw [he,gen]),hh]
    exact (FreeGroup.lift_apply_of).symm
  ext a
  change H a = L (E a)
  rw [← hd]
  exact congrArg H (E.symm_apply_apply a).symm

lemma cm (a b) : jamesToGraev X (jamesMul X a b) =
    graevMul X (jamesToGraev X a) (jamesToGraev X b) := by
  refine Quotient.inductionOn₂ (s₁ := jamesSetoid X) (s₂ := jamesSetoid X) a b ?_
  intro p q
  have h : (fun i => (Fin.append p.2 q.2 i,true)) =
      Fin.append (fun i => (p.2 i,true)) (fun i => (q.2 i,true)) := by
    funext i
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  exact congrArg (fun v => Quotient.mk (graevSetoid X) ⟨p.1+q.1,v⟩) h

def up : FreeGroup (Gen X) →* FreeGroup X.carrier :=
  FreeGroup.lift fun x => FreeGroup.of x.val

lemma pos [DecidableEq X.carrier] (a) : (up X (graevToFreeGroup X (jamesToGraev X a))).toWord =
    (j X a).map (fun x => (x,true)) := by
  classical
  let F := fun b => up X (graevToFreeGroup X (jamesToGraev X b))
  have hm (b c) : F (jamesMul X b c) = F b * F c := by simp only [F,cm,gm,map_mul]
  have h : F a = FreeGroup.mk ((j X a).map (fun x => (x,true))) := by
    rw [ju X F (map_one (up X)) hm]
    have hn : ∀ x ∈ j X a, x ≠ X.pt := by
      refine Quotient.inductionOn (s := jamesSetoid X) a ?_
      intro p
      change ∀ x ∈ jamesReduce X p, _
      simp [jamesReduce]
    generalize j X a = l at hn ⊢
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hx : F (jamesIncl X x) = FreeGroup.of x := by
        change up X (graevToFreeGroup X (graevIncl X x)) = _
        rw [gen X (⟨x, hn x (by simp)⟩ : Gen X)]
        exact FreeGroup.lift_apply_of
      rw [List.map_cons,List.prod_cons,hx,ih (fun y hy => hn y (by simp [hy]))]
      rfl
  change (F a).toWord = _
  rw [h,FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  generalize j X a = l
  induction l with
  | nil => simp [FreeGroup.IsReduced]
  | cons x l ih =>
    cases l with
    | nil => simp [FreeGroup.IsReduced]
    | cons y l => exact List.isChain_cons_cons.mpr ⟨fun _ => rfl,ih⟩

lemma co : jamesToGraev X (jamesOne X) = graevOne X := by
  apply gi X
  rw [go]
  rfl

lemma part3 :
    (∀ X : PointedSpace,
      (∀ x : X.carrier, jamesToGraev X (jamesIncl X x) = graevIncl X x) ∧
      jamesToGraev X (jamesOne X) = graevOne X ∧
      (∀ a b : (JamesSpace X).carrier,
        jamesToGraev X (jamesMul X a b) = graevMul X (jamesToGraev X a) (jamesToGraev X b)) ∧
      Function.Injective (jamesToGraev X) ∧
      (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
          (Φ : C((JamesSpace X).carrier, G)),
        Φ (jamesOne X) = 1 →
        (∀ a b : (JamesSpace X).carrier, Φ (jamesMul X a b) = Φ a * Φ b) →
        ∃! Ψ : C((GraevGroup X).carrier, G),
          (∀ a : (JamesSpace X).carrier, Ψ (jamesToGraev X a) = Φ a) ∧
          Ψ (graevOne X) = 1 ∧
          (∀ a b : (GraevGroup X).carrier, Ψ (graevMul X a b) = Ψ a * Ψ b))) := by
  intro X
  refine ⟨fun _ => rfl,co X,cm X,?_,?_⟩
  · intro a b h
    classical
    apply ji X
    have e := (pos X a).symm.trans (by rw [h,pos])
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) e
  intro G _ _ _ P ho hm
  obtain ⟨F,⟨hf,h1,h2⟩,hu⟩ := (part2 X).2.2.2.2.2.2.2.2 (G := G) (P.comp (jamesIncl X))
    (by change P (jamesIncl X X.pt) = 1
        rw [show jamesIncl X X.pt = jamesOne X from ji X (by simp [jc,jo]),ho])
  refine ⟨F,⟨?_,h1,h2⟩,?_⟩
  · intro a
    let H := fun b => F (jamesToGraev X b)
    have hh (b c) : H (jamesMul X b c) = H b * H c := by simp only [H,cm,h2]
    have he (x) : H (jamesIncl X x) = P (jamesIncl X x) := hf x
    change H a = _
    rw [ju X H (by simp only [H,co,h1]) hh,ju X P ho hm]
    simp only [he]
  · rintro Q ⟨hq,h3,h4⟩
    exact hu Q ⟨fun x => hq (jamesIncl X x),h3,h4⟩
lemma part4 :
(∀ X : PointedSpace,
      (∀ m n : ℕ, m ≤ n → graevFiltration X m ⊆ graevFiltration X n) ∧
      (⋃ m : ℕ, graevFiltration X m) = Set.univ ∧
      graevFiltration X 0 = {graevOne X} ∧
      graevFiltration X 1 =
        Set.range (graevIncl X) ∪ Set.range (fun x => graevInv X (graevIncl X x)) ∧
      (∀ m : ℕ, ∀ q ∈ graevFiltration X m, graevInv X q ∈ graevFiltration X m) ∧
      (∀ m n : ℕ, ∀ a ∈ graevFiltration X m, ∀ b ∈ graevFiltration X n,
        graevMul X a b ∈ graevFiltration X (m + n))) := by
  intro X
  have inv (m) : ∀ q ∈ graevFiltration X m, graevInv X q ∈ graevFiltration X m := by
    rintro _ ⟨n,v,h,rfl⟩
    exact ⟨n,(graevRawInv (X := X) ⟨n,v⟩).2,h,rfl⟩
  have one (x) : graevIncl X x ∈ graevFiltration X 1 :=
    ⟨1, fun _ => (x,true),le_rfl,rfl⟩
  refine ⟨?_,?_,?_,?_,inv,?_⟩
  · rintro m n h _ ⟨k,v,hk,rfl⟩
    exact ⟨k,v,hk.trans h,rfl⟩
  · apply Set.eq_univ_of_forall
    intro q
    refine Quotient.inductionOn (s := graevSetoid X) q ?_
    rintro ⟨n,v⟩
    exact Set.mem_iUnion.mpr ⟨n,n,v,le_rfl,rfl⟩
  · ext q
    constructor
    · rintro ⟨n,v,h,rfl⟩
      obtain rfl := Nat.eq_zero_of_le_zero h
      rw [show v = Fin.elim0 from Subsingleton.elim _ _]
      exact rfl
    · rintro rfl
      exact ⟨0,Fin.elim0,le_rfl,rfl⟩
  · ext q
    constructor
    · rintro ⟨n,v,h,rfl⟩
      interval_cases n
      · left
        refine ⟨X.pt,gi X ?_⟩
        erw [gc]
        simp [graevLetterEval]
        rfl
      · obtain ⟨x,b,hx⟩ : ∃ x b, v = fun _ => (x,b) :=
          ⟨(v 0).1,(v 0).2,funext fun i => by rw [Subsingleton.elim i 0]⟩
        subst v
        cases b
        · exact Or.inr ⟨x,rfl⟩
        · exact Or.inl ⟨x,rfl⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
      · exact one x
      · exact inv 1 _ (one x)
  · rintro m n _ ⟨i,u,hi,rfl⟩ _ ⟨k,v,hk,rfl⟩
    exact ⟨i+k,Fin.append u v,Nat.add_le_add hi hk,rfl⟩

section Count
variable {α : Type}
abbrev Letter (α : Type) := α × Bool
abbrev Tail (a : Letter α) (n : ℕ) :=
  {l : List (Letter α) // FreeGroup.IsReduced (a :: l) ∧ l.length = n}

def splitWord (P : List (Letter α) → Prop) (Q : Letter α → Prop)
    (h : ∀ a l, P (a :: l) ↔ Q a ∧ FreeGroup.IsReduced (a :: l)) (n : ℕ) :
    {l : List (Letter α) // P l ∧ l.length = n+1} ≃
      Σ a : {x // Q x}, Tail a.val n := by
  let f : (Σ a : {x // Q x}, Tail a.val n) →
      {l : List (Letter α) // P l ∧ l.length = n+1} :=
    fun ⟨a,l⟩ => ⟨a.val :: l.val,(h _ _).mpr ⟨a.property,l.property.1⟩,by simp [l.property.2]⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · rintro ⟨⟨a,ha⟩,⟨l,hl⟩⟩ ⟨⟨b,hb⟩,⟨m,hm⟩⟩ e
    obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Subtype.val e)
    rfl
  · rintro ⟨_|⟨a,l⟩,hp,hn⟩
    · simp at hn
    · obtain ⟨ha,hl⟩ := (h a l).mp hp
      exact ⟨⟨⟨a,ha⟩,⟨l,hl,Nat.succ.inj hn⟩⟩,rfl⟩

def combine {A : Type} {B : A → Type} {m n : ℕ} (e : A ≃ Fin m)
    (d : ∀ a, B a ≃ Fin n) : (Σ a, B a) ≃ Fin (m*n) :=
  (Equiv.sigmaCongrRight d).trans ((Equiv.sigmaEquivProd A (Fin n)).trans
    ((e.prodCongr (Equiv.refl _)).trans finProdFinEquiv))

def emptyWord (P : List (Letter α) → Prop) (h : P []) :
    {l : List (Letter α) // P l ∧ l.length = 0} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨[],h,rfl⟩
  left_inv l := Subtype.ext (List.length_eq_zero_iff.mp l.property.2).symm
  right_inv _ := Subsingleton.elim _ _

variable [Fintype α] [DecidableEq α]

lemma tails (n : ℕ) (a : Letter α) :
    Nonempty (Tail a n ≃ Fin ((2 * Fintype.card α - 1)^n)) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero]
    exact ⟨emptyWord (fun l => FreeGroup.IsReduced (a :: l)) (by simp [FreeGroup.IsReduced])⟩
  | succ n ih =>
    rw [pow_succ']
    let b := (a.1,!a.2)
    have h (x : Letter α) (l) : FreeGroup.IsReduced (a :: x :: l) ↔
        x ≠ b ∧ FreeGroup.IsReduced (x :: l) := by
      rw [FreeGroup.IsReduced,List.isChain_cons_cons]
      apply and_congr_left'
      dsimp [b]
      cases a with
      | mk u v =>
        cases x with
        | mk w z => cases v <;> cases z <;> simp [eq_comm]
    have hc : Fintype.card {x : Letter α // x ≠ b} = 2 * Fintype.card α - 1 := by
      rw [Fintype.card_subtype_compl (fun x => x = b), Fintype.card_subtype_eq]
      simp [mul_comm]
    exact ⟨(splitWord _ _ h n).trans (combine (Fintype.equivFinOfCardEq hc)
      (fun x => Classical.choice (ih x.val)))⟩

def words (n : ℕ) : freeWordsOfLen α n ≃
    {l : List (Letter α) // FreeGroup.IsReduced l ∧ l.length = n} where
  toFun w := ⟨w.val.toWord,FreeGroup.isReduced_toWord,w.property⟩
  invFun l := ⟨FreeGroup.mk l.val,by
    change (FreeGroup.mk l.val).toWord.length = n
    rw [FreeGroup.toWord_mk,l.property.1.reduce_eq,l.property.2]⟩
  left_inv _ := Subtype.ext FreeGroup.mk_toWord
  right_inv l := Subtype.ext (FreeGroup.toWord_mk.trans l.property.1.reduce_eq)

lemma part5 :
(∀ (α : Type) [Fintype α] [DecidableEq α],
      Nonempty (freeWordsOfLen α 0 ≃ Fin 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        Nonempty (freeWordsOfLen α k ≃ Fin (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (k - 1)))) := by
  intro α _ _
  constructor
  · exact ⟨(words 0).trans (emptyWord _ (by simp [FreeGroup.IsReduced]))⟩
  rintro (_|n) hn
  · omega
  have hc : Fintype.card {x : Letter α // True} = 2 * Fintype.card α := by
    simp [Letter,mul_comm]
  exact ⟨(words (n+1)).trans ((splitWord FreeGroup.IsReduced (fun _ => True)
    (fun _ _ => by simp) n).trans (combine (Fintype.equivFinOfCardEq hc)
      (fun x => Classical.choice (tails n x.val))))⟩
end Count
lemma part6 :
(Nonempty ((JamesSpace sphere0).carrier ≃ ℕ) ∧
      Nonempty ((GraevGroup sphere0).carrier ≃ ℤ) ∧
      graevInv sphere0 (graevIncl sphere0 true) ∉ Set.range (jamesToGraev sphere0)) := by
  classical
  let : Countable sphere0.carrier := inferInstanceAs (Countable Bool)
  let : Countable (JamesSpace sphere0).carrier :=
    (ji sphere0).countable
  let : Countable (GraevGroup sphere0).carrier :=
    inferInstanceAs (Countable (Quotient (graevSetoid sphere0)))
  let f : ℕ → (JamesSpace sphere0).carrier :=
    fun n => Quotient.mk (jamesSetoid sphere0) ⟨n,fun _ => true⟩
  have hf (n) : (j sphere0 (f n)).length = n := by
    change (jamesReduce sphere0 ⟨n,fun _ => true⟩).length = n
    unfold jamesReduce
    rw [List.filter_eq_self.mpr]
    · exact List.length_ofFn
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact decide_eq_true (by change true ≠ false; decide)
  have hi : Function.Injective f := fun m n e => by rw [← hf m,e,hf]
  let : Infinite (JamesSpace sphere0).carrier := Infinite.of_injective f hi
  let : Infinite (GraevGroup sphere0).carrier :=
    Infinite.of_injective _ (part3 sphere0).2.2.2.1
  let := Classical.choice (nonempty_denumerable (JamesSpace sphere0).carrier)
  let := Classical.choice (nonempty_denumerable (GraevGroup sphere0).carrier)
  refine ⟨⟨Denumerable.eqv _⟩,⟨(Denumerable.eqv _).trans (Denumerable.eqv ℤ).symm⟩,?_⟩
  rintro ⟨a,ha⟩
  have h := pos sphere0 a
  let x : Gen sphere0 := ⟨true,by change true ≠ false; decide⟩
  rw [ha,gv,gen sphere0 x,map_inv,FreeGroup.toWord_inv] at h
  have he : up sphere0 (FreeGroup.of x) = FreeGroup.of x.val := FreeGroup.lift_apply_of
  rw [he,FreeGroup.toWord_of] at h
  change [(x.val,false)] = _ at h
  generalize j sphere0 a = l at h
  cases l <;> simp only [List.map_nil,List.map_cons,List.cons_ne_nil,
    List.cons.injEq,Prod.mk.injEq,Bool.false_eq_true,and_false,false_and] at h

variable {K : PointedSimpSet} {G : SimpGroup}

def unitMap (K : PointedSimpSet) (n) (x : K.obj n) : (milnorFK K).obj n := by
  classical
  exact if h : x = K.pt n then 1 else FreeGroup.of (⟨x,h⟩ : {y // y ≠ K.pt n})

lemma unitPt (n) : unitMap K n (K.pt n) = 1 := by
  unfold unitMap
  erw [dif_pos rfl]

lemma unitGen (n) (x : {y // y ≠ K.pt n}) :
    unitMap K n x.val = FreeGroup.of x := by
  unfold unitMap
  erw [dif_neg x.property]

lemma unitNat {m n} (f : Fin (m+1) →o Fin (n+1)) (x : K.obj n) :
    unitMap K m (K.map f x) = (milnorFK K).map f (unitMap K n x) := by
  by_cases hx : x = K.pt n
  · rw [hx,K.map_pt,unitPt,unitPt,map_one]
  · rw [unitGen n (⟨x,hx⟩ : {y // y ≠ K.pt n})]
    exact FreeGroup.lift_apply_of.symm

def liftAt (P : PointedSimpHom K G) (n) : (milnorFK K).obj n →* G.obj n :=
  FreeGroup.lift fun x : {y // y ≠ K.pt n} => P.app n x.val

lemma liftUnit (P : PointedSimpHom K G) (n) (x : K.obj n) :
    liftAt P n (unitMap K n x) = P.app n x := by
  by_cases hx : x = K.pt n
  · rw [hx,unitPt,map_one,P.map_pt]
  · rw [unitGen n (⟨x,hx⟩ : {y // y ≠ K.pt n})]
    exact FreeGroup.lift_apply_of

lemma uniq {M : Type} [Group M] (n) (u v : (milnorFK K).obj n →* M)
    (h : ∀ x, u (unitMap K n x) = v (unitMap K n x)) : u = v := by
  apply FreeGroup.ext_hom
  intro x
  have e := h x.val
  rw [unitGen] at e
  exact e

def extend (P : PointedSimpHom K G) : SimpGroupHom (milnorFK K) G where
  app := liftAt P
  natural := by
    intro m n f x
    have e : (liftAt P m).comp ((milnorFK K).map f) = (G.map f).comp (liftAt P n) := by
      apply uniq
      intro y
      simp only [MonoidHom.comp_apply,← unitNat,liftUnit,P.natural]
    exact DFunLike.congr_fun e x

def restrict (H : SimpGroupHom (milnorFK K) G) : PointedSimpHom K G where
  app n x := H.app n (unitMap K n x)
  map_pt n := by rw [unitPt,map_one]
  natural f x := by rw [unitNat,H.natural]

lemma part7 :
(∀ (K : PointedSimpSet) (G : SimpGroup),
      Nonempty (PointedSimpHom K G ≃ SimpGroupHom (milnorFK K) G)) := by
  intro K G
  refine ⟨⟨extend,restrict,?_,?_⟩⟩
  · intro P
    have e : (restrict (extend P)).app = P.app := funext fun n => funext (liftUnit P n)
    generalize restrict (extend P) = Q at e ⊢
    cases Q
    cases P
    congr
  · intro H
    have e : (extend (restrict H)).app = H.app := by
      funext n
      apply uniq
      intro x
      exact liftUnit (restrict H) n x
    generalize extend (restrict H) = Q at e ⊢
    cases Q
    cases H
    congr

end
end OMA.Aux_mo_273297

open OMA.Aux_mo_273297 in
theorem OMA.solution : type_of% @OMA.S_mo_273297.main := by
  exact ⟨part1,part2,part3,part4,part5,part6,part7⟩
