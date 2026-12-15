import OMAStatements.S_mo_394205
import Mathlib

-- Problem: mo-394205
-- Upstream: https://mathoverflow.net/questions/394205
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_394205
namespace OMA.Aux_mo_394205
variable {A B C : RelSig} {M : RelStruct A} {N : RelStruct B} {P : RelStruct C}

lemma emptyApp {α : Type} {k} (t : Fin k → α) :
    appendVal t Fin.elim0 = t := by
  funext i
  simp [appendVal]

lemma weak (h : WeaklyTraceInterprets M N) : WeaklyTraceInterpretsParam M N := by
  obtain ⟨n, hn, f, hf, g⟩ := h
  refine ⟨n, hn, f, hf, fun r => ?_⟩
  obtain ⟨φ, e⟩ := g r
  exact ⟨0, Fin.elim0, φ, fun t => by rw [emptyApp]; exact e t⟩

lemma basic (h : TraceDefines M N) : WeaklyTraceInterpretsParam M N := by
  obtain ⟨n, hn, f, hf, g⟩ := h
  refine ⟨n, hn, f, hf, fun r => ?_⟩
  obtain ⟨p,c,φ,e⟩ := g (B.arity r) 0 Fin.elim0 (.rel r id)
  exact ⟨p,c,φ, fun t => by specialize e t; rw [emptyApp] at e; exact e⟩

lemma isoEval {D : RelStruct A} (e : StructIso M D) {n} (φ : Form A n)
    (v : Fin n → D.Carrier) :
    evalForm D φ v ↔ evalForm M φ (fun i => e.invFun (v i)) := by
  induction φ with
  | eq i j =>
    simp only [evalForm]
    exact ((Function.LeftInverse.injective e.right_inv).eq_iff).symm
  | rel r a =>
    simp only [evalForm, e.map_rel, e.right_inv]
  | bot => rfl
  | imp _ _ ih ig => simp only [evalForm, ih, ig]
  | ex φ ih =>
    have u (x : D.Carrier) :
        (fun i => e.invFun (snocVal v x i)) =
          snocVal (fun i => e.invFun (v i)) (e.invFun x) := by
      funext i
      unfold snocVal
      split <;> rfl
    simp only [evalForm, ih, u]
    symm
    apply Function.Surjective.exists (Function.LeftInverse.surjective e.left_inv)

lemma transportForm {k l} (h : k = l) (φ : Form A l) :
    ∃ ψ : Form A k, ∀ (v : Fin k → M.Carrier) (w : Fin l → M.Carrier),
      (∀ i j, i.val = j.val → v i = w j) → (evalForm M φ w ↔ evalForm M ψ v) := by
  subst l
  exact ⟨φ, fun v w g => by rw [show v = w from funext fun i => g i i rfl]⟩

lemma iso {D : RelStruct A} (e : StructIso M D) :
    TraceDefines M D ∧ WeaklyTraceInterprets M D := by
  let f := fun x : D.Carrier => fun _ : Fin 1 => e.invFun x
  have inj : ∀ a b, f a = f b → a = b :=
    fun _ _ h => Function.LeftInverse.injective e.right_inv (congrFun h 0)
  constructor
  · refine ⟨1, by decide, f, inj, fun k p c φ => ?_⟩
    obtain ⟨ψ,g⟩ := transportForm (M := M) (congrArg (· + p) (Nat.mul_one k)) φ
    refine ⟨p, fun i => e.invFun (c i), ψ, fun t => (isoEval e φ _).trans (g _ _ ?_)⟩
    intro i j h
    simp only [appendVal, flattenTuple, f, Nat.mul_one, Nat.div_one]
    split <;> split <;> first | rfl | omega | (congr 2; apply Fin.ext; dsimp; omega)
  · refine ⟨1, by decide, f, inj, fun r => ?_⟩
    obtain ⟨ψ,g⟩ := transportForm (M := M) (Nat.mul_one (A.arity r)) (.rel r id)
    refine ⟨ψ, fun t => (isoEval e (.rel r id) t).trans (g _ _ ?_)⟩
    intro i j h
    dsimp [flattenTuple, f]
    congr 2
    exact Fin.ext (by simpa using h)

def block {n m} (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨m*i.val+j.val, by
    rw [Nat.mul_comm n]
    exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : m*i.val+j.val < m*(i.val+1))
      (Nat.mul_le_mul_left m i.isLt)⟩

lemma unflat {α : Type} {n m} (hm : 0 < m) (t : Fin n → Fin m → α)
    (i : Fin n) (j : Fin m) : flattenTuple hm t (block i j) = t i j := by
  simp [flattenTuple, block, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt j.isLt]

lemma assocFlat {α β : Type} {k n m} (hn : 0 < n) (hm : 0 < m)
    (t : Fin k → Fin n → α) (f : α → Fin m → β)
    (i : Fin (k*(n*m))) (j : Fin (k*n*m)) (h : i.val = j.val) :
    flattenTuple (Nat.mul_pos hn hm) (fun a => flattenTuple hm (fun b => f (t a b))) i =
    flattenTuple hm (fun a => f (flattenTuple hn t a)) j := by
  dsimp only [flattenTuple]
  congr 2
  · apply Fin.ext; dsimp; rw [h, Nat.div_div_eq_div_mul, Nat.mul_comm m n]
  · apply Fin.ext; dsimp; rw [h, Nat.mul_comm n m, Nat.mod_mul_right_div_self]
  · rw [h, Nat.mod_mul_left_mod]

lemma compose (a : TraceDefines M N) (b : TraceDefines N P) : TraceDefines M P := by
  obtain ⟨m,hm,f,hf,g⟩ := a
  obtain ⟨n,hn,d,hd,r⟩ := b
  refine ⟨n*m, Nat.mul_pos hn hm, fun x => flattenTuple hm (fun i => f (d x i)), ?_, ?_⟩
  · intro x y h
    apply hd
    funext i
    apply hf
    funext j
    simpa only [unflat] using congrFun h (block i j)
  intro k p c φ
  obtain ⟨q,u,ψ,e⟩ := r k p c φ
  obtain ⟨s,v,χ,l⟩ := g (k*n) q u ψ
  obtain ⟨θ,z⟩ := transportForm (M := M) (congrArg (· + s) (Nat.mul_assoc k n m).symm) χ
  refine ⟨s,v,θ,fun t => (e t).trans ((l _).trans (z _ _ ?_))⟩
  intro i j h
  unfold appendVal
  split <;> split
  · exact assocFlat hn hm (fun a => d (t a)) f _ _ h
  · grind [Nat.mul_assoc]
  · grind [Nat.mul_assoc]
  · congr 1
    apply Fin.ext
    simp [h, Nat.mul_assoc]

lemma transfer (a : TraceDefines M N) (s : IsStable M) : IsStable N := by
  rintro ⟨n,hn,p,c,φ,t,e⟩
  obtain ⟨m,hm,f,_,g⟩ := a
  obtain ⟨q,v,χ,l⟩ := g (2*n) p c φ
  obtain ⟨θ,z⟩ := transportForm (M := M) (congrArg (· + q) (Nat.mul_assoc 2 n m).symm) χ
  apply s
  refine ⟨n*m,Nat.mul_pos hn hm,q,v,θ,fun x => flattenTuple hm (fun i => f (t x i)),
    fun x y => (e x y).trans ((l _).trans (z _ _ ?_))⟩
  intro i j h
  unfold appendVal
  split <;> split
  · have u := assocFlat hn hm (fun a : Fin 2 => if a.val = 0 then t x else t y) f
      ⟨i.val, by assumption⟩ ⟨j.val, by assumption⟩ h
    rw [← u]
    congr 1
    funext a
    split <;> rfl
  · grind [Nat.mul_assoc]
  · grind [Nat.mul_assoc]
  · congr 1
    apply Fin.ext
    simp [h, Nat.mul_assoc]

lemma orderEquiv : HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct := by
  constructor
  · rintro ⟨n,hn,p,c,φ,t,e⟩
    have inj (i j : Nat) (h : t i = t j) : ¬ i < j := by
      intro lt
      have u := (e i j).mp lt
      rw [h] at u
      exact lt_irrefl j ((e j j).mpr u)
    refine ⟨n,hn,t,fun i j h => Nat.le_antisymm (Nat.le_of_not_gt (inj j i h.symm))
      (Nat.le_of_not_gt (inj i j h)), fun _ => ⟨p,c,φ,?_⟩⟩
    intro v
    change Fin 2 → Nat at v
    have u : (fun k : Fin 2 => if k.val = 0 then t (v 0) else t (v 1)) =
        fun k => t (v k) := by funext k; fin_cases k <;> rfl
    have w := e (v 0) (v 1)
    rw [u] at w
    exact w
  · rintro ⟨n,hn,f,_,g⟩
    obtain ⟨p,c,φ,e⟩ := g ()
    refine ⟨n,hn,p,c,φ,f,fun i j => ?_⟩
    have u : (fun k : Fin 2 => f (if k.val = 0 then i else j)) =
        fun k => if k.val = 0 then f i else f j := by funext k; fin_cases k <;> rfl
    rw [← u]
    exact e (fun k => if k.val = 0 then i else j)

variable {n : Nat}
def Same (v w : Fin n → Nat) := ∀ i j, v i = v j ↔ w i = w j

lemma extendSame {v w : Fin n → Nat} (h : Same v w) (x : Nat) :
    ∃ y, Same (snocVal v x) (snocVal w y) := by
  have g : ∃ y, ∀ i, v i = x ↔ w i = y := by
    by_cases e : ∃ i, v i = x
    · obtain ⟨i,rfl⟩ := e
      exact ⟨w i,fun j => h j i⟩
    obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (Finset.univ.image w)
    exact ⟨y,fun i => iff_of_false (fun a => e ⟨i,a⟩)
      (fun a => hy (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,a⟩))⟩
  obtain ⟨y,hy⟩ := g
  refine ⟨y, fun i j => ?_⟩
  unfold snocVal
  split <;> split
  · exact h _ _
  · exact hy _
  · exact eq_comm.trans ((hy _).trans eq_comm)
  · simp

lemma invariant (φ : Form EmptySig n) {v w : Fin n → Nat} (h : Same v w) :
    evalForm PureInfSet φ v ↔ evalForm PureInfSet φ w := by
  induction φ with
  | eq i j => exact h i j
  | rel r _ => exact Empty.elim r
  | bot => rfl
  | imp _ _ a b => exact imp_congr (a h) (b h)
  | ex φ ih =>
    simp only [evalForm]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := extendSame h x
      exact ⟨y,(ih hy).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx⟩ := extendSame (v := w) (w := v) (fun i j => (h i j).symm) y
      exact ⟨x,(ih hx).mp hy⟩

def Rep (p : (Fin n → Nat) → Prop) :=
  ∃ ψ : Form EmptySig n, IsQF ψ ∧ ∀ v, p v ↔ evalForm PureInfSet ψ v

lemma constant (p : Prop) : Rep (n := n) (fun _ => p) := by
  by_cases h : p
  · exact ⟨.imp .bot .bot, ⟨trivial,trivial⟩,fun _ => iff_of_true h (fun a => a)⟩
  exact ⟨.bot,trivial,fun _ => iff_of_false h id⟩

lemma impl {p q : (Fin n → Nat) → Prop} (hp : Rep p) (hq : Rep q) :
    Rep (fun v => p v → q v) := by
  obtain ⟨a,ha,e⟩ := hp
  obtain ⟨b,hb,f⟩ := hq
  exact ⟨.imp a b,⟨ha,hb⟩,fun v => imp_congr (e v) (f v)⟩

lemma every {ι : Type} [Fintype ι] {p : ι → (Fin n → Nat) → Prop}
    (h : ∀ i, Rep (p i)) : Rep (fun v => ∀ i, p i v) := by
  classical
  suffices ∀ s : Finset ι, Rep (fun v => ∀ i ∈ s, p i v) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (constant (n := n) True)
  | @insert i s _ ih =>
    have u := impl (impl (h i) (impl ih (constant False))) (constant False)
    simp only [Finset.forall_mem_insert]
    convert u using 1
    funext v
    exact propext (by tauto)

lemma qe (n : Nat) (φ : Form EmptySig n) : Rep (fun v => evalForm PureInfSet φ v) := by
  classical
  let pat := fun (v : Fin n → Nat) i j => v i = v j
  let good := fun r => ∃ v, pat v = r ∧ evalForm PureInfSet φ v
  have u : Rep (fun v => ∀ r : Fin n → Fin n → Prop,
      (∀ i j, pat v i j ↔ r i j) → good r) := by
    apply every
    intro r
    apply impl _ (constant _)
    apply every
    intro i
    apply every
    intro j
    have a : Rep (fun v => pat v i j) := ⟨.eq i j,trivial,fun _ => Iff.rfl⟩
    by_cases e : r i j
    · simpa only [e, iff_true] using a
    simpa only [e, iff_false, imp_false] using impl a (constant False)
  convert u using 1
  funext v
  apply propext
  constructor
  · exact fun h r e => ⟨v,funext fun i => funext fun j => propext (e i j),h⟩
  · intro h
    obtain ⟨w,e,g⟩ := h (pat v) (fun _ _ => Iff.rfl)
    exact (invariant φ (v := w) (w := v) (fun i j => Iff.of_eq (congrFun (congrFun e i) j))).mp g

lemma minimal : IsStronglyMinimal PureInfSet := by
  refine ⟨⟨(0 : Nat)⟩, ?_, ?_⟩
  · intro l
    change List Nat at l
    obtain ⟨x,h⟩ := Infinite.exists_notMem_finset l.toFinset
    exact ⟨x,fun e => h (List.mem_toFinset.mpr e)⟩
  intro p c φ
  change Fin p → Nat at c
  let s := Finset.univ.image c
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset s
  let v := fun x : Nat => appendVal (fun _ : Fin 1 => x) c
  have g (x : Nat) (hx : x ∉ s.toList) : evalForm PureInfSet φ (v x) ↔
      evalForm PureInfSet φ (v y) := by
    have a (i) : c i ≠ x := fun e => hx (Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩))
    have b (i) : c i ≠ y := fun e => hy (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
    apply invariant
    intro i j
    unfold v appendVal
    split <;> split <;> simp [a,b,Ne.symm (a _),Ne.symm (b _)]
  refine ⟨s.toList,?_⟩
  by_cases e : evalForm PureInfSet φ (v y)
  · exact Or.inr fun x hx => (g x hx).mpr e
  exact Or.inl fun x h => by_contra fun hx => e ((g x hx).mp h)

open Filter

lemma uniform (U : Ultrafilter Nat) (p : Nat → Prop) :
    ∀ᶠ i in (U : Filter Nat), ∀ᶠ j in (U : Filter Nat), p i ↔ p j := by
  by_cases h : ∀ᶠ i in (U : Filter Nat), p i
  · exact h.mono fun _ a => h.mono fun _ b => iff_of_true a b
  have g := Ultrafilter.eventually_not.mpr h
  exact g.mono fun _ a => g.mono fun _ b => iff_of_false a b

lemma crossEq (U : Ultrafilter Nat) (f g : Nat → Nat) :
    ∀ᶠ i in (U : Filter Nat), ∀ᶠ j in (U : Filter Nat), f i = g j ↔ f j = g i := by
  let F : Filter Nat := U
  by_cases h : ∃ x, ∀ᶠ i in F, f i = x
  · obtain ⟨x,h⟩ := h
    filter_upwards [h, uniform U (fun k => x = g k)] with i hi e
    filter_upwards [h,e] with j hj u
    rw [hi,hj]
    exact u.symm
  by_cases a : ∃ x, ∀ᶠ i in F, g i = x
  · obtain ⟨x,a⟩ := a
    filter_upwards [a, uniform U (fun k => f k = x)] with i hi e
    filter_upwards [a,e] with j hj u
    rw [hi,hj]
    exact u
  apply Eventually.of_forall
  intro i
  have b : ∀ᶠ j in (U : Filter Nat), ¬ f j = g i :=
    Ultrafilter.eventually_not.mpr fun e => h ⟨_,e⟩
  have d : ∀ᶠ j in (U : Filter Nat), ¬ g j = f i :=
    Ultrafilter.eventually_not.mpr fun e => a ⟨_,e⟩
  exact (b.and d).mono fun _ e => iff_of_false (Ne.symm e.2) e.1

lemma stable : IsStable PureInfSet := by
  rintro ⟨m,hm,p,c,φ,t,e⟩
  let U := Ultrafilter.of (atTop : Filter Nat)
  let F : Filter Nat := U
  let v := fun i j : Nat => appendVal
    (flattenTuple hm (fun k : Fin 2 => if k.val = 0 then t i else t j)) c
  have coord (a : Fin (2*m+p)) : ∃ f : Nat → Nat,
      (∀ i j, v i j a = f i) ∨ (∀ i j, v i j a = f j) := by
    unfold v appendVal
    split
    · dsimp only [flattenTuple]
      split
      · exact ⟨_,Or.inl (fun _ _ => rfl)⟩
      · exact ⟨_,Or.inr (fun _ _ => rfl)⟩
    · exact ⟨fun _ => _,Or.inl (fun _ _ => rfl)⟩
  have pair (a b) : ∀ᶠ i in F, ∀ᶠ j in F, v i j a = v i j b ↔ v j i a = v j i b := by
    obtain ⟨f,h|h⟩ := coord a <;> obtain ⟨g,l|l⟩ := coord b <;> simp only [h,l]
    · exact uniform U (fun i => f i = g i)
    · exact crossEq U f g
    · exact (crossEq U f g).mono fun _ a => a.mono fun _ b => b.symm
    · exact (uniform U (fun i => f i = g i)).mono fun _ a => a.mono fun _ b => b.symm
  have u : ∀ᶠ i in F, ∀ᶠ j in F, Same (v i j) (v j i) := by
    simp only [Same, eventually_all]
    exact pair
  have : F.NeBot := U.neBot
  obtain ⟨i,hi⟩ := u.exists
  have lt : ∀ᶠ j in F, i < j := (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,h,l⟩ := (hi.and lt).exists
  exact Nat.lt_asymm l ((e j i).mpr ((invariant φ h).mp ((e i j).mp l)))

lemma graph : WeaklyTraceInterprets PureInfSet PairOrderGraph := by
  let f := fun (x : PairOrderGraph.Carrier) (i : Fin 2) =>
    if i.val = 0 then x.val.1 else x.val.2
  refine ⟨2,by decide,f,?_,fun _ => ⟨.eq ⟨1,by change 1 < 4; decide⟩ ⟨2,by change 2 < 4; decide⟩,by intro t; simp [evalForm, PairOrderGraph, flattenTuple, f, BinRelSig]; rfl⟩⟩
  intro x y h
  exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))

def edge (i j : Fin 5) : Form BinRelSig 5 :=
  .rel () (fun k => if k.val = 0 then i else j)

lemma graphOrder : WeaklyTraceInterprets PairOrderGraph NatOrderStruct := by
  let f := fun (x : Nat) (i : Fin 2) =>
    if i.val = 0 then (⟨(0,x+1),Nat.zero_lt_succ _⟩ : {p : Nat × Nat // p.1 < p.2})
    else ⟨(x+1,x+2),Nat.lt_succ_self _⟩
  let φ : Form BinRelSig 4 :=
    .ex (.imp (.imp (edge 0 4) (.imp (edge 4 3) .bot)) .bot)
  refine ⟨2,by decide,f,?_,fun _ => ⟨φ,?_⟩⟩
  · intro x y h
    exact Nat.succ.inj (congrArg (fun z => z.val.2) (congrFun h 0))
  intro t
  change Fin 2 → Nat at t
  simp [φ,edge,evalForm,PairOrderGraph,NatOrderStruct,BinRelSig,snocVal,flattenTuple,f]
end OMA.Aux_mo_394205

open OMA.Aux_mo_394205

theorem OMA.solution : type_of% @OMA.S_mo_394205.main := by
  have op := orderEquiv.mpr (weak graphOrder)
  have nt : ¬ TraceDefines PureInfSet PairOrderGraph :=
    fun h => transfer h stable op
  refine ⟨⟨fun _ _ h => basic h, fun _ _ h => weak h, ?_,
    fun _ _ _ a b => compose a b, ?_⟩,
    ⟨fun _ _ h => transfer h, fun _ => orderEquiv⟩,
    ⟨qe,minimal,stable⟩,
    graph,op,nt,graphOrder,fun h => stable (orderEquiv.mpr h),
    EmptySig,BinRelSig,PureInfSet,PairOrderGraph,minimal,stable,graph,fun h => h op,nt⟩
  · intro A M
    exact iso (M := M) (D := M) ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
  · rintro _ _ _ ⟨e⟩
    exact iso e
