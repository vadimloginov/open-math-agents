import OMAStatements.S_mo_443742
import Mathlib

-- Problem: mo-443742
-- Upstream: https://mathoverflow.net/questions/443742
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_443742
namespace OMA.Aux_mo_443742

lemma localOpen {X : Type} (t : TopSpace X) (U : X → Prop)
    (h : ∀ x, U x → ∃ V, t.IsOpen V ∧ V x ∧ ∀ z, V z → U z) : t.IsOpen U := by
  let F := fun V => t.IsOpen V ∧ ∀ z, V z → U z
  have e : U = fun x => ∃ V, F V ∧ V x := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨V,a,b,c⟩ := h x hx
      exact ⟨V,⟨a,c⟩,b⟩
    · rintro ⟨V,⟨_,c⟩,b⟩
      exact c x b
  rw [e]
  exact t.isOpen_sUnion F fun _ a => a.1

lemma transfer (X Y : Type) (s : TopSpace X) (t : TopSpace Y) (f : X → Y)
    (c : Continuous s t f) (i : ∀ x y, f x = f y → x = y) (h : IsHausdorff t) :
    IsHausdorff s := by
  intro x y ne
  obtain ⟨U,V,a,b,d,e,g⟩ := h _ _ (mt (i x y) ne)
  exact ⟨_,_,c U a,c V b,d,e,fun z => g (f z)⟩

variable {C D : TopCochainComplex} {n : ℕ}

def cls (x : Cocycle C n) : Cohom C n := Quotient.mk (cohomSetoid C n) x

def imageQ (U : Cocycle C n → Prop) (a : Cohom C n) := ∃ x, U x ∧ cls x = a

lemma rect (U : Cocycle C n → Prop) (h : (cocycleTop C n).IsOpen U)
    (x y : Cocycle C n) (hxy : U ⟨(C.obj n).sub x.val y.val, by
      unfold TopAbGroup.sub
      rw [C.d_add,C.d_neg,x.property,y.property]
      exact ((C.obj _).add_comm _ _).trans ((C.obj _).add_left_neg _)⟩) :
    ∃ V W, (cocycleTop C n).IsOpen V ∧ (cocycleTop C n).IsOpen W ∧ V x ∧ W y ∧
      ∀ a b, V a → W b → ∀ e, U ⟨(C.obj n).sub a.val b.val,e⟩ := by
  obtain ⟨S,hS,H⟩ := h
  obtain ⟨V,W,v,w,r,s,t⟩ := (C.obj n).cont_add S hS (x.val,(C.obj n).neg y.val)
    ((H _).mp hxy)
  exact ⟨fun a => V a.val,fun b => W ((C.obj n).neg b.val),
    ⟨V,v,fun _ => Iff.rfl⟩,⟨_,(C.obj n).cont_neg W w,fun _ => Iff.rfl⟩,
    r,s,fun a b ha hb _ => (H _).mpr (t (a.val,(C.obj n).neg b.val) ha hb)⟩

def diff (x y : Cocycle C n) : Cocycle C n :=
  ⟨(C.obj n).sub x.val y.val, by
    unfold TopAbGroup.sub
    rw [C.d_add,C.d_neg,x.property,y.property]
    exact ((C.obj _).add_comm _ _).trans ((C.obj _).add_left_neg _)⟩

lemma imageOpen (U : Cocycle C n → Prop) (h : (cocycleTop C n).IsOpen U) :
    (cohomTop C n).IsOpen (imageQ U) := by
  apply localOpen (cocycleTop C n) (fun x => imageQ U (cls x))
  rintro x ⟨y,hy,eq⟩
  let G := C.obj n
  let d := diff x y
  have cancel (a b : G.Carrier) : G.sub a (G.sub a b) = b := by
    have e : G.add b (G.sub a b) = a := by
      unfold TopAbGroup.sub
      rw [G.add_comm b,G.add_assoc,G.add_left_neg,G.add_comm,G.zero_add]
    change G.add a _ = b
    refine (congrArg (fun u => G.add u (G.neg (G.sub a b))) e.symm).trans ?_
    rw [G.add_assoc,G.add_comm (G.sub a b),G.add_left_neg,G.add_comm,G.zero_add]
  have e : diff x d = y := Subtype.ext (cancel _ _)
  obtain ⟨V,W,v,_,r,s,t⟩ := rect U h x d (show U (diff x d) from e.symm ▸ hy)
  refine ⟨V,v,r,fun z hz => ⟨diff z d,t z d hz s _,Eq.symm (Quotient.sound ?_)⟩⟩
  change IsCoboundary C n (G.sub z.val (G.sub z.val d.val))
  rw [cancel]
  exact Quotient.exact eq.symm

lemma criterion (C : TopCochainComplex) (n : ℕ) :
    IsHausdorff (cohomTop C n) ↔ IsClosed (cocycleTop C n) (coboundarySub C n) := by
  constructor
  · intro h
    let z : Cocycle C n := ⟨_,C.d_zero n⟩
    have eq (x : Cocycle C n) : cls x = cls z ↔ coboundarySub C n x := by
      have e : (C.obj n).sub x.val z.val = x.val := by
        have a := (C.obj n).add_left_neg (C.obj n).zero
        rw [(C.obj n).add_comm,(C.obj n).zero_add] at a
        unfold TopAbGroup.sub
        dsimp [z]
        rw [a,(C.obj n).add_comm,(C.obj n).zero_add]
      change Quotient.mk (cohomSetoid C n) x = Quotient.mk (cohomSetoid C n) z ↔ _
      rw [Quotient.eq]
      change IsCoboundary C n ((C.obj n).sub x.val z.val) ↔ _
      rw [e]
      rfl
    apply localOpen
    intro x hx
    obtain ⟨U,V,u,_,a,b,d⟩ := h _ _ (mt (eq x).mp hx)
    refine ⟨fun y => U (cls y),u,a,fun y hy c => d (cls z) ⟨?_,b⟩⟩
    rwa [← (eq y).mpr c]
  · intro h
    refine fun a b => Quotient.inductionOn₂ a b ?_
    intro x y ne
    obtain ⟨V,W,v,w,r,s,t⟩ := rect (fun z => ¬ coboundarySub C n z) h x y
      (fun e => ne (Quotient.sound e))
    refine ⟨_,_,imageOpen V v,imageOpen W w,⟨x,r,rfl⟩,⟨y,s,rfl⟩,?_⟩
    rintro _ ⟨⟨a,ha,rfl⟩,⟨b,hb,e⟩⟩
    exact t a b ha hb (diff a b).property (Quotient.exact e.symm)

lemma mapCont (C D : TopCochainComplex) (F : TopCochainMap C D) (n : ℕ) :
    Continuous (cohomTop C n) (cohomTop D n) (cohomMap F n) := by
  rintro U ⟨V,v,e⟩
  exact ⟨_,F.map_cont n V v,fun x => e ⟨F.f n x.val,by rw [F.comm_d,x.property,F.map_zero]⟩⟩

lemma retractMap (F : TopCochainMap C D) (G : TopCochainMap D C)
    (H : ∀ k, (C.obj (k+1)).Carrier → (C.obj k).Carrier)
    (a : ∀ x, (C.obj 0).sub (G.f 0 (F.f 0 x)) x = H 0 (C.d 0 x))
    (b : ∀ k x, (C.obj (k+1)).sub (G.f (k+1) (F.f (k+1) x)) x =
      (C.obj (k+1)).add (C.d k (H k x)) (H (k+1) (C.d (k+1) x)))
    (c : ∀ k, H k (C.obj (k+1)).zero = (C.obj k).zero)
    (n : ℕ) (x : Cohom C n) : cohomMap G n (cohomMap F n x) = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply Quotient.sound
    change IsCoboundary C n ((C.obj n).sub (G.f n (F.f n x.val)) x.val)
    cases n with
    | zero => rw [a,x.property,c]; rfl
    | succ k =>
      rw [b,x.property,c,(C.obj _).add_comm,(C.obj _).zero_add]
      exact ⟨_,rfl⟩

lemma crossCont (A B T : TopCochainComplex) (P : TopKunnethPairing A B T) (p q : ℕ) :
    Continuous (ProdTop (cohomTop A p) (cohomTop B q)) (cohomTop T (p+q))
      (kunnethCross P p q) := by
  rintro U ⟨S,hS,e⟩ ⟨x,y⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro h
      have cyc (a : Cocycle A p) (b : Cocycle B q) :
          T.d (p+q) (P.mu p q a.val b.val) = (T.obj (p+q+1)).zero := by
        have cast0 {i j} (r : i = j) : objCast T r (T.obj i).zero = (T.obj j).zero := by
          cases r; rfl
        rw [P.leibniz,a.property,b.property,P.mu_zero_left,P.mu_zero_right,cast0,
          (T.obj _).zero_add]
        split
        · rfl
        · have g := (T.obj (p+q+1)).add_left_neg (T.obj (p+q+1)).zero
          rw [(T.obj _).add_comm,(T.obj _).zero_add] at g
          exact g
      obtain ⟨V,W,v,w,r,s,t⟩ := P.mu_cont p q S hS (x.val,y.val)
        ((e ⟨_,cyc x y⟩).mp h)
      refine ⟨_,_,imageOpen (fun a : Cocycle A p => V a.val) ⟨V,v,fun _ => Iff.rfl⟩,
        imageOpen (fun b : Cocycle B q => W b.val) ⟨W,w,fun _ => Iff.rfl⟩,
        ⟨x,r,rfl⟩,⟨y,s,rfl⟩,?_⟩
      rintro ⟨_,_⟩ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact (e ⟨_,cyc a b⟩).mpr (t (a.val,b.val) ha hb)

lemma homotopy (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : ℕ) :
    (∀ x, cohomMap E.invFun n (cohomMap E.toFun n x) = x) ∧
    (∀ y, cohomMap E.toFun n (cohomMap E.invFun n y) = y) ∧
    (IsHausdorff (cohomTop C n) ↔ IsHausdorff (cohomTop D n)) := by
  have l := retractMap E.toFun E.invFun E.hLeft E.left_homotopy_zero
    E.left_homotopy_succ E.hLeft_zero n
  have r := retractMap E.invFun E.toFun E.hRight E.right_homotopy_zero
    E.right_homotopy_succ E.hRight_zero n
  exact ⟨l,r,transfer _ _ _ _ _ (mapCont _ _ E.invFun n)
    (fun _ _ h => Function.LeftInverse.injective r h),
    transfer _ _ _ _ _ (mapCont _ _ E.toFun n) (fun _ _ h => Function.LeftInverse.injective l h)⟩

lemma zeroCase (M : TopCochainComplex) (n : ℕ)
    (d : ∀ k x, M.d k x = (M.obj (k+1)).zero) (h : IsHausdorff (M.obj n).top) :
    IsHausdorff (cohomTop M n) := by
  apply (criterion M n).mpr
  have e : coboundarySub M n = fun x => x.val = (M.obj n).zero := by
    funext x
    cases n with
    | zero => rfl
    | succ k =>
      apply propext
      constructor
      · rintro ⟨y,rfl'⟩
        exact rfl'.symm.trans (d k y)
      · intro a
        exact ⟨_,(M.d_zero k).trans a.symm⟩
  rw [e]
  refine ⟨fun x => x ≠ (M.obj n).zero,?_,fun _ => Iff.rfl⟩
  apply localOpen
  intro x hx
  obtain ⟨U,V,u,_,a,b,c⟩ := h _ _ hx
  exact ⟨U,u,a,fun z hz eq => c z ⟨hz,eq.symm ▸ b⟩⟩

lemma discH (X : Type) (t : TopSpace X) (h : ∀ U, t.IsOpen U) : IsHausdorff t := by
  intro x y ne
  exact ⟨fun z => z = x,fun z => z = y,h _,h _,rfl,rfl,fun _ a => ne (a.1.symm.trans a.2)⟩

lemma adicH : IsHausdorff twoAdicTop := by
  intro x y ne
  let k := (y-x).natAbs
  let m : ℤ := ↑(2^k : ℕ)
  have big : k < m.natAbs := by
    simpa [m] using Nat.lt_two_pow_self (n := k)
  have op (a : ℤ) : twoAdicTop.IsOpen (fun z => m ∣ z-a) := by
    intro z hz
    refine ⟨k,fun w hw => ?_⟩
    change m ∣ w-a
    rw [show w-a = (w-z)+(z-a) by omega]
    exact dvd_add hw hz
  refine ⟨_,_,op x,op y,by simp,by simp,?_⟩
  rintro z ⟨a,b⟩
  have dv : m ∣ y-x := by
    rw [show y-x = (z-x)-(z-y) by omega]
    exact dvd_sub a b
  exact big.not_ge (Int.natAbs_le_of_dvd_ne_zero dv (sub_ne_zero.mpr ne.symm))

abbrev disc (m : ℤ) := mulIntComplex m (discreteTop Int) intDiscGroup.cont_add intDiscGroup.cont_neg
abbrev adic (m : ℤ) := mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg

def forward (m : ℤ) (x : Cohom (disc m) 1) :=
  kunnethCross (mulKunnethPairing m) 1 0 (x,unitClass)

def back (m : ℤ) : Cohom (adic m) 1 → Cohom (disc m) 1 :=
  Quotient.lift (fun x : Cocycle (adic m) 1 => cls (C := disc m) (n := 1) ⟨x.val,rfl⟩)
    (fun _ _ h => Quotient.sound h)

lemma left (m : ℤ) (x : Cohom (disc m) 1) : back m (forward m x) = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply congrArg (cls (C := disc m) (n := 1))
    exact Subtype.ext (Int.mul_one x.val)

lemma right (m : ℤ) (x : Cohom (adic m) 1) : forward m (back m x) = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply congrArg (cls (C := adic m) (n := 1))
    exact Subtype.ext (Int.mul_one x.val)

lemma discOpen (m : ℤ) (U : Cohom (disc m) 1 → Prop) : (cohomTop (disc m) 1).IsOpen U :=
  ⟨fun x => U (cls ⟨x,rfl⟩),trivial,fun _ => Iff.rfl⟩

lemma evenOpen (U : Cohom (adic 2) 1 → Prop) : (cohomTop (adic 2) 1).IsOpen U := by
  refine ⟨fun x => U (cls ⟨x,rfl⟩),?_,fun _ => Iff.rfl⟩
  intro x hx
  refine ⟨1,fun y hy => ?_⟩
  have e : cls (C := adic 2) (n := 1) ⟨y,rfl⟩ = cls (C := adic 2) (n := 1) ⟨x,rfl⟩ := by
    apply Quotient.sound
    obtain ⟨a,ha⟩ := hy
    exact ⟨a,ha.symm⟩
  exact (congrArg U e).mpr hx

lemma oddBad : ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1) := by
  rintro ⟨V,v,e⟩
  have one : V (1 : ℤ) := by
    apply (e ⟨(1 : ℤ),rfl⟩).mp
    rintro ⟨a,ha⟩
    let b : ℤ := a
    change (3 : ℤ) * b = (1 : ℤ) at ha
    omega
  obtain ⟨k,hk⟩ := v _ one
  have aux (j : ℕ) : ∃ a b : ℤ, 3*a-1 = (↑(2^j : ℕ) : ℤ)*b := by
    induction j with
    | zero => exact ⟨0,-1,by norm_num⟩
    | succ j ih =>
      obtain ⟨a,b,h⟩ := ih
      refine ⟨1-2*a,-b,?_⟩
      rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination -2*h
  obtain ⟨a,b,h⟩ := aux k
  exact (e ⟨(3*a : ℤ),rfl⟩).mpr (hk (3*a) ⟨b,h⟩) ⟨a,rfl⟩

end OMA.Aux_mo_443742
open OMA.Aux_mo_443742

theorem OMA.solution : type_of% @OMA.S_mo_443742.main := by
  have even := discH _ _ evenOpen
  refine ⟨criterion,mapCont,homotopy,crossCont,transfer,?_,
    ⟨?_,discH _ _ (discOpen 3),?_,fun _ _ => discOpen 3 _,?_,?_,
      mt (criterion _ _).mp oddBad,oddBad⟩,
    (criterion _ _).mp even,even,back 2,fun _ _ => evenOpen _,left 2,right 2⟩
  · intro C M E n d h
    have a := (homotopy C M E n).2.2.mpr (zeroCase M n d h)
    exact ⟨a,(criterion C n).mp a⟩
  · intro n
    match n with
    | 0 => exact discH _ _ fun _ => trivial
    | 1 => exact adicH
    | _ + 2 => exact discH _ _ fun _ => trivial
  · apply discH
    intro U
    exact ⟨fun x => U (cls ⟨x,rfl⟩),trivial,fun _ => Iff.rfl⟩
  · exact fun _ _ h => Function.LeftInverse.injective (left 3) h
  · exact fun y => ⟨back 3 y,right 3 y⟩
