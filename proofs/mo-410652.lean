import OMAStatements.S_mo_410652
import Mathlib

-- Problem: mo-410652
-- Upstream: https://mathoverflow.net/questions/410652
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_410652
namespace OMA.Aux_mo_410652
variable {R : CommRingData} {M N : ModData R}

local instance zz (A : ModData R) : Zero A.Carrier := ⟨A.zero⟩
local instance aa (A : ModData R) : Add A.Carrier := ⟨A.add⟩
local instance nn (A : ModData R) : Neg A.Carrier := ⟨A.neg⟩
local instance ag (A : ModData R) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm x _).trans (A.zero_add x)
  neg_add_cancel x := (A.add_comm _ x).trans (A.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec

def ah (f : ModHom M N) : M.Carrier →+ N.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

variable (G : TwoCoverGluing R)

def diff : G.M0.Carrier × G.M1.Carrier →+ G.M01.Carrier :=
  (ah G.rho0).comp (AddMonoidHom.fst _ _) - (ah G.rho1).comp (AddMonoidHom.snd _ _)

lemma eqproj (x y : G.M01.Carrier) :
    cechH1Proj G x = cechH1Proj G y ↔ ∃ p, cechDiff0 G p = x - y := by
  let s : Setoid G.M01.Carrier := {
    r := cechH1Rel G
    iseqv := by
      change Equivalence (fun a b => ∃ p, a - b = diff G p)
      constructor
      · intro a
        exact ⟨0, by simp⟩
      · rintro a b ⟨p,h⟩
        exact ⟨-p, by rw [map_neg, ← h, neg_sub]⟩
      · rintro a b c ⟨p,h⟩ ⟨q,k⟩
        exact ⟨p+q, by rw [map_add, ← h, ← k, sub_add_sub_cancel]⟩ }
  constructor
  · intro h
    obtain ⟨p,hp⟩ := @Quotient.exact _ s x y h
    exact ⟨p,hp.symm⟩
  · rintro ⟨p,hp⟩
    exact Quot.sound ⟨p,hp.symm⟩

def proj : ModHom G.M01 (cechH1Mod G) :=
  ⟨cechH1Proj G, fun _ _ => rfl, fun _ _ => rfl⟩

lemma onto : Function.Surjective (proj G).toFun :=
  fun c => Quot.inductionOn c fun x => ⟨x,rfl⟩

lemma comb (f : ModHom M N) (n) (c : Fin n → R.Carrier) (g : Fin n → M.Carrier) :
    f.toFun (finLinComb R M n c g) = finLinComb R N n c (f.toFun ∘ g) := by
  induction n with
  | zero => exact map_zero (ah f)
  | succ n ih => rw [finLinComb, f.map_add, f.map_smul, ih]; rfl

lemma imageFG (f : ModHom M N) (hf : Function.Surjective f.toFun)
    (h : ModData.IsFG R M) : ModData.IsFG R N := by
  obtain ⟨n,g,hg⟩ := h
  refine ⟨n,f.toFun ∘ g, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨c,rfl⟩ := hg x
  exact ⟨c,comb f n c g⟩

lemma joinComb {n m} (g : Fin n → M.Carrier) (h : Fin m → M.Carrier) :
    ∃ (k : Nat) (u : Fin k → M.Carrier), ∀ c d, ∃ e,
      finLinComb R M n c g + finLinComb R M m d h = finLinComb R M k e u := by
  induction n with
  | zero => exact ⟨m,h,fun _ d => ⟨d,M.zero_add _⟩⟩
  | succ n ih =>
    obtain ⟨k,u,hu⟩ := ih (fun i => g i.succ)
    refine ⟨k+1,Fin.cons (g 0) u, fun c d => ?_⟩
    obtain ⟨e,he⟩ := hu (fun i => c i.succ) d
    refine ⟨Fin.cons (c 0) e, ?_⟩
    simp only [finLinComb, Fin.cons_succ]
    exact (M.add_assoc _ _ _).trans (congrArg (M.add _) he)

lemma liftFG (h0 : ModData.IsFG R G.M0) (h1 : ModData.IsFG R G.M1)
    (hq : ModData.IsFG R (cechH1Mod G)) : ModData.IsFG R G.M01 := by
  obtain ⟨n,g,hg⟩ := h0
  obtain ⟨m,h,hh⟩ := h1
  obtain ⟨l,u,hu⟩ := hq
  choose v hv using fun i => onto G (u i)
  obtain ⟨k,w,hw⟩ := joinComb (G.rho0.toFun ∘ g) (G.rho1.toFun ∘ h)
  obtain ⟨j,t,ht⟩ := joinComb w v
  refine ⟨j,t,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hu ((proj G).toFun x)
  have he : (proj G).toFun x = (proj G).toFun (finLinComb R G.M01 l c v) := by
    rw [comb, show (proj G).toFun ∘ v = u from funext hv,hc]
  obtain ⟨⟨a,b⟩,hp⟩ := (eqproj G _ _).mp he
  obtain ⟨d,hd⟩ := hg a
  obtain ⟨e,he'⟩ := hh (-b)
  obtain ⟨r,hr⟩ := hw d e
  obtain ⟨s,hs⟩ := ht r c
  rw [← comb, ← comb, ← hd, ← he'] at hr
  change (ah G.rho0) a + (ah G.rho1) (-b) = _ at hr
  rw [map_neg] at hr
  refine ⟨s, ?_⟩
  rw [← hs, ← hr]
  exact (sub_add_cancel x _).symm.trans (congrArg (· + finLinComb R G.M01 l c v) hp.symm)

lemma mv (S : MayerVietorisSystem R)
    (h : ∀ q, 1 ≤ q → ∀ y : (S.cover q).Carrier, y = (S.cover q).zero)
    (q : Nat) : Function.Surjective (S.delta q).toFun :=
  fun z => (S.exact_total q z).mp (h _ (by omega) _)

lemma cyclic (a : M.Carrier) (h : ∀ x, ∃ r, x = M.smul r a) : ModData.IsFG R M := by
  refine ⟨1,fun _ => a,fun x => ?_⟩
  obtain ⟨r,rfl⟩ := h x
  exact ⟨fun _ => r,(add_zero _).symm⟩


lemma basisFG {I : Type} [DecidableEq I] [Nonempty I] (a : M.Carrier)
    (E : I → M.Carrier →+ ℤ) (inj : ∀ x y, (∀ i, E i x = E i y) → x = y)
    (supp : ∀ x, ∃ s : Finset I, ∀ i, i ∉ s → E i x = 0)
    (mono : ∀ i (z : ℤ), ∃ r, ∀ j, E j (M.smul r a) = if i = j then z else 0) :
    ModData.IsFG R M := by
  apply cyclic a
  intro x
  obtain ⟨s,hs⟩ := supp x
  have aux (t : Finset I) : ∃ r, ∀ j, E j (M.smul r a) = if j ∈ t then E j x else 0 := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨r,hr⟩ := mono (Classical.arbitrary I) 0
      exact ⟨r,fun j => by simp [hr]⟩
    | @insert i t hi ih =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨p,hp⟩ := mono i (E i x)
      refine ⟨R.add p r,fun j => ?_⟩
      rw [M.add_smul]
      change E j (_ + _) = _
      rw [map_add,hp,hr]
      by_cases h : i = j
      · subst j; simp [hi]
      · simp [h, Ne.symm h]
  obtain ⟨r,hr⟩ := aux s
  exact ⟨r,inj _ _ fun i => by rw [hr]; split <;> first | rfl | apply hs i ‹_›⟩

lemma lineFG : ModData.IsFG poly1Ring poly1SubMod := by
  let a : poly1SubMod.Carrier :=
    ⟨⟨fun i => if i = 0 then 1 else 0,1,fun i hi => if_neg (by omega)⟩,
      fun i hi => if_neg (by omega)⟩
  let E : ℕ → poly1SubMod.Carrier →+ ℤ :=
    fun i => AddMonoidHom.mk' (fun x => x.val.val i) (fun _ _ => rfl)
  apply basisFG a E
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i < 0
    · exact (x.property i hi).trans (y.property i hi).symm
    · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
      exact h j
  · intro x
    obtain ⟨n,hn⟩ := x.val.property
    exact ⟨Finset.range n,fun i hi => hn i (by simp at hi; omega)⟩
  · intro i z
    refine ⟨Quot.mk poly1Rel [(i,z)],fun j => ?_⟩
    change z * (if (j : ℤ) - i = 0 then 1 else 0) + 0 = _
    simp [sub_eq_zero,eq_comm]


lemma planeFG : ModData.IsFG poly2Ring poly2SubMod := by
  let a : poly2SubMod.Carrier :=
    ⟨⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0,1,fun i j hij => if_neg (by omega)⟩,
      fun i j hij => if_neg (by omega)⟩
  let E : ℕ × ℕ → poly2SubMod.Carrier →+ ℤ :=
    fun p => AddMonoidHom.mk' (fun x => x.val.val p.1 p.2) (fun _ _ => rfl)
  apply basisFG a E
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    by_cases hi : i < 0 ∨ j < 0
    · exact (x.property i j hi).trans (y.property i j hi).symm
    · obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      exact h (u,v)
  · intro x
    obtain ⟨n,hn⟩ := x.val.property
    refine ⟨Finset.range n ×ˢ Finset.range n, ?_⟩
    rintro ⟨i,j⟩ hi
    exact hn i j (by simp at hi; omega)
  · rintro ⟨i,j⟩ z
    refine ⟨Quot.mk poly2Rel [(i,j,z)],?_⟩
    rintro ⟨u,v⟩
    change z * (if (u : ℤ) - i = 0 ∧ (v : ℤ) - j = 0 then 1 else 0) + 0 = _
    simp [sub_eq_zero,eq_comm]

lemma unbounded (P : ℕ → G.M01.Carrier → Prop)
    (bound : ∀ x, ∃ n, ∀ k ≥ n, P k x)
    (zero : ∀ k, P k G.M01.zero)
    (add : ∀ k x y, P k x → P k y → P k (G.M01.add x y))
    (mul : ∀ k r x, P k x → P k (G.M01.smul r x))
    (im : ∀ k p, P k (cechDiff0 G p))
    (bad : ∀ k, ∃ x, ¬ P k x) : ¬ ModData.IsFG R (cechH1Mod G) := by
  rintro ⟨n,g,hg⟩
  choose v hv using fun i => onto G (g i)
  choose b hb using fun i => bound (v i)
  let k := Finset.univ.sup b
  have aux (m) (u : Fin m → G.M01.Carrier) (hu : ∀ i, P k (u i)) (c) :
      P k (finLinComb R G.M01 m c u) := by
    induction m with
    | zero => exact zero k
    | succ m ih => exact add k _ _ (mul k _ _ (hu 0)) (ih _ (fun i => hu i.succ) _)
  obtain ⟨x,hx⟩ := bad k
  obtain ⟨c,hc⟩ := hg ((proj G).toFun x)
  have he : (proj G).toFun x = (proj G).toFun (finLinComb R G.M01 n c v) := by
    rw [comb, show (proj G).toFun ∘ v = g from funext hv,hc]
  obtain ⟨p,hp⟩ := (eqproj G _ _).mp he
  have h := add k _ _ (im k p) (aux n v (fun i => hb i k (Finset.le_sup (f := b) (Finset.mem_univ i))) c)
  rw [hp] at h
  change P k (x - _ + _) at h
  rw [sub_add_cancel] at h
  exact hx h

lemma lineBad : ¬ ModData.IsFG poly1Ring (cechH1Mod doubledLineGluing) := by
  apply unbounded doubledLineGluing (fun k (x : Laurent1) => ∀ i : ℤ, i < -(k : ℤ) → x.val i = 0)
  · intro x
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,fun k hk i hi => hn i (by omega)⟩
  · exact fun _ _ _ => rfl
  · intro k x y hx hy i hi
    exact congrArg₂ Int.add (hx i hi) (hy i hi)
  · intro k r x hx i hi
    refine Quot.inductionOn (r : Poly1) (fun L => ?_)
    change poly1ActRaw L x.val i = 0
    induction L with
    | nil => rfl
    | cons p t ih =>
      obtain ⟨a,c⟩ := p
      rw [poly1ActRaw,hx _ (by omega),mul_zero,ih,add_zero]
  · intro k p i hi
    change p.1.val.val i + -p.2.val.val i = 0
    rw [p.1.property i (by omega),p.2.property i (by omega),neg_zero,add_zero]
  · intro k
    let x : Laurent1 := ⟨fun i => if i = -(k : ℤ)-1 then 1 else 0,k+2,
      fun i hi => if_neg (by omega)⟩
    exact ⟨x,fun h => one_ne_zero ((if_pos rfl).symm.trans (h (-(k : ℤ)-1) (by omega)))⟩


lemma planeBad : ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing) := by
  apply unbounded puncturedPlaneGluing (fun k (x : Laurent2) =>
    ∀ i j : ℤ, i < -(k : ℤ) → j < 0 → x.val i j = 0)
  · intro x
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,fun k hk i j hi _ => hn i j (Or.inl (by omega))⟩
  · exact fun _ _ _ _ _ => rfl
  · intro k x y hx hy i j hi hj
    exact congrArg₂ Int.add (hx i j hi hj) (hy i j hi hj)
  · intro k r x hx i j hi hj
    refine Quot.inductionOn (r : Poly2) (fun L => ?_)
    change poly2ActRaw L x.val i j = 0
    induction L with
    | nil => rfl
    | cons p t ih =>
      obtain ⟨a,b,c⟩ := p
      rw [poly2ActRaw,hx _ _ (by omega) (by omega),mul_zero,ih,add_zero]
  · intro k p i j hi hj
    change p.1.val.val i j + -p.2.val.val i j = 0
    rw [p.1.property i j hj,p.2.property i j (by omega),neg_zero,add_zero]
  · intro k
    let x : Laurent2 := ⟨fun i j => if i = -(k : ℤ)-1 ∧ j = -1 then 1 else 0,k+2,
      fun i j hij => if_neg (by omega)⟩
    refine ⟨x,fun h => ?_⟩
    have e := h (-(k : ℤ)-1) (-1) (by omega) (by omega)
    simp [x] at e

lemma hartogs : Function.Surjective planeToPunctured.toFun := by
  rintro ⟨⟨x,y⟩,h⟩
  change x.val = y.val at h
  refine ⟨⟨x.val,?_⟩,Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext h))⟩
  rintro i j (hi|hj)
  · rw [h]; exact y.property i j hi
  · exact x.property i j hj

lemma ker (x : G.M01.Carrier) :
    cechH1Proj G x = (cechH1Mod G).zero ↔ ∃ p, cechDiff0 G p = x := by
  have h := eqproj G x 0
  rw [sub_zero] at h
  exact h

lemma vanish (c : (cechH1Mod doubledPlaneGluing).Carrier) :
    c = (cechH1Mod doubledPlaneGluing).zero := by
  obtain ⟨x,rfl⟩ := onto doubledPlaneGluing c
  obtain ⟨a,rfl⟩ := hartogs x
  apply (ker doubledPlaneGluing _).mpr
  refine ⟨(a,0),?_⟩
  change ah planeToPunctured a - ah planeToPunctured 0 = ah planeToPunctured a
  rw [map_zero,sub_zero]

lemma back (f : ModHom M N) (hi : Function.Injective f.toFun)
    (hs : Function.Surjective f.toFun) (h : ModData.IsFG R N) : ModData.IsFG R M := by
  obtain ⟨n,g,hg⟩ := h
  choose v hv using fun i => hs (g i)
  refine ⟨n,v,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hg (f.toFun x)
  exact ⟨c,hi (by rw [comb,show f.toFun ∘ v = g from funext hv,hc])⟩

lemma inject (S : MayerVietorisSystem R)
    (h : ∀ q, 1 ≤ q → ∀ y : (S.cover q).Carrier, y = (S.cover q).zero)
    (q : Nat) (hq : 1 ≤ q) : Function.Injective (S.delta q).toFun := by
  intro x y he
  have hz : ah (S.delta q) (x-y) = 0 := by
    rw [map_sub,sub_eq_zero]; exact he
  obtain ⟨z,hz'⟩ := (S.exact_inter q _).mp hz
  rw [h q hq z] at hz'
  exact sub_eq_zero.mp (hz'.symm.trans (map_zero (ah (S.rMap q))))

lemma kernelDiff (p : G.M0.Carrier × G.M1.Carrier) :
    cechDiff0 G p = G.M01.zero ↔ ∃ x : GlobalSections G, x.1 = p := by
  change (ah G.rho0 p.1 - ah G.rho1 p.2 = 0) ↔ _
  rw [sub_eq_zero]
  constructor
  · exact fun h => ⟨⟨p,h⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact x.property

end OMA.Aux_mo_410652

open OMA.Aux_mo_410652

theorem OMA.solution : type_of% @OMA.S_mo_410652.main := by
  refine ⟨?_,fun _ G => ⟨imageFG _ (onto G),liftFG G⟩,?_,?_,?_⟩
  · intro R G
    refine ⟨fun _ _ => Subtype.ext,?_,onto G,ker G⟩
    exact kernelDiff G
  · intro R S h
    refine ⟨mv S h 0,fun q hq => ?_⟩
    have hi := inject S h q hq
    have hs := mv S h q
    exact ⟨fun _ _ e => hi e,hs,imageFG _ hs,back _ hi hs⟩
  · exact ⟨lineFG,lineFG,fun h => lineBad (imageFG _ (onto doubledLineGluing) h),lineBad⟩
  · have hf := imageFG planeToPunctured hartogs planeFG
    refine ⟨?_,hartogs,hf,imageFG _ (onto doubledPlaneGluing) hf,vanish,planeBad⟩
    intro a b h
    exact Subtype.ext (congrArg (fun x : GlobalSections puncturedPlaneGluing => x.val.1.val) h)

