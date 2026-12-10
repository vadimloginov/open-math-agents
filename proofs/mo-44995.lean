import OMAStatements.S_mo_44995
import Mathlib

-- Problem: mo-44995
-- Upstream: https://mathoverflow.net/questions/44995
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_44995
open OMA.S_mo_44995

theorem cancelL {R : CRing} (M : RMod R) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h' := congrArg (M.add (M.neg a)) h
  simpa only [← M.add_assoc, M.add_left_neg, M.zero_add] using h'

theorem addMapZero {R : CRing} {M N : RMod R} (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero := by
  apply cancelL N (a := f M.zero)
  rw [← hf, M.add_zero, N.add_zero]

theorem sumMap {R : CRing} {M N : RMod R} (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y))
    {n : Nat} (v : Fin n → M.Carrier) :
    f (finSum M v) = finSum N (fun i => f (v i)) := by
  induction n with
  | zero => exact addMapZero f hf
  | succ n ih =>
    simp only [finSum, hf, ih]

theorem sumZero {R : CRing} (M : RMod R) (n : Nat) :
    finSum M (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, M.zero_add]

theorem sumAdd {R : CRing} (M : RMod R) {n : Nat} (v w : Fin n → M.Carrier) :
    finSum M (fun i => M.add (v i) (w i)) = M.add (finSum M v) (finSum M w) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih =>
    simp only [finSum, ih, M.add_assoc]
    rw [← M.add_assoc (w _) (finSum M _) _, M.add_comm (w _), M.add_assoc]

theorem sumSmul {R : CRing} (M : RMod R) (r : R.Carrier) {n : Nat}
    (v : Fin n → M.Carrier) :
    finSum M (fun i => M.smul r (v i)) = M.smul r (finSum M v) :=
  (sumMap (M.smul r) (M.smul_add r) v).symm

def single {R : CRing} (M : RMod R) {n : Nat} (j : Fin n) (x : M.Carrier) :
    Fin n → M.Carrier := fun i => if i = j then x else M.zero

theorem sumSingle {R : CRing} (M : RMod R) {n : Nat} (j : Fin n) (x : M.Carrier) :
    finSum M (single M j x) = x := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [finSum, single, sumZero, M.add_zero]
    · change M.add (single M k.succ x 0)
        (finSum M (fun i : Fin n => single M k.succ x i.succ)) = x
      simp only [single, Ne.symm (Fin.succ_ne_zero k), if_false, M.zero_add, Fin.succ_inj]
      exact ih k

def pair {R : CRing} {A : RAlg R} (P : CapPairing R A) {n : Nat}
    (a : Fin n → A.Carrier) (h : Fin n → P.H.Carrier) :=
  finSum (baseRMod R) (fun i => P.kron (a i) (h i))

theorem pairSingleL {R : CRing} {A : RAlg R} (P : CapPairing R A) {n : Nat}
    (j : Fin n) (a : A.Carrier) (h : Fin n → P.H.Carrier) :
    pair P (single A.toRMod j a) h = P.kron a (h j) := by
  unfold pair
  convert sumSingle (baseRMod R) j (P.kron a (h j)) using 1
  congr 1
  funext i
  by_cases hi : i = j
  · subst i; simp [single]
  · simp only [single, hi, if_false]
    exact addMapZero (N := baseRMod R) (fun a => P.kron a (h i)) (fun x y => P.kron_add_left x y (h i))

theorem pairSingleR {R : CRing} {A : RAlg R} (P : CapPairing R A) {n : Nat}
    (j : Fin n) (a : Fin n → A.Carrier) (h : P.H.Carrier) :
    pair P a (single P.H j h) = P.kron (a j) h := by
  unfold pair
  convert sumSingle (baseRMod R) j (P.kron (a j) h) using 1
  congr 1
  funext i
  by_cases hi : i = j
  · subst i; simp [single]
  · simp only [single, hi, if_false]
    exact addMapZero (N := baseRMod R) (P.kron (a i)) (P.kron_add_right (a i))

def pairHomL {R : CRing} {A : RAlg R} (P : CapPairing R A) {n : Nat}
    (h : Fin n → P.H.Carrier) : RModHom (finPowMod A.toRMod n) (baseRMod R) where
  toFun := fun a => pair P a h
  map_add := by
    intro x y
    unfold pair
    simp only [P.kron_add_left]
    exact sumAdd (baseRMod R) _ _
  map_smul := by
    intro r x
    unfold pair
    simp only [P.kron_smul_left]
    exact sumSmul (baseRMod R) r _

def pairHomR {R : CRing} {A : RAlg R} (P : CapPairing R A) {n : Nat}
    (a : Fin n → A.Carrier) : RModHom (finPowMod P.H n) (baseRMod R) where
  toFun := pair P a
  map_add := by
    intro x y
    unfold pair
    simp only [P.kron_add_right]
    exact sumAdd (baseRMod R) _ _
  map_smul := by
    intro r x
    unfold pair
    simp only [P.kron_smul_right]
    exact sumSmul (baseRMod R) r _

def compHom {R : CRing} {M N K : RMod R} (f : RModHom N K) (g : RModHom M N) :
    RModHom M K where
  toFun := f.toFun ∘ g.toFun
  map_add := by intro x y; simp only [Function.comp_apply, g.map_add, f.map_add]
  map_smul := by intro r x; simp only [Function.comp_apply, g.map_smul, f.map_smul]

def invHom {R : CRing} {M N : RMod R} (f : RModHom M N)
    (e : M.Carrier ≃ N.Carrier) (he : ∀ x, e x = f.toFun x) : RModHom N M where
  toFun := e.symm
  map_add := by
    intro x y
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_add, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  map_smul := by
    intro r x
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_smul, ← he, e.apply_symm_apply]

def cohHom {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n) :
    RModHom (finPowMod D.HB.toRMod n) D.HE.toRMod where
  toFun := cohomLHMap D S
  map_add := by
    intro x y
    unfold cohomLHMap
    simp only [D.pStar.map_add, D.HE.right_distrib]
    exact sumAdd D.HE.toRMod _ _
  map_smul := by
    intro r x
    unfold cohomLHMap
    simp only [D.pStar.map_smul, D.HE.smul_mul_assoc]
    exact sumSmul D.HE.toRMod r _

def homHom {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n) :
    RModHom D.hE.H (finPowMod D.hB.H n) where
  toFun := homLHMap D S
  map_add := by
    intro x y
    funext i
    change D.pLower.toFun (D.hE.cap (S.c i) (D.hE.H.add x y)) =
      D.hB.H.add (D.pLower.toFun (D.hE.cap (S.c i) x)) (D.pLower.toFun (D.hE.cap (S.c i) y))
    rw [D.hE.cap_add_right, D.pLower.map_add]
  map_smul := by
    intro r x
    funext i
    change D.pLower.toFun (D.hE.cap (S.c i) (D.hE.H.smul r x)) =
      D.hB.H.smul r (D.pLower.toFun (D.hE.cap (S.c i) x))
    rw [D.hE.cap_smul_right, D.pLower.map_smul]

theorem transposeEq {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n)
    (a : Fin n → D.HB.Carrier) (h : D.hE.H.Carrier) :
    D.hE.kron (cohomLHMap D S a) h = pair D.hB a (homLHMap D S h) := by
  unfold cohomLHMap pair
  rw [sumMap (N := baseRMod R) (fun a => D.hE.kron a h) (fun x y => D.hE.kron_add_left x y h)]
  congr 1
  funext i
  rw [D.hE.kron_cap, D.kron_p]
  rfl

end OMA.Aux_mo_44995

namespace OMA.Aux_mo_44995
open OMA.S_mo_44995

theorem dualForward {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n)
    (dB : DualReflexive D.hB) (dE : DualReflexive D.hE)
    (eC : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier) (heC : ∀ a, eC a = cohomLHMap D S a) :
    Function.Bijective (homLHMap D S) := by
  constructor
  · intro x y hxy
    apply dE.kron_ext
    intro a
    obtain ⟨b, rfl⟩ := eC.surjective a
    rw [heC, transposeEq, transposeEq, hxy]
  · intro h
    let lam := compHom (pairHomL D.hB h) (invHom (cohHom D S) eC heC)
    refine ⟨dE.repr lam, ?_⟩
    funext j
    apply dB.kron_ext
    intro a
    have hp := transposeEq D S (single D.HB.toRMod j a) (dE.repr lam)
    rw [pairSingleL, dE.kron_repr] at hp
    have hl : lam.toFun (cohomLHMap D S (single D.HB.toRMod j a)) =
        pair D.hB (single D.HB.toRMod j a) h := by
      change pair D.hB (eC.symm (cohomLHMap D S (single D.HB.toRMod j a))) h = _
      rw [← heC, eC.symm_apply_apply]
    rw [hl, pairSingleL] at hp
    exact hp.symm

theorem dualBackward {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n)
    (dB : CohDualReflexive D.hB) (dE : CohDualReflexive D.hE)
    (eH : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier)) (heH : ∀ h, eH h = homLHMap D S h) :
    Function.Bijective (cohomLHMap D S) := by
  constructor
  · intro x y hxy
    funext j
    apply dB.kron_ext_left
    intro h
    obtain ⟨e, he⟩ := eH.surjective (single D.hB.H j h)
    rw [heH] at he
    have hx := transposeEq D S x e
    have hy := transposeEq D S y e
    rw [he, pairSingleR] at hx hy
    rw [← hx, ← hy, hxy]
  · intro b
    let lam := compHom
      ({ toFun := D.hE.kron b
         map_add := D.hE.kron_add_right b
         map_smul := fun r x => D.hE.kron_smul_right r b x } : RModHom D.hE.H (baseRMod R))
      (invHom (homHom D S) eH heH)
    let mu : Fin n → RModHom D.hB.H (baseRMod R) := fun j =>
      compHom lam
        { toFun := single D.hB.H j
          map_add := by
            intro x y
            funext i
            change single D.hB.H j (D.hB.H.add x y) i =
              D.hB.H.add (single D.hB.H j x i) (single D.hB.H j y i)
            by_cases hi : i = j
            · simp [single, hi]
            · simp [single, hi, D.hB.H.zero_add]
          map_smul := by
            intro r x
            funext i
            change single D.hB.H j (D.hB.H.smul r x) i =
              D.hB.H.smul r (single D.hB.H j x i)
            by_cases hi : i = j
            · simp [single, hi]
            · simp [single, hi, addMapZero (D.hB.H.smul r) (D.hB.H.smul_add r)] }
    let a := fun j => dB.reprCoh (mu j)
    refine ⟨a, ?_⟩
    apply dE.kron_ext_left
    intro e
    rw [transposeEq]
    have hsingle : finSum (finPowMod D.hB.H n) (fun j => single D.hB.H j (homLHMap D S e j)) =
        homLHMap D S e := by
      funext i
      rw [sumMap (M := finPowMod D.hB.H n) (N := D.hB.H) (fun v => v i) (fun _ _ => rfl)]
      convert sumSingle D.hB.H i (homLHMap D S e i) using 1
      congr 1
      funext j
      by_cases hij : i = j
      · subst j; simp [single]
      · simp [single, hij, Ne.symm hij]
    have hh := sumMap lam.toFun lam.map_add (fun j => single D.hB.H j (homLHMap D S e j))
    rw [hsingle] at hh
    have hh' : lam.toFun (homLHMap D S e) = D.hE.kron b e := by
      change D.hE.kron b (eH.symm (homLHMap D S e)) = _
      rw [← heH, eH.symm_apply_apply]
    rw [hh'] at hh
    unfold pair
    rw [hh]
    congr 1
    funext j
    exact dB.kron_reprCoh (mu j) (homLHMap D S e j)

end OMA.Aux_mo_44995

namespace OMA.Aux_mo_44995
open OMA.S_mo_44995

def hirzSection : LerayHirschSection hirzebruchDatum 2 where
  c := fun j => if j = 0 then ((1, 0), (0, 0)) else ((0, 0), (1, 0))
  gamma := fun j => if j = 0 then (1, 0) else (0, 1)
  dual_basis := by
    intro j k
    fin_cases j <;> fin_cases k <;> decide
  cohom_expand := by
    intro a
    rcases a with ⟨a,b⟩
    change (a,b) = _
    simp [finSum, intCRing]
  hom_expand := by
    intro a
    rcases a with ⟨a,b⟩
    change (a,b) = _
    simp [finSum, intCRing]

def twoEquiv (T : Type) : (Fin 2 → T) ≃ T × T where
  toFun := fun b => (b 0, b 1)
  invFun := fun p i => if i = 0 then p.1 else p.2
  left_inv := by
    intro b
    funext i
    fin_cases i <;> simp
  right_inv := by intro p; simp

theorem hirzCoh (b : Fin 2 → hirzebruchDatum.HB.Carrier) :
    twoEquiv (Int × Int) b = cohomLHMap hirzebruchDatum hirzSection b := by
  change (b 0, b 1) = _
  simp [cohomLHMap, hirzSection, finSum, hirzebruchDatum, hirzAlg, dualNumAlg, intCRing]

theorem hirzHom (e : hirzebruchDatum.hE.H.Carrier) :
    (twoEquiv (Int × Int)).symm e = homLHMap hirzebruchDatum hirzSection e := by
  funext j
  fin_cases j <;>
    simp [twoEquiv, homLHMap, hirzSection, hirzebruchDatum, hirzCap, intCRing]

theorem noHirzIso :
    ¬ ∃ phi : RAlgHom hirzAlg prodS2S2Alg,
          (∀ a, a.1.1 = 0 → (phi.toFun a).1.1 = 0) ∧
          ∃ inv : RAlgHom prodS2S2Alg hirzAlg,
            (∀ a, inv.toFun (phi.toFun a) = a) ∧ (∀ b, phi.toFun (inv.toFun b) = b) := by
  rintro ⟨phi, hp, inv, hleft, _⟩
  let c : hirzAlg.Carrier := ((0, 0), (1, 0))
  have h0 := hp c rfl
  let a := phi.toFun c
  have ha : a.1.1 = 0 := h0
  have hsq : prodS2S2Alg.mul a a =
      prodS2S2Alg.smul 2 ((0, 0), (0, a.1.2 * a.2.1)) := by
    change ((a.1.1 * a.1.1, a.1.1 * a.1.2 + a.1.2 * a.1.1),
      (a.1.1 * a.2.1 + a.2.1 * a.1.1,
       a.1.1 * a.2.2 + a.1.2 * a.2.1 + a.2.1 * a.1.2 + a.2.2 * a.1.1)) =
      ((2 * 0, 2 * 0), (2 * 0, 2 * (a.1.2 * a.2.1)))
    simp only [ha, zero_mul, mul_zero, zero_add, add_zero]
    congr 2
    ring
  have h := hleft (hirzAlg.mul c c)
  rw [phi.map_mul] at h
  change inv.toFun (prodS2S2Alg.mul a a) = hirzAlg.mul c c at h
  rw [hsq, inv.map_smul] at h
  have hh := congrArg (fun z : hirzAlg.Carrier => z.2.2) h
  change 2 * (inv.toFun ((0, 0), (0, a.1.2 * a.2.1))).2.2 = 1 at hh
  omega

theorem noHopfSection (S : LerayHirschSection hopfDatum 2) : False := by
  have h := S.cohom_expand (0, 1)
  have h' := congrArg (fun z : Int × Int => z.2) h
  simp [finSum, hopfDatum, dualNumAlg, dualNumCap, intCRing] at h'

theorem noHopfSurj :
    ¬ ∃ f : RModHom hopfDatum.hE.H (finPowMod hopfDatum.hB.H 2),
          ∀ y : Fin 2 → hopfDatum.hB.H.Carrier, ∃ x : hopfDatum.hE.H.Carrier, f.toFun x = y := by
  rintro ⟨f, hf⟩
  let u : Int × Int := (1, 0)
  let v : Int × Int := (0, 1)
  have hexp (x : Int × Int) :
      f.toFun x = (finPowMod hopfDatum.hB.H 2).add
        ((finPowMod hopfDatum.hB.H 2).smul x.1 (f.toFun u))
        ((finPowMod hopfDatum.hB.H 2).smul x.2 (f.toFun v)) := by
    have hx : hopfDatum.hE.H.add (hopfDatum.hE.H.smul x.1 u)
        (hopfDatum.hE.H.smul x.2 v) = x := by
      change (x.1 * 1 + x.2 * 0, x.1 * 0 + x.2 * 1) = x
      simp
    calc
      f.toFun x = f.toFun (hopfDatum.hE.H.add (hopfDatum.hE.H.smul x.1 u)
        (hopfDatum.hE.H.smul x.2 v)) := congrArg f.toFun hx.symm
      _ = _ := by rw [f.map_add, f.map_smul, f.map_smul]
  let g : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 × ZMod 2 := fun x =>
    (x.1 * ((f.toFun u 0).1 : ZMod 2) + x.2 * ((f.toFun v 0).1 : ZMod 2),
     x.1 * ((f.toFun u 0).2 : ZMod 2) + x.2 * ((f.toFun v 0).2 : ZMod 2),
     x.1 * ((f.toFun u 1).1 : ZMod 2) + x.2 * ((f.toFun v 1).1 : ZMod 2))
  have hg : Function.Surjective g := by
    intro y
    let z : Fin 2 → Int × Int := fun j =>
      if j = 0 then (y.1.val, y.2.1.val) else (y.2.2.val, 0)
    obtain ⟨x, hx⟩ := hf z
    have h0 := congrFun (hexp x) (0 : Fin 2)
    have h1 := congrFun (hexp x) (1 : Fin 2)
    rw [hx] at h0 h1
    change z 0 = (x.1 * (f.toFun u 0).1 + x.2 * (f.toFun v 0).1,
      x.1 * (f.toFun u 0).2 + x.2 * (f.toFun v 0).2) at h0
    change z 1 = (x.1 * (f.toFun u 1).1 + x.2 * (f.toFun v 1).1,
      x.1 * (f.toFun u 1).2 + x.2 * (f.toFun v 1).2) at h1
    refine ⟨((x.1 : ZMod 2), (x.2 : ZMod 2)), ?_⟩
    have ha := congrArg (fun p : Int × Int => (p.1 : ZMod 2)) h0
    have hb := congrArg (fun p : Int × Int => (p.2 : ZMod 2)) h0
    have hc := congrArg (fun p : Int × Int => (p.1 : ZMod 2)) h1
    simp [z, Int.cast_add, Int.cast_mul] at ha hb hc
    exact Prod.ext ha.symm (Prod.ext hb.symm hc.symm)
  have hcard := Fintype.card_le_of_surjective g hg
  simp [Fintype.card_prod, ZMod.card] at hcard

end OMA.Aux_mo_44995

open OMA.S_mo_44995 OMA.Aux_mo_44995 in
theorem OMA.solution : type_of% @OMA.S_mo_44995.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R D n S b e j
    unfold homLHMap
    rw [← D.hE.cap_mul, ← D.pStar_central, D.hE.cap_mul, D.proj_formula]
  · intro R D n S f j
    unfold homLHMap
    rw [← D.fiber_cap, D.pLower_iLower, ← D.hF.kron_cap, D.HF.one_mul]
  · intro R D n S b e
    exact transposeEq D S b e
  · intro R D n S
    constructor
    · rintro dB dE ⟨eC, heC⟩
      exact ⟨Equiv.ofBijective _ (dualForward D S dB dE eC heC), fun _ => rfl⟩
    · rintro dB dE ⟨eH, heH⟩
      exact ⟨Equiv.ofBijective _ (dualBackward D S dB dE eH heH), fun _ => rfl⟩
  · exact ⟨⟨hirzSection, ⟨twoEquiv _, hirzCoh⟩, ⟨(twoEquiv _).symm, hirzHom⟩⟩, noHirzIso⟩
  · exact ⟨noHopfSection, noHopfSurj⟩
