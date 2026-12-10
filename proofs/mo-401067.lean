import OMAStatements.S_mo_401067
import Mathlib

-- Problem: mo-401067
-- Upstream: https://mathoverflow.net/questions/401067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_401067
open OMA.S_mo_401067

theorem az {G : RawAbGrp} (g : IsAbGrp G) (x : G.car) : G.add x G.zero = x := by
  rw [g.add_comm, g.zero_add]

theorem cancelL {G : RawAbGrp} (g : IsAbGrp G) {x y z : G.car}
    (h : G.add x y = G.add x z) : y = z := by
  have hh := congrArg (G.add (G.neg x)) h
  rw [← g.add_assoc, ← g.add_assoc, g.add_comm (G.neg x) x, g.add_neg, g.zero_add, g.zero_add] at hh
  exact hh

theorem neg_unique {G : RawAbGrp} (g : IsAbGrp G) {x y : G.car} (h : G.add x y = G.zero) :
    y = G.neg x := cancelL g (h.trans (g.add_neg x).symm)

theorem nz {G : RawAbGrp} (g : IsAbGrp G) : G.neg G.zero = G.zero := by
  symm
  exact neg_unique g (g.zero_add G.zero)

theorem nn {G : RawAbGrp} (g : IsAbGrp G) (x : G.car) : G.neg (G.neg x) = x := by
  symm
  apply neg_unique g
  rw [g.add_comm, g.add_neg]

theorem rearr {G : RawAbGrp} (g : IsAbGrp G) (a b c d : G.car) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [g.add_assoc a b, ← g.add_assoc b c d, g.add_comm b c, g.add_assoc c b, ← g.add_assoc a c]

theorem na {G : RawAbGrp} (g : IsAbGrp G) (x y : G.car) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply neg_unique g
  rw [rearr g, g.add_neg, g.add_neg, g.zero_add]

theorem hz {G H : RawAbGrp} (h : IsAbGrp H) {f : AbHom G H}
    (g : IsAbGrp G) (hf : IsAbHom f) : f.fn G.zero = H.zero := by
  apply cancelL h (x := f.fn G.zero)
  rw [← hf, g.zero_add, az h]

theorem hn {G H : RawAbGrp} (h : IsAbGrp H) {f : AbHom G H}
    (g : IsAbGrp G) (hf : IsAbHom f) (x : G.car) :
    f.fn (G.neg x) = H.neg (f.fn x) := by
  apply neg_unique h
  rw [← hf, g.add_neg, hz h g hf]

theorem sa {G : RawAbGrp} (g : IsAbGrp G) (p : Nat) (x y : G.car) :
    signedApply G p (G.add x y) = G.add (signedApply G p x) (signedApply G p y) := by
  unfold signedApply
  split <;> simp_all only [na g]

theorem sz {G : RawAbGrp} (g : IsAbGrp G) (p : Nat) :
    signedApply G p G.zero = G.zero := by
  unfold signedApply
  split <;> simp_all only [nz g]

theorem sh {G H : RawAbGrp} (g : IsAbGrp G) (h : IsAbGrp H) {f : AbHom G H}
    (hf : IsAbHom f) (p : Nat) (x : G.car) :
    f.fn (signedApply G p x) = signedApply H p (f.fn x) := by
  unfold signedApply
  split <;> simp_all only [hn h g hf]

theorem ss {G : RawAbGrp} (g : IsAbGrp G) (p : Nat) (x : G.car) :
    G.add (signedApply G p x) (signedApply G (p+1) x) = G.zero := by
  unfold signedApply
  split <;> split
  · omega
  · exact g.add_neg x
  · rw [g.add_comm, g.add_neg]
  · omega

theorem tg (K : DoubleCpx) (n : Nat) : IsAbGrp (totGrp K n) where
  add_assoc x y z := by funext p q h; exact (K.isAb p q).add_assoc _ _ _
  zero_add x := by funext p q h; exact (K.isAb p q).zero_add _
  add_neg x := by funext p q h; exact (K.isAb p q).add_neg _
  add_comm x y := by funext p q h; exact (K.isAb p q).add_comm _ _

theorem d00 (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) (h : 0+0=n+1) :
    (totDiff K n).fn x 0 0 h = (K.obj 0 0).zero := by omega

theorem d0s (K : DoubleCpx) (n q : Nat) (x : (totGrp K n).car) (h : 0+(q+1)=n+1) :
    (totDiff K n).fn x 0 (q+1) h = (K.dv 0 q).fn (x 0 q (by omega)) := by
  change (K.obj 0 (q+1)).add (K.obj 0 (q+1)).zero ((K.dv 0 q).fn _) = _
  exact (K.isAb 0 (q+1)).zero_add _

theorem ds0 (K : DoubleCpx) (n p : Nat) (x : (totGrp K n).car) (h : (p+1)+0=n+1) :
    (totDiff K n).fn x (p+1) 0 h = (K.dh p 0).fn (x p 0 (by omega)) := by
  change (K.obj (p+1) 0).add ((K.dh p 0).fn _) (K.obj (p+1) 0).zero = _
  exact az (K.isAb (p+1) 0) _

theorem dss (K : DoubleCpx) (n p q : Nat) (x : (totGrp K n).car) (h : (p+1)+(q+1)=n+1) :
    (totDiff K n).fn x (p+1) (q+1) h =
    (K.obj (p+1) (q+1)).add ((K.dh p (q+1)).fn (x p (q+1) (by omega)))
      (signedApply (K.obj (p+1) (q+1)) (p+1) ((K.dv (p+1) q).fn (x (p+1) q (by omega)))) := rfl

theorem th (K : DoubleCpx) (n : Nat) : IsAbHom (totDiff K n) := by
  intro x y
  funext p q h
  change (totDiff K n).fn ((totGrp K n).add x y) p q h =
    (K.obj p q).add ((totDiff K n).fn x p q h) ((totDiff K n).fn y p q h)
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q => rw [d0s, d0s, d0s]; exact K.dv_hom 0 q _ _
  | succ p =>
    cases q with
    | zero => rw [ds0, ds0, ds0]; exact K.dh_hom p 0 _ _
    | succ q =>
      rw [dss, dss, dss]
      change (K.obj (p+1) (q+1)).add ((K.dh p (q+1)).fn ((K.obj p (q+1)).add _ _))
        (signedApply _ _ ((K.dv (p+1) q).fn ((K.obj (p+1) q).add _ _))) = _
      rw [K.dh_hom, K.dv_hom, sa (K.isAb _ _), rearr (K.isAb _ _)]

theorem ts (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) :
    (totDiff K (n+1)).fn ((totDiff K n).fn x) = (totGrp K (n+2)).zero := by
  funext p q h
  change (totDiff K (n+1)).fn ((totDiff K n).fn x) p q h = (K.obj p q).zero
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      cases q with
      | zero => omega
      | succ q => simp only [d0s, K.dv_sq]
  | succ p =>
    cases q with
    | zero =>
      cases p with
      | zero => omega
      | succ p => simp only [ds0, K.dh_sq]
    | succ q =>
      cases p with
      | zero =>
        cases q with
        | zero =>
          simp only [dss, d0s, ds0, ← K.comm, signedApply]
          exact (K.isAb 1 1).add_neg _
        | succ q =>
          simp only [dss, d0s]
          rw [K.dv_hom 1 (q+1), sh (K.isAb 1 (q+1)) (K.isAb 1 (q+2)) (K.dv_hom 1 (q+1)),
            K.dv_sq, sz (K.isAb 1 (q+2)), az (K.isAb 1 (q+2)), ← K.comm]
          exact (K.isAb 1 (q+2)).add_neg _
      | succ p =>
        cases q with
        | zero =>
          simp only [dss, ds0]
          rw [K.dh_hom (p+1) 1, K.dh_sq, (K.isAb (p+2) 1).zero_add,
            sh (K.isAb (p+1) 1) (K.isAb (p+2) 1) (K.dh_hom (p+1) 1), ← K.comm]
          exact ss (K.isAb _ _) (p+1) _
        | succ q =>
          simp only [dss]
          rw [K.dh_hom (p+1) (q+2), K.dv_hom (p+2) (q+1),
            K.dh_sq, (K.isAb (p+2) (q+2)).zero_add,
            sh (K.isAb (p+1) (q+2)) (K.isAb (p+2) (q+2)) (K.dh_hom (p+1) (q+2)),
            sh (K.isAb (p+2) (q+1)) (K.isAb (p+2) (q+2)) (K.dv_hom (p+2) (q+1)),
            K.dv_sq, sz (K.isAb (p+2) (q+2)), az (K.isAb (p+2) (q+2)), ← K.comm]
          exact ss (K.isAb _ _) (p+1) _

def pi0 (K : DoubleCpx) (hAb : ∀ n, IsAbGrp (totGrp K n))
    (hHom : ∀ n, IsAbHom (totDiff K n))
    (hSq : ∀ n x, (totDiff K (n+1)).fn ((totDiff K n).fn x) = (totGrp K (n+2)).zero) :
    CochainMap (mkTotCpx K hAb hHom hSq) (colCpx K 0) where
  f n := ⟨projCol0Fn K n⟩
  f_hom n := fun _ _ => rfl
  comm n x := by
    change (K.dv 0 n).fn (x 0 n (Nat.zero_add n)) = (totDiff K n).fn x 0 (n+1) (Nat.zero_add _)
    exact (d0s K n n x (Nat.zero_add _)).symm

def hd (K : DoubleCpx) : CochainMap (colCpx K 0) (colCpx K 1) where
  f := K.dh 0
  f_hom := K.dh_hom 0
  comm n x := (K.comm 0 n x).symm

theorem cocz (A : CochainCpx) (n : Nat) : IsCocycle A n (A.obj n).zero :=
  hz (A.isAb _) (A.isAb _) (A.d_hom n)

def cocmap {A B : CochainCpx} (f : CochainMap A B) (n : Nat) (c : Cocycle A n) : Cocycle B n :=
  ⟨(f.f n).fn c.1, by
    change (B.d n).fn ((f.f n).fn c.1) = _
    rw [f.comm, c.2, hz (B.isAb _) (A.isAb _) (f.f_hom _)]⟩

def cohmap {A B : CochainCpx} (f : CochainMap A B) (n : Nat) : Cohom A n → Cohom B n :=
  Quot.lift (fun c => cohomClass B n (cocmap f n c)) (by
    intro a b h
    cases h with
    | coboundary a b w h =>
      apply Quot.sound
      apply CohomRel.coboundary (b := (f.f _).fn w)
      change (B.obj _).add ((f.f _).fn a.1) ((B.obj _).neg ((f.f _).fn b.1)) = _
      rw [← hn (B.isAb _) (A.isAb _) (f.f_hom _), ← f.f_hom, h, f.comm])


def total (K : DoubleCpx) : CochainCpx := mkTotCpx K (tg K) (th K) (ts K)

theorem edge_formula (K : DoubleCpx) (n : Nat) (c : Cocycle (total K) n) :
    ∃ hc0 : IsCocycle (colCpx K 0) n (projCol0Fn K n c.1),
      cohmap (pi0 K (tg K) (th K) (ts K)) n (cohomClass (total K) n c) =
        cohomClass (colCpx K 0) n ⟨projCol0Fn K n c.1, hc0⟩ :=
  ⟨(cocmap (pi0 K (tg K) (th K) (ts K)) n c).2, rfl⟩

theorem factor_edge (K : DoubleCpx) (n : Nat) (c : Cohom (total K) n) :
    cohmap (hd K) n (cohmap (pi0 K (tg K) (th K) (ts K)) n c) =
    cohomZero (colCpx K 1) n (cocz (colCpx K 1) n) := by
  induction c using Quot.ind with
  | mk c =>
    rcases c with ⟨x,hx⟩
    change (totGrp K n).car at x
    have hc : (totDiff K n).fn x = (totGrp K (n+1)).zero := hx
    cases n with
    | zero =>
      have h := congrFun (congrFun (congrFun hc 1) 0) rfl
      change (totDiff K 0).fn x 1 0 rfl = (K.obj 1 0).zero at h
      rw [ds0] at h
      change cohomClass (colCpx K 1) 0 _ = cohomClass (colCpx K 1) 0 _
      congr 1
      apply Subtype.ext
      exact h
    | succ n =>
      have h := congrFun (congrFun (congrFun hc 1) (n+1)) (by omega)
      change (totDiff K (n+1)).fn x 1 (n+1) (by omega) = (K.obj 1 (n+1)).zero at h
      rw [dss] at h
      change (K.obj 1 (n+1)).add ((K.dh 0 (n+1)).fn (x 0 (n+1) (by omega)))
        ((K.obj 1 (n+1)).neg ((K.dv 1 n).fn (x 1 n (by omega)))) = _ at h
      have he : (K.dh 0 (n+1)).fn (x 0 (n+1) (by omega)) =
          (K.dv 1 n).fn (x 1 n (by omega)) := by
        have hh := neg_unique (K.isAb 1 (n+1)) h
        have hh2 := congrArg (K.obj 1 (n+1)).neg hh
        rw [nn (K.isAb _ _), nn (K.isAb _ _)] at hh2
        exact hh2.symm
      change cohomClass (colCpx K 1) (n+1) _ = cohomClass (colCpx K 1) (n+1) _
      apply Quot.sound
      apply CohomRel.coboundary (b := x 1 n (by omega))
      change (K.obj 1 (n+1)).add ((K.dh 0 (n+1)).fn (x 0 (n+1) (by omega)))
        ((K.obj 1 (n+1)).neg (K.obj 1 (n+1)).zero) = _
      rw [nz (K.isAb _ _), az (K.isAb _ _), he]
      rfl

def axis (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car) : (totGrp K p).car :=
  fun p' q h => match q, h with
    | 0, h => cast (congrArg (fun k => (K.obj k 0).car) (show p = p' by omega)) z
    | q+1, _ => (K.obj p' (q+1)).zero

theorem axis_same (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car) :
    axis K p z p 0 (Nat.add_zero p) = z := rfl

theorem axis_other (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car)
    (a b : Nat) (h : a+b=p) (hb : b ≠ 0) :
    axis K p z a b h = (K.obj a b).zero := by
  cases b with
  | zero => contradiction
  | succ b => rfl

theorem axis_coc (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car)
    (hv : (K.dv p 0).fn z = (K.obj p 1).zero)
    (hh : (K.dh p 0).fn z = (K.obj (p+1) 0).zero) :
    IsCocycle (total K) p (axis K p z) := by
  change (totDiff K p).fn (axis K p z) = (totGrp K (p+1)).zero
  funext a b h
  change (totDiff K p).fn (axis K p z) a b h = (K.obj a b).zero
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [d0s]
      cases b with
      | zero =>
        have hp : p = 0 := by omega
        subst p
        exact hv
      | succ b => exact hz (K.isAb _ _) (K.isAb _ _) (K.dv_hom _ _)
  | succ a =>
    cases b with
    | zero =>
      rw [ds0]
      have hp : p = a := by omega
      subst p
      exact hh
    | succ b =>
      rw [dss]
      cases b with
      | zero =>
        have hp : p = a+1 := by omega
        subst p
        change (K.obj (a+1) 1).add ((K.dh a 1).fn (K.obj a 1).zero)
          (signedApply _ _ ((K.dv (a+1) 0).fn z)) = _
        rw [hz (K.isAb _ _) (K.isAb _ _) (K.dh_hom _ _), hv, sz (K.isAb _ _), (K.isAb _ _).zero_add]
      | succ b =>
        change (K.obj (a+1) (b+2)).add ((K.dh a (b+2)).fn (K.obj a (b+2)).zero)
          (signedApply _ _ ((K.dv (a+1) (b+1)).fn (K.obj (a+1) (b+1)).zero)) = _
        rw [hz (K.isAb _ _) (K.isAb _ _) (K.dh_hom _ _),
          hz (K.isAb _ _) (K.isAb _ _) (K.dv_hom _ _), sz (K.isAb _ _), (K.isAb _ _).zero_add]

theorem part1 : part1_total_complex_and_edge_morphisms := by
  intro K
  refine ⟨tg K, th K, ts K, ?_, ?_⟩
  · refine ⟨pi0 K (tg K) (th K) (ts K), fun _ _ => rfl, ?_⟩
    intro n
    refine ⟨cohmap (pi0 K (tg K) (th K) (ts K)) n, cohmap (hd K) n,
      cocz (colCpx K 1) n, edge_formula K n, ?_, factor_edge K n⟩
    intro z
    exact ⟨(cocmap (hd K) n z).2, rfl⟩
  · intro p z hv hh
    exact ⟨⟨axis K p z, axis_coc K p z hv hh⟩, axis_same K p z, axis_other K p z⟩

def totmapFn {K L : DoubleCpx} (φ : DoubleCpxMap K L) (n : Nat)
    (x : (totGrp K n).car) : (totGrp L n).car :=
  fun p q h => (φ.f p q).fn (x p q h)

theorem totmap_comm {K L : DoubleCpx} (φ : DoubleCpxMap K L) (n : Nat)
    (x : (totGrp K n).car) :
    (totDiff L n).fn (totmapFn φ n x) = totmapFn φ (n+1) ((totDiff K n).fn x) := by
  funext p q h
  change (totDiff L n).fn (totmapFn φ n x) p q h =
    (φ.f p q).fn ((totDiff K n).fn x p q h)
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [d0s, d0s]
      exact φ.comm_v 0 q _
  | succ p =>
    cases q with
    | zero =>
      rw [ds0, ds0]
      exact φ.comm_h p 0 _
    | succ q =>
      rw [dss, dss]
      change (L.obj (p+1) (q+1)).add ((L.dh p (q+1)).fn ((φ.f p (q+1)).fn _))
        (signedApply _ _ ((L.dv (p+1) q).fn ((φ.f (p+1) q).fn _))) = _
      rw [φ.comm_h, φ.comm_v, φ.f_hom (p+1) (q+1),
        sh (K.isAb (p+1) (q+1)) (L.isAb (p+1) (q+1)) (φ.f_hom (p+1) (q+1))]

theorem part2 : part2_derived_truncation_identification := by
  constructor
  · intro A I F hAb hHom hSq
    refine ⟨?_, ⟨pi0 _ hAb hHom hSq, fun _ _ => rfl⟩⟩
    intro x
    exact ⟨axis I.res 0 ((I.aug 0).fn x), rfl, rfl⟩
  · intro K L φ hAbK hHomK hSqK hAbL hHomL hSqL
    let totPhi : CochainMap (mkTotCpx K hAbK hHomK hSqK) (mkTotCpx L hAbL hHomL hSqL) :=
      { f := fun n => ⟨totmapFn φ n⟩
        f_hom := by
          intro n x y
          funext p q h
          exact φ.f_hom p q _ _
        comm := totmap_comm φ }
    let colPhi : CochainMap (colCpx K 0) (colCpx L 0) :=
      { f := φ.f 0
        f_hom := φ.f_hom 0
        comm := φ.comm_v 0 }
    exact ⟨totPhi, colPhi, fun _ _ => rfl, fun _ _ => rfl⟩

theorem intAb : IsAbGrp intAbGrp where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

def wK (b : Bool) : DoubleCpx where
  obj _ _ := intAbGrp
  isAb _ _ := intAb
  dh p q := ⟨fun x => if b = true ∧ p = 0 ∧ q = 1 then x else (0 : Int)⟩
  dv _ _ := ⟨fun _ => (0 : Int)⟩
  dh_hom p q x y := by
    change Int at x y
    change (if b = true ∧ p = 0 ∧ q = 1 then (x : Int) + y else 0) =
      (if b = true ∧ p = 0 ∧ q = 1 then x else 0) + (if b = true ∧ p = 0 ∧ q = 1 then y else 0)
    split <;> simp_all
  dv_hom _ _ _ _ := rfl
  dh_sq p q x := by
    change (if b = true ∧ p+1 = 0 ∧ q = 1 then _ else (0 : Int)) = 0
    simp
  dv_sq _ _ _ := rfl
  comm p q x := by
    change (if b = true ∧ p = 0 ∧ q+1 = 1 then (0 : Int) else 0) = 0
    split <;> rfl

def colEval (b : Bool) (p : Nat) : Cohom (colCpx (wK b) p) 1 → Int :=
  Quot.lift (fun c => c.1) (by
    intro a c h
    cases h with
    | coboundary a c w h =>
      have hh := neg_unique intAb h
      have hh2 := congrArg intAbGrp.neg hh
      exact (nn intAb a.1).symm.trans (hh2.symm.trans (nn intAb c.1)))

def colOne (b : Bool) : Cohom (colCpx (wK b) 0) 1 :=
  cohomClass _ 1 ⟨(1 : Int), rfl⟩

theorem w_false_coc (x : (totGrp (wK false) 1).car) :
    IsCocycle (total (wK false)) 1 x := by
  change (totDiff (wK false) 1).fn x = (totGrp (wK false) 2).zero
  funext p q h
  change (totDiff (wK false) 1).fn x p q h = ((wK false).obj p q).zero
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q => rw [d0s]; rfl
  | succ p =>
    cases q with
    | zero => rw [ds0]; rfl
    | succ q =>
      rw [dss]
      change intAbGrp.add intAbGrp.zero (signedApply intAbGrp (p+1) intAbGrp.zero) = intAbGrp.zero
      rw [sz intAb]
      rfl

theorem w_true_coc (x : (totGrp (wK true) 1).car)
    (hx : IsCocycle (total (wK true)) 1 x) : x 0 1 rfl = (0 : Int) := by
  have h : (totDiff (wK true) 1).fn x = (totGrp (wK true) 2).zero := hx
  have h2 := congrFun (congrFun (congrFun h 1) 1) rfl
  change (totDiff (wK true) 1).fn x 1 1 rfl = (0 : Int) at h2
  rw [dss] at h2
  change intAbGrp.add (x 0 1 rfl) intAbGrp.zero = intAbGrp.zero at h2
  exact (az intAb (x 0 1 rfl)).symm.trans h2

theorem part3 : part3_concrete_witnesses := by
  constructor
  · let K := wK false
    refine ⟨K, tg K, th K, ts K, cohmap (pi0 K (tg K) (th K) (ts K)) 1,
      cocz (colCpx K 0) 1, edge_formula K 1, ?_⟩
    let x : (totGrp K 1).car := fun _ _ _ => (1 : Int)
    refine ⟨cohomClass (total K) 1 ⟨x,w_false_coc x⟩, ?_⟩
    intro h
    have hh := congrArg (colEval false 0) h
    change (1 : Int) = 0 at hh
    omega
  · let K := wK true
    refine ⟨K, tg K, th K, ts K, cohmap (pi0 K (tg K) (th K) (ts K)) 1,
      cocz (colCpx K 0) 1, edge_formula K 1, colOne true, ?_, ?_⟩
    · intro h
      have hh := congrArg (colEval true 0) h
      change (1 : Int) = 0 at hh
      omega
    · intro c
      induction c using Quot.ind with
      | mk c =>
        intro h
        have hh := congrArg (colEval true 0) h
        change c.1 0 1 rfl = (1 : Int) at hh
        have hz := w_true_coc c.1 c.2
        exact Int.zero_ne_one (hz.symm.trans hh)

end OMA.Aux_mo_401067

theorem OMA.solution : type_of% @OMA.S_mo_401067.main := by
  exact ⟨OMA.Aux_mo_401067.part1, OMA.Aux_mo_401067.part2, OMA.Aux_mo_401067.part3⟩
