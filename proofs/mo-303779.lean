import OMAStatements.S_mo_303779
import Mathlib

-- Problem: mo-303779
-- Upstream: https://mathoverflow.net/questions/303779
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_303779
open OMA.S_mo_303779

def ns (V : QVec) (n : Nat) (x : V.Carrier) : V.Carrier :=
  Nat.rec V.zero (fun _ y => V.add y x) n

def zs (V : QVec) (n : Int) (x : V.Carrier) : V.Carrier :=
  match n with
  | .ofNat k => ns V k x
  | .negSucc k => V.neg (ns V (k+1) x)

instance (V : QVec) : AddCommGroup V.Carrier where
  add := V.add
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero := V.zero
  zero_add := V.zero_add
  add_zero := V.add_zero
  neg := V.neg
  neg_add_cancel := V.add_left_neg
  nsmul := ns V
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := zs V
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

instance (V : QVec) : Module ℚ V.Carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_add := V.smul_add
  add_smul := V.add_smul
  smul_zero := by
    intro r
    have h := V.smul_add r V.zero V.zero
    rw [V.zero_add] at h
    change V.smul r V.zero = V.smul r V.zero + V.smul r V.zero at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  zero_smul := by
    intro x
    have h := V.add_smul 0 0 x
    simp only [add_zero] at h
    change V.smul 0 x = V.smul 0 x + V.smul 0 x at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

def lin {V W : QVec} (f : QHom V W) : V.Carrier →ₗ[ℚ] W.Carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_smul' := f.map_smul

variable (D : GenCyclicData)
def T (n : Nat) : (D.C n).Carrier →ₗ[ℚ] (D.C n).Carrier :=
  LinearMap.id - lin (D.t n)
def H (n : Nat) := (lin (D.lamInv n)).comp (lin (D.sigma n))
def P (n : Nat) := (lin (D.lamInv n)).comp (lin (D.norm n))
def B (n : Nat) := lin (D.b n)
def A (n : Nat) := lin (D.b' n)
def N (n : Nat) := lin (D.norm n)
def L (n : Nat) := lin (D.lamInv n)
def S (n : Nat) := - (L D n).comp ((A D n).comp ((H D (n+1)).comp (B D (n+1))))

lemma TB (n : Nat) (x : (D.C (n+1)).Carrier) :
    T D n (A D n x) = B D n (T D (n+1) x) := D.one_sub_t_b' n x
lemma AN (n : Nat) (x : (D.C (n+1)).Carrier) :
    A D n (N D (n+1) x) = N D n (B D n x) := D.b'_norm n x
lemma TN (n : Nat) (x : (D.C n).Carrier) : T D n (N D n x) = 0 := D.one_sub_t_norm n x
lemma NT (n : Nat) (x : (D.C n).Carrier) : N D n (T D n x) = 0 := D.norm_one_sub_t n x
lemma TH (n : Nat) (x : (D.C n).Carrier) : T D n (H D n x) = x - P D n x :=
  D.one_sub_t_sigmaTilde n x
lemma HT (n : Nat) (x : (D.C n).Carrier) : H D n (T D n x) = x - P D n x :=
  D.sigmaTilde_one_sub_t n x
lemma PN (n : Nat) (x : (D.C n).Carrier) : P D n x = N D n (L D n x) :=
  (D.norm_lamInv_comm n x).symm
lemma BB (n : Nat) (x : (D.C (n+2)).Carrier) : B D n (B D (n+1) x) = 0 := D.b_sq n x
lemma AA (n : Nat) (x : (D.C (n+2)).Carrier) : A D n (A D (n+1) x) = 0 := D.b'_sq n x
lemma P_eq (n : Nat) (x : (D.C n).Carrier) : P D n x = L D n (N D n x) := rfl
lemma kerN (n : Nat) (x : (D.C n).Carrier) (h : N D n x = 0) :
    T D n (H D n x) = x := by
  rw [TH, P_eq, h, map_zero, sub_zero]
lemma kerT (n : Nat) (x : (D.C n).Carrier) (h : T D n x = 0) :
    P D n x = x := by
  have hh := HT D n x
  rw [h, map_zero] at hh
  exact (sub_eq_zero.mp hh.symm).symm
lemma S_eq (n : Nat) (x : (D.C (n+2)).Carrier) :
    S D n x = - L D n (A D n (H D (n+1) (B D (n+1) x))) := rfl

end OMA.Aux_mo_303779

namespace OMA.Aux_mo_303779
open OMA.S_mo_303779
variable (D : GenCyclicData)

lemma cycle_iff (n : Nat) (x : (D.C (n+1)).Carrier) :
    IsCyclicCycle D (n+1) x ↔ N D n (B D n x) = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    change B D n x = T D n w at hw
    rw [hw, NT]
  · intro h
    exact ⟨H D n (B D n x), (kerN D n _ h).symm⟩

lemma boundary (n : Nat) (x : (D.C n).Carrier) (u : (D.C (n+1)).Carrier)
    (h : N D n (x - B D n u) = 0) : IsCyclicBoundary D n x := by
  refine ⟨u, H D n (x - B D n u), ?_⟩
  change x = B D n u + T D n (H D n (x - B D n u))
  rw [kerN D n _ h]
  abel

lemma homologous_P (n : Nat) (x : (D.C n).Carrier) :
    N D n (x - P D n x) = 0 := by
  rw [← TH]
  exact NT D n _

lemma explicit_cycle (n : Nat) (x : (D.C (n+2)).Carrier)
    (hx : IsCyclicCycle D (n+2) x) : IsCyclicCycle D n (explicitS D n x) := by
  let y := H D (n+1) (B D (n+1) x)
  have hy : T D (n+1) y = B D (n+1) x := kerN D _ _ ((cycle_iff D _ _).mp hx)
  have ha : T D n (A D n y) = 0 := by rw [TB, hy, BB]
  have hp : N D n (L D n (A D n y)) = A D n y := by
    rw [← PN]
    exact kerT D _ _ ha
  cases n with
  | zero => trivial
  | succ k =>
    apply (cycle_iff D k _).mpr
    change N D k (B D k (- L D (k+1) (A D (k+1) y))) = 0
    rw [map_neg, map_neg, ← AN, hp, AA, neg_zero]

lemma explicit_boundary (n : Nat) (x : (D.C (n+2)).Carrier)
    (hx : IsCyclicBoundary D (n+2) x) : IsCyclicBoundary D n (explicitS D n x) := by
  obtain ⟨u, v, hv⟩ := hx
  change x = B D (n+2) u + T D (n+2) v at hv
  have hb : B D (n+1) x = T D (n+1) (A D (n+1) v) := by
    rw [hv, map_add, BB, zero_add, TB]
  let w := L D (n+1) (A D (n+1) v)
  have hs : explicitS D n x = P D n (B D n w) := by
    change S D n x = _
    rw [S_eq, hb, HT, map_sub, AA, zero_sub, map_neg, neg_neg, PN, AN]
    rfl
  apply boundary D n _ (w)
  rw [hs, ← neg_sub, map_neg, homologous_P, neg_zero]

end OMA.Aux_mo_303779

namespace OMA.Aux_mo_303779
open OMA.S_mo_303779
variable (D : GenCyclicData)

lemma de (n : Nat) (x : TotCC D (n+1)) (p q : Nat) (h : p+q=n)
    (hp : p % 2 = 0) :
    deltaCC D n x p q h = B D q (x p (q+1) (by omega)) +
      T D q (x (p+1) q (by omega)) := by
  simp only [deltaCC, hp]
  rfl

lemma doo (n : Nat) (x : TotCC D (n+1)) (p q : Nat) (h : p+q=n)
    (hp : p % 2 ≠ 0) :
    deltaCC D n x p q h = - A D q (x p (q+1) (by omega)) +
      N D q (x (p+1) q (by omega)) := by
  have hp' : p % 2 = 1 := by omega
  simp only [deltaCC, hp']
  rfl

lemma delta_add (n : Nat) (x y : TotCC D (n+1)) :
    deltaCC D n (totCCAdd D (n+1) x y) =
      totCCAdd D n (deltaCC D n x) (deltaCC D n y) := by
  funext p q h
  have hh : totCCAdd D n (deltaCC D n x) (deltaCC D n y) p q h =
      deltaCC D n x p q h + deltaCC D n y p q h := rfl
  rw [hh]
  by_cases hp : p % 2 = 0
  · rw [de D _ _ _ _ _ hp, de D _ _ _ _ _ hp, de D _ _ _ _ _ hp]
    change B D q (_ + _) + T D q (_ + _) = _
    simp only [map_add]
    abel
  · rw [doo D _ _ _ _ _ hp, doo D _ _ _ _ _ hp, doo D _ _ _ _ _ hp]
    change - A D q (_ + _) + N D q (_ + _) = _
    simp only [map_add, neg_add_rev]
    abel

lemma delta_smul (n : Nat) (r : ℚ) (x : TotCC D (n+1)) :
    deltaCC D n (totCCSmul D (n+1) r x) =
      totCCSmul D n r (deltaCC D n x) := by
  funext p q h
  have hh : totCCSmul D n r (deltaCC D n x) p q h =
      r • deltaCC D n x p q h := rfl
  rw [hh]
  by_cases hp : p % 2 = 0
  · rw [de D _ _ _ _ _ hp, de D _ _ _ _ _ hp]
    change B D q (r • _) + T D q (r • _) = _
    simp only [map_smul, smul_add]
  · rw [doo D _ _ _ _ _ hp, doo D _ _ _ _ _ hp]
    change - A D q (r • _) + N D q (r • _) = _
    simp only [map_smul, smul_add, smul_neg]

lemma delta_sq (n : Nat) (x : TotCC D (n+2)) :
    deltaCC D n (deltaCC D (n+1) x) = totCCZero D n := by
  funext p q h
  change _ = (0 : (D.C q).Carrier)
  by_cases hp : p % 2 = 0
  · have hp' : (p+1) % 2 ≠ 0 := by omega
    rw [de D _ _ _ _ _ hp, de D _ _ _ _ _ hp, doo D _ _ _ _ _ hp']
    simp only [map_add, map_neg, BB, TN, TB, zero_add, add_zero, add_neg_cancel]
  · have hp' : (p+1) % 2 = 0 := by omega
    rw [doo D _ _ _ _ _ hp, doo D _ _ _ _ _ hp, de D _ _ _ _ _ hp']
    simp only [map_add, map_neg, AA, NT, AN, neg_zero, zero_add, add_zero,
      neg_add_cancel]

lemma shift_chain (n : Nat) (x : TotCC D (n+3)) :
    shiftCC D n (deltaCC D (n+2) x) = deltaCC D n (shiftCC D (n+1) x) := by
  funext p q h
  change deltaCC D (n+2) x (p+2) q _ = _
  by_cases hp : p % 2 = 0
  · have hp' : (p+2) % 2 = 0 := by omega
    rw [de D _ _ _ _ _ hp', de D _ _ _ _ _ hp]
    simp only [shiftCC]
  · have hp' : (p+2) % 2 ≠ 0 := by omega
    rw [doo D _ _ _ _ _ hp', doo D _ _ _ _ _ hp]
    simp only [shiftCC]

end OMA.Aux_mo_303779

namespace OMA.Aux_mo_303779
open OMA.S_mo_303779
variable (D : GenCyclicData)

lemma agree_core (n : Nat) (x : (D.C (n+2)).Carrier) (y : (D.C (n+1)).Carrier)
    (z : (D.C n).Carrier) (h1 : B D (n+1) x + T D (n+1) y = 0)
    (h2 : - A D n y + N D n z = 0) :
    CyclicHomologous D n (explicitS D n x) z := by
  have h1' : B D (n+1) x = - T D (n+1) y := eq_neg_of_add_eq_zero_left h1
  have h2' : A D n y = N D n z := by
    have hh := eq_neg_of_add_eq_zero_left h2
    simpa only [neg_inj] using hh
  have hh : S D n x = P D n z - P D n (B D n (L D (n+1) y)) := by
    rw [S_eq, h1', map_neg, HT, map_neg, map_neg, neg_neg, map_sub, map_sub,
      h2', PN D (n+1), AN]
    change L D n (N D n z) - L D n (N D n (B D n (L D (n+1) y))) = _
    rfl
  change IsCyclicBoundary D n (S D n x - z)
  apply boundary D n _ (- L D (n+1) y)
  rw [hh, map_neg]
  have he : P D n z - P D n (B D n (L D (n+1) y)) - z - - B D n (L D (n+1) y) =
      (B D n (L D (n+1) y) - P D n (B D n (L D (n+1) y))) - (z - P D n z) := by abel
  rw [he, map_sub, homologous_P, homologous_P, sub_zero]

lemma agreement (n : Nat) (xi : TotCC D (n+2))
    (h : deltaCC D (n+1) xi = totCCZero D (n+1)) :
    IsCyclicCycle D (n+2) (xi 0 (n+2) (Nat.zero_add (n+2))) ∧
    IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
    CyclicHomologous D n (explicitS D n (xi 0 (n+2) (Nat.zero_add (n+2))))
      (shiftCC D n xi 0 n (Nat.zero_add n)) := by
  have h1 : B D (n+1) (xi 0 (n+2) (by omega)) +
      T D (n+1) (xi 1 (n+1) (by omega)) = 0 := by
    have hh := congrFun (congrFun (congrFun h 0) (n+1)) (by omega)
    rw [de D _ _ _ _ _ (by decide)] at hh
    exact hh
  have h2 : - A D n (xi 1 (n+1) (by omega)) + N D n (xi 2 n (by omega)) = 0 := by
    have hh := congrFun (congrFun (congrFun h 1) n) (by omega)
    rw [doo D _ _ _ _ _ (by decide)] at hh
    exact hh
  refine ⟨?_, ?_, agree_core D n _ _ _ h1 h2⟩
  · refine ⟨-xi 1 (n+1) (by omega), ?_⟩
    change B D (n+1) _ = T D (n+1) (- _)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h1
  · cases n with
    | zero => trivial
    | succ k =>
      have hk := congrFun (congrFun (congrFun h 2) k) (by omega)
      rw [de D _ _ _ _ _ (by decide)] at hk
      refine ⟨-xi 3 k (by omega), ?_⟩
      change B D k (xi 2 (k+1) (by omega)) = T D k (-xi 3 k (by omega))
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hk

lemma lamInv_scalar (n : Nat)
    (h : ∀ m (z : (D.C m).Carrier), (D.lam m).toFun z =
      (D.C m).smul (Int.ofNat (m+1) : Rat) z) (x : (D.C n).Carrier) :
    L D n x = ((Int.ofNat (n+1) : ℚ)⁻¹) • x := by
  have hn : (Int.ofNat (n+1) : ℚ) ≠ 0 := by
    have hi : Int.ofNat (n+1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
    exact_mod_cast hi
  have hh := D.lam_lamInv n x
  rw [h] at hh
  change (Int.ofNat (n+1) : ℚ) • L D n x = x at hh
  calc
    L D n x = ((Int.ofNat (n+1) : ℚ)⁻¹) • ((Int.ofNat (n+1) : ℚ) • L D n x) := by
      rw [← mul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [hh]

lemma specialization (n : Nat)
    (h : ∀ m (z : (D.C m).Carrier), (D.lam m).toFun z =
      (D.C m).smul (Int.ofNat (m+1) : Rat) z) (x : (D.C (n+2)).Carrier) :
    explicitS D n x =
      (D.C n).smul (-(((Int.ofNat (n+2) : Rat) * (Int.ofNat (n+1) : Rat))⁻¹))
        ((D.b' n).toFun ((D.sigma (n+1)).toFun ((D.b (n+1)).toFun x))) := by
  change -L D n (A D n (L D (n+1) (lin (D.sigma (n+1)) (B D (n+1) x)))) = (-(((Int.ofNat (n+2) : ℚ) * (Int.ofNat (n+1) : ℚ))⁻¹)) •
    A D n (lin (D.sigma (n+1)) (B D (n+1) x))
  rw [lamInv_scalar D _ h, lamInv_scalar D _ h, map_smul, ← mul_smul,
    ← neg_smul, ← mul_inv, mul_comm (Int.ofNat (n+1) : ℚ)]

end OMA.Aux_mo_303779

namespace OMA.Aux_mo_303779
open OMA.S_mo_303779

def vec : QVec where
  Carrier := ℚ × ℚ
  zero := (0,0)
  add x y := (x.1+y.1, x.2+y.2)
  neg x := (-x.1,-x.2)
  smul r x := (r*x.1,r*x.2)
  add_assoc := by intros; apply Prod.ext <;> simp <;> ring
  add_comm := by intros; apply Prod.ext <;> simp <;> ring
  zero_add := by intros; apply Prod.ext <;> simp
  add_zero := by intros; apply Prod.ext <;> simp
  add_left_neg := by intros; apply Prod.ext <;> simp
  one_smul := by intros; apply Prod.ext <;> simp
  mul_smul := by intros; apply Prod.ext <;> simp <;> ring
  smul_add := by intros; apply Prod.ext <;> simp <;> ring
  add_smul := by intros; apply Prod.ext <;> simp <;> ring

def mat (a b c d : ℚ) : QHom vec vec where
  toFun x := (a*x.1 + b*x.2, c*x.1 + d*x.2)
  map_add := by intros; apply Prod.ext <;> simp [vec] <;> ring
  map_smul := by intros; apply Prod.ext <;> simp [vec] <;> ring

def bm : Nat → QHom vec vec
  | 1 => mat 1 0 0 0
  | _ => mat 0 0 0 0

def am : Nat → QHom vec vec
  | 0 => mat 1 0 0 0
  | _ => mat 0 0 0 0

def tm : Nat → QHom vec vec
  | 1 => mat (-1) 0 0 1
  | _ => mat 1 0 0 1

def nm : Nat → QHom vec vec
  | 1 => mat 0 0 0 2
  | _ => mat 2 0 0 2

def sigm : Nat → QHom vec vec
  | 1 => mat 1 0 0 0
  | _ => mat 0 0 0 0

def model : GenCyclicData where
  C _ := vec
  b := bm
  b' := am
  t := tm
  norm := nm
  lam _ := mat 2 0 0 2
  lamInv _ := mat (1/2) 0 0 (1/2)
  sigma := sigm
  b_sq := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [bm, mat, vec] 
  b'_sq := by
    intro n x
    cases n <;> apply Prod.ext <;> simp [am, mat, vec]
  one_sub_t_b' := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [qSub, tm, bm, am, mat, vec]
  b'_norm := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [bm, am, nm, mat, vec]
  one_sub_t_norm := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [qSub, tm, nm, mat, vec]
  norm_one_sub_t := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [qSub, tm, nm, mat, vec]
  lam_lamInv := by
    intro n x
    apply Prod.ext <;> simp [mat, vec]
  lamInv_lam := by
    intro n x
    apply Prod.ext <;> simp [mat, vec]
  norm_lamInv_comm := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [nm, mat, vec]
  one_sub_t_sigmaTilde := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [qSub, tm, nm, sigm, mat, vec]; ring
  sigmaTilde_one_sub_t := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [qSub, tm, nm, sigm, mat, vec]; ring

def algm : Nat → QHom vec vec
  | 1 => mat 0 0 1 0
  | _ => mat 0 0 0 0

def him : Nat → QHom vec vec
  | 1 => mat 1 0 (-1) 0
  | _ => mat 0 0 0 0

def splitModel : DifferentialSplitting model where
  bAlg := algm
  bHi := him
  b'Alg := am
  b'Hi _ := mat 0 0 0 0
  b_eq := by
    intro n x
    rcases n with _ | _ | n <;> apply Prod.ext <;>
      simp [model, bm, algm, him, mat, vec]
  b'_eq := by
    intro n x
    apply Prod.ext <;> simp [model, am, mat, vec]

def chainModel : TotCC model 2 := fun p _ _ =>
  match p with
  | 0 => (4,0)
  | 1 => (-2,0)
  | _ => (-1,0)

lemma model_cycle : deltaCC model 1 chainModel = totCCZero model 1 := by
  funext p q h
  have hp : p = 0 ∨ p = 1 := by omega
  rcases hp with rfl | rfl
  · have hq : q = 1 := by omega
    subst q
    change vec.add ((bm 1).toFun (4,0)) (qSub vec (-2,0) ((tm 1).toFun (-2,0))) = vec.zero
    apply Prod.ext <;> norm_num [vec, bm, tm, qSub, mat]
    · change (4 : ℚ) + (-2 + -2) = 0
      norm_num
    · change (0 : ℚ) + (0 + -0) = 0
      norm_num
  · have hq : q = 0 := by omega
    subst q
    change vec.add (vec.neg ((am 0).toFun (-2,0))) ((nm 0).toFun (-1,0)) = vec.zero
    apply Prod.ext <;> norm_num [vec, am, nm, mat]
    · change -(-2 : ℚ) + -2 = 0
      norm_num
    · change -(0 : ℚ) + 0 = 0
      norm_num

lemma model_no_boundary (x : vec.Carrier) (hx : x.1 ≠ 0) :
    ¬ IsCyclicBoundary model 0 x := by
  rintro ⟨u,v,h⟩
  apply hx
  have hh := congrArg Prod.fst h
  simpa [model, bm, tm, mat, oneSubT, qSub, vec] using hh

lemma witnesses :
    ∃ (D : GenCyclicData) (sp : DifferentialSplitting D) (xi : TotCC D 2),
      (∃ z : (D.C 2).Carrier, (sp.bHi 1).toFun z ≠ (D.C 1).zero) ∧
      deltaCC D 1 xi = totCCZero D 1 ∧
      ¬ IsCyclicBoundary D 0 (shiftCC D 0 xi 0 0 rfl) ∧
      explicitS D 0 (xi 0 2 rfl) = shiftCC D 0 xi 0 0 rfl ∧
      (∀ w : (D.C 1).Carrier,
        (sp.bAlg 1).toFun (xi 0 2 rfl) ≠ oneSubT D 1 w) ∧
      ¬ CyclicHomologous D 0 (rawS D 0 (xi 0 2 rfl)) (shiftCC D 0 xi 0 0 rfl) := by
  refine ⟨model, splitModel, chainModel, ?_, model_cycle, ?_, ?_, ?_, ?_⟩
  · refine ⟨(4,0), ?_⟩
    intro h
    have hh := congrArg Prod.fst h
    change ((him 1).toFun (4,0)).1 = vec.zero.1 at hh
    norm_num [him, vec, mat] at hh
    change (4 : ℚ) = 0 at hh
    norm_num at hh
  · apply model_no_boundary
    change (-1 : ℚ) ≠ 0
    norm_num
  · change vec.neg ((mat (1/2) 0 0 (1/2)).toFun
      ((am 0).toFun ((mat (1/2) 0 0 (1/2)).toFun ((sigm 1).toFun ((bm 1).toFun (4,0)))))) = (-1,0)
    apply Prod.ext <;> norm_num [vec, am, sigm, bm, mat]
    · change -(1 : ℚ) = -1
      rfl
    · change -(0 : ℚ) = 0
      norm_num
  · intro w h
    have hh := congrArg Prod.snd h
    change ((algm 1).toFun (4,0)).2 = (qSub vec w ((tm 1).toFun w)).2 at hh
    norm_num [vec, qSub, algm, tm, mat] at hh
    change (4 : ℚ) = w.2 + -w.2 at hh
    norm_num at hh
  · apply model_no_boundary
    change (qSub vec (vec.neg ((am 0).toFun ((sigm 1).toFun ((bm 1).toFun (4,0))))) (-1,0)).1 ≠ 0
    norm_num [vec, qSub, am, sigm, bm, mat]
    change -(4 : ℚ) + -(-1) ≠ 0
    norm_num

end OMA.Aux_mo_303779

open OMA.S_mo_303779 OMA.Aux_mo_303779 in
theorem OMA.solution : type_of% @OMA.S_mo_303779.main := by
  refine ⟨?_, ?_, agreement, specialization, ?_, witnesses⟩
  · intro D n
    exact ⟨delta_add D n, delta_smul D n, delta_sq D n, fun _ _ => rfl,
      fun _ _ => rfl, shift_chain D n⟩
  · intro D n
    refine ⟨?_, ?_, explicit_cycle D n, explicit_boundary D n⟩
    · intro x y
      exact (S D n).map_add x y
    · intro r x
      exact (S D n).map_smul r x
  · intro D sp n x
    simp only [explicitS, sigmaTilde, sp.b_eq, sp.b'_eq, QHom.map_add]

