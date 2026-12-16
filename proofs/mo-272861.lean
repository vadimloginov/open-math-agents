import OMAStatements.S_mo_272861
import Mathlib

-- Problem: mo-272861
-- Upstream: https://mathoverflow.net/questions/272861
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_272861
namespace OMA.Aux_mo_272861
theorem part0 : (∀ C : CartanPolarPair,
      (∀ k1 p1 k2 p2, InK C k1 → C.inP p1 → InK C k2 → C.inP p2 →
        C.G.mul k1 p1 = C.G.mul k2 p2 → k1 = k2 ∧ p1 = p2) ∧
      (∀ k, InNormK C k → InNormG C k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → (SameCosetTK C k1 k2 ↔ SameCosetT C k1 k2)) ∧
      (∀ n, InNormG C n → ∃ k p, InNormK C k ∧ C.inP p ∧ C.inT p ∧
        n = C.G.mul k p ∧ SameCosetT C n k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → InNormK C (C.G.mul k1 k2)) ∧
      (∀ n1 n2 k1 k2, InNormG C n1 → InNormG C n2 → InNormK C k1 → InNormK C k2 →
        SameCosetT C n1 k1 → SameCosetT C n2 k2 →
        SameCosetT C (C.G.mul n1 n2) (C.G.mul k1 k2))) := by
  intro C
  let : Group C.G.carrier := {
    mul := C.G.mul
    inv := C.G.inv
    one := C.G.one
    mul_assoc := C.G.mul_assoc
    one_mul := C.G.one_mul
    mul_one := C.G.mul_one
    inv_mul_cancel := C.G.inv_mul }
  let θ : C.G.carrier →* C.G.carrier := {
    toFun := C.theta
    map_mul' := C.theta_mul
    map_one' := by
      apply mul_left_cancel (a := C.theta C.G.one)
      rw [mul_one]
      exact (C.theta_mul _ _).symm.trans (congrArg C.theta (C.G.one_mul _)) }
  have invθ (x) : C.theta (C.G.inv x) = C.G.inv (C.theta x) := map_inv θ x
  have prod (a b) (ha : InNormG C a) (hb : InNormG C b) : InNormG C (a*b) := by
    intro t ht
    change C.inT (a*b*t*(a*b)⁻¹) ∧ C.inT ((a*b)⁻¹*t*(a*b))
    rw [mul_inv_rev]
    constructor
    · convert (ha _ (hb t ht).1).1 using 1
      change a*b*t*(b⁻¹*a⁻¹) = a*(b*t*b⁻¹)*a⁻¹
      simp only [mul_assoc]
    · convert (hb _ (ha t ht).2).2 using 1
      change b⁻¹*a⁻¹*t*(a*b) = b⁻¹*(a⁻¹*t*a)*b
      simp only [mul_assoc]
  have liftK (k) (h : InNormK C k) : InNormG C k :=
    C.normK_preserves_T k h.1 fun t ht he =>
      ⟨(h.2 t ⟨ht, he⟩).1.1, (h.2 t ⟨ht, he⟩).2.1⟩
  have down (k) (h : C.theta k = k) (hn : InNormG C k) : InNormK C k := by
    refine ⟨h, fun t ht => ⟨⟨(hn t ht.1).1, ?_⟩, ⟨(hn t ht.1).2, ?_⟩⟩⟩
    all_goals simp only [InK, C.theta_mul, invθ, h, show C.theta t = t from ht.2]
  have sq (k p) (hk : InK C k) (hp : C.inP p) :
      (C.theta (C.G.mul k p))⁻¹ * C.G.mul k p = p*p := by
    rw [C.theta_mul, hk, C.inP_theta p hp]
    change (k*p⁻¹)⁻¹*(k*p) = p*p
    group
  refine ⟨?_, liftK, ?_, ?_, ?_, ?_⟩
  · intro a p b q ha hp hb hq e
    have u := sq a p ha hp
    rw [e, sq b q hb hq] at u
    obtain rfl := C.inP_sq_inj _ _ hp hq u.symm
    exact ⟨mul_right_cancel e, rfl⟩
  · intro a b ha hb
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    unfold InK
    rw [C.theta_mul, invθ, ha.1, hb.1]
  · intro n hn
    obtain ⟨k,p,hk,hp,e⟩ := C.polar_exists n
    have ht : InNormG C (C.theta n) := by
      intro t h
      have u := hn _ (C.inT_theta t h)
      simpa only [C.theta_mul, invθ, C.theta_invol] using
        And.intro (C.inT_theta _ u.1) (C.inT_theta _ u.2)
    have hi : InNormG C (C.theta n)⁻¹ := by
      intro t h
      change C.inT ((C.theta n)⁻¹*t*((C.theta n)⁻¹)⁻¹) ∧
        C.inT (((C.theta n)⁻¹)⁻¹*t*(C.theta n)⁻¹)
      rw [inv_inv]
      exact (ht t h).symm
    have u := prod _ _ hi hn
    rw [e, sq k p hk hp] at u
    have pt := C.pos_norm_in_T p hp u
    have pi := C.inT_inv _ pt
    have v : InNormG C (C.G.inv p) := fun t h =>
      ⟨C.inT_mul _ _ (C.inT_mul _ _ pi h) (C.inT_inv _ pi),
       C.inT_mul _ _ (C.inT_mul _ _ (C.inT_inv _ pi) h) pi⟩
    refine ⟨k,p,down k hk ?_,hp,pt,e,?_⟩
    · have z := prod _ _ hn v
      rwa [show n * C.G.inv p = k by rw [e]; exact mul_inv_cancel_right k p] at z
    · rw [e]
      change C.inT ((k*p)⁻¹*k)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact pi
  · intro a b ha hb
    apply down _ _ (prod _ _ (liftK _ ha) (liftK _ hb))
    change C.theta (C.G.mul a b) = C.G.mul a b
    rw [C.theta_mul, ha.1, hb.1]
  · intro a b x y _ hb _ _ hx hy
    change C.inT ((a*b)⁻¹*(x*y))
    rw [show (a*b)⁻¹*(x*y) = (b⁻¹*(a⁻¹*x)*b)*(b⁻¹*y) by group]
    exact C.inT_mul _ _ (hb _ hx).2 hy

lemma constSum (A : GradedQAlg) (d n : Nat) (x : A.deg d) :
    finSumQ (A := A) (d := d) (fun _ : Fin n => x) = A.smul d n x := by
  induction n with
  | zero => simp [finSumQ, A.zero_smul]
  | succ n ih => rw [finSumQ, ih, Nat.cast_succ, A.add_smul, A.one_smul]

theorem part1 : (∀ D : CompactTransferData,
      (∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2) ∧
      (∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y) ∧
      (∀ R : ReductiveRetraction D,
        (∀ d x1 x2, R.rhoG.toFun d x1 = R.rhoG.toFun d x2 → x1 = x2) ∧
        (∀ d (y : R.HBT.deg d), (∃ x, R.rhoG.toFun d x = y) ↔ IsWInvariant R.actG y))) := by
  intro D
  have cancel (A : GradedQAlg) (d) (x : A.deg d) :
      A.smul d (D.WK.card : Rat)⁻¹ (A.smul d D.WK.card x) = x := by
    rw [← A.smul_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr D.WK.card_pos.ne'), A.one_smul]
  have inj (d) : Function.Injective (D.rhoK.toFun d) := by
    intro x y e
    have u := congrArg (D.tau d) e
    rw [D.tau_rho, D.tau_rho] at u
    exact (cancel _ d x).symm.trans ((congrArg (D.HBK.smul d (D.WK.card : Rat)⁻¹) u).trans
      (cancel _ d y))
  have im (d) (y : D.HBTK.deg d) :
      (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y := by
    constructor
    · rintro ⟨x,rfl⟩
      exact D.rho_inv d x
    · intro h
      refine ⟨D.HBK.smul d (D.WK.card : Rat)⁻¹ (D.tau d y), ?_⟩
      rw [D.rhoK.map_smul, D.rho_tau, funext h, constSum, cancel]
  refine ⟨fun d _ _ e => inj d e, im, fun R => ?_⟩
  have it (d) : Function.Injective (R.alphaT.toFun d) :=
    Function.LeftInverse.injective (R.alphaT_left d)
  constructor
  · intro d x y e
    apply Function.LeftInverse.injective (R.alphaG_left d)
    apply inj d
    rw [← R.comm_sq, ← R.comm_sq, e]
  · intro d y
    constructor
    · rintro ⟨x,rfl⟩ w
      apply it d
      rw [← R.isoW_right w, R.alphaT_equiv, R.comm_sq]
      exact D.rho_inv _ _ _
    · intro h
      have u : IsWInvariant D.actK (R.alphaT.toFun d y) := by
        intro w
        rw [← R.alphaT_equiv, h]
      obtain ⟨x,hx⟩ := (im d _).mpr u
      refine ⟨R.alphaGInv.toFun d x, it d ?_⟩
      rw [R.comm_sq, R.alphaG_right, hx]

lemma extM {a b : Monom2} (s : a.swap = b.swap) (x : a.d1 = b.d1)
    (y : a.d2 = b.d2) : a = b := by
  cases a
  cases b
  simp_all

abbrev mg : GroupData where
  carrier := Monom2
  one := monom2One
  mul := monom2Mul
  inv := monom2Inv
  mul_assoc := by
    intro a b c
    apply extM <;> cases ha : a.swap <;> cases hb : b.swap <;>
      simp [monom2Mul, ha, hb, mul_assoc]
  one_mul := by intro a; apply extM <;> simp [monom2Mul, monom2One]
  mul_one := by intro a; apply extM <;> simp [monom2Mul, monom2One]
  inv_mul := by
    intro a
    apply extM <;> cases h : a.swap <;>
      simp [monom2Mul, monom2Inv, monom2One, h, a.d1_ne, a.d2_ne]
  mul_inv := by
    intro a
    apply extM <;> cases h : a.swap <;>
      simp [monom2Mul, monom2Inv, monom2One, h, a.d1_ne, a.d2_ne]

lemma signInv (x : ℚ) (h : x ≠ 0) : (x / |x|)⁻¹ = x / |x| := by
  rcases lt_or_gt_of_ne h with u | u
  · rw [abs_of_neg u, div_neg, div_self h, inv_neg, inv_one]
  · rw [abs_of_pos u, div_self h, inv_one]

abbrev pairM : CartanPolarPair where
  G := mg
  theta := monom2Theta
  theta_mul := by
    intro (a : Monom2) (b : Monom2)
    change monom2Theta (monom2Mul a b) = monom2Mul _ _
    apply extM <;> cases h : a.swap <;> simp [monom2Theta, monom2Mul, h, mul_comm]
  theta_invol := by intro a; apply extM <;> simp [monom2Theta]
  inP := fun (p : Monom2) => p.swap = false ∧ 0 < p.d1 ∧ 0 < p.d2
  inP_one := by exact ⟨rfl, one_pos, one_pos⟩
  inP_theta := by
    intro (p : Monom2) hp
    change monom2Theta p = monom2Inv p
    apply extM <;> simp [monom2Theta, monom2Inv, hp.1]
  inP_sq_inj := by
    intro (p : Monom2) (q : Monom2) hp hq e
    change monom2Mul p p = monom2Mul q q at e
    have x := congrArg Monom2.d1 e
    have y := congrArg Monom2.d2 e
    simp [monom2Mul, hp.1, hq.1] at x y
    exact extM (hp.1.trans hq.1.symm)
      (mul_self_inj_of_nonneg hp.2.1.le hq.2.1.le |>.mp x)
      (mul_self_inj_of_nonneg hp.2.2.le hq.2.2.le |>.mp y)
  polar_exists := by
    intro (a : Monom2)
    have x := abs_pos.mpr a.d1_ne
    have y := abs_pos.mpr a.d2_ne
    let k : Monom2 := ⟨a.swap, a.d1 / |a.d1|, a.d2 / |a.d2|,
      div_ne_zero a.d1_ne x.ne', div_ne_zero a.d2_ne y.ne'⟩
    have hk : monom2Theta k = k := extM rfl (signInv _ a.d1_ne) (signInv _ a.d2_ne)
    cases h : a.swap
    · refine ⟨k, (⟨false,_,_,x.ne',y.ne'⟩ : Monom2), hk, ⟨rfl,x,y⟩, ?_⟩
      apply extM <;> simp [k, monom2Mul, h, x.ne', y.ne']
    · refine ⟨k, (⟨false,_,_,y.ne',x.ne'⟩ : Monom2), hk, ⟨rfl,y,x⟩, ?_⟩
      apply extM <;> simp [k, monom2Mul, h, x.ne', y.ne']
  inT := fun (a : Monom2) => a.swap = false
  inT_one := rfl
  inT_mul := by intro a b ha hb; simp [monom2Mul, ha, hb]
  inT_inv := fun _ h => h
  inT_theta := fun _ h => h
  normK_preserves_T := by
    intro (k : Monom2) _ _ t ht
    simp [monom2Mul, monom2Inv, ht]
  pos_norm_in_T := fun _ h _ => h.1

lemma swapK : InNormK pairM monom2Swap := by
  have hs : monom2Theta monom2Swap = monom2Swap := by
    apply extM <;> simp [monom2Theta, monom2Swap]
  refine ⟨hs, ?_⟩
  intro (t : Monom2) ht
  have h : t.swap = false := ht.1
  have g : monom2Theta t = t := ht.2
  have i : monom2Inv monom2Swap = monom2Swap := by
    apply extM <;> simp [monom2Inv, monom2Swap]
  have z : InTK pairM (monom2Mul (monom2Mul monom2Swap t) monom2Swap) := by
    constructor
    · change (monom2Mul (monom2Mul monom2Swap t) monom2Swap).swap = false
      simp [monom2Mul, monom2Swap, h]
    · unfold InK
      change pairM.theta (pairM.G.mul (pairM.G.mul monom2Swap t) monom2Swap) = _
      rw [pairM.theta_mul, pairM.theta_mul, show pairM.theta monom2Swap = monom2Swap from hs,
        show pairM.theta t = t from g]
  change InTK pairM (monom2Mul (monom2Mul monom2Swap t) (monom2Inv monom2Swap)) ∧
    InTK pairM (monom2Mul (monom2Mul (monom2Inv monom2Swap) t) monom2Swap)
  rw [i]
  exact ⟨z,z⟩

lemma sumRat {n} (f : Fin n → ℚ) : finSumRat f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumRat]
  | succ n ih => rw [finSumRat, ih, Fin.sum_univ_castSucc]; rfl

def symmP {d} (f : HomogPoly2 d) := ∀ i j : Fin (d+1), i.val + j.val = d → f i = f j

lemma symProd {a b} {f : HomogPoly2 a} {g : HomogPoly2 b}
    (hf : symmP f) (hg : symmP g) : symmP (poly2Mul f g) := by
  intro i j h
  unfold poly2Mul
  rw [sumRat, sumRat]
  apply Fintype.sum_equiv Fin.revPerm
  intro k
  have hk : k.val + (Fin.revPerm k).val = a := by
    change k.val + (a + 1 - (k.val + 1)) = a
    omega
  split <;> split
  · exact congrArg₂ (· * ·) (hf _ _ hk) (hg _ _ (by simp only; omega))
  · omega
  · omega
  · rfl

lemma symMon (a b) : symmP (poly2ChernMonom a b) := by
  induction b with
  | zero =>
    rw [poly2ChernMonom]
    induction a with
    | zero => intro i j _; rfl
    | succ a ih =>
      rw [poly2C1Pow]
      exact symProd ih (by intro i j _; rfl)
  | succ b ih =>
    rw [poly2ChernMonom]
    apply symProd ih
    intro i j h
    simp only [poly2C2]
    split <;> split <;> first | rfl | omega

lemma symSplit (d) (p : ChernPoly2 d) : symmP (chernSplit d p) := by
  intro i j h
  unfold chernSplit
  congr 1
  funext k
  unfold chernBasisInPoly2
  exact congrArg (p k * ·) (symMon _ _ _ _ (by simp only; omega))

lemma c1zero (a) : poly2C1Pow a 0 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [poly2C1Pow, poly2Mul, sumRat, Finset.sum_eq_single (0 : Fin (a+1))]
    · simp [ih, poly2C1]
    · intro i _ hi
      have u : ¬ i.val ≤ 0 := fun l => hi (Fin.ext (Nat.eq_zero_of_le_zero l))
      simp [u]
    · simp

lemma low (a b) (i : Fin (a+2*b+1)) (h : i.val ≤ b) :
    poly2ChernMonom a b i = if i.val = b then 1 else 0 := by
  induction b with
  | zero =>
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    simpa [poly2ChernMonom] using c1zero a
  | succ b ih =>
    rw [poly2ChernMonom, poly2MulC2, poly2Mul, sumRat]
    let k : Fin (a+2*b+1) := ⟨i.val-1, by omega⟩
    erw [Finset.sum_eq_single k]
    · by_cases hi : i.val = 0
      · simp [hi, poly2C2]
      · have hk : k.val = i.val-1 := rfl
        rw [dif_pos (by omega), ih k (by omega)]
        simp only [poly2C2, if_pos (show i.val - k.val = 1 by omega), mul_one]
        split <;> split <;> first | rfl | omega
    · intro j _ hj
      have ne : i.val - j.val ≠ 1 := by intro e; apply hj; apply Fin.ext; change j.val = i.val-1; omega
      split <;> simp [poly2C2, ne]
    · simp

def idx {d} (i : Fin (d/2+1)) : Fin (d+1) := ⟨i.val, by omega⟩

def truncL (d) : ChernPoly2 d →ₗ[ℚ] ChernPoly2 d where
  toFun p i := chernSplit d p (idx i)
  map_add' := by
    intro x y
    funext i
    simp [chernSplit, sumRat, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    funext i
    simp [chernSplit, sumRat, Finset.mul_sum, mul_assoc]

lemma injL (d) : Function.Injective (truncL d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : chernSplit d p (idx i) = 0 := congrFun hp i
    rw [chernSplit, sumRat, Finset.sum_eq_single i] at e
    · have h : chernBasisInPoly2 d i (idx i) = 1 := by
        unfold chernBasisInPoly2
        rw [low _ _ _ (le_refl _)]; simp [idx]
      rw [h, mul_one] at e
      exact e
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with l|l
      · rw [ih j l]; exact zero_mul _
      · unfold chernBasisInPoly2
        rw [low _ _ _ (show i.val ≤ j.val from l.le)]
        simp [idx, show i.val ≠ j.val from fun e => l.ne (Fin.ext e)]
    · simp

lemma symIff {d} (f : HomogPoly2 d) : symmP f ↔ poly2Swap f = f := by
  constructor
  · intro h
    funext i
    exact h _ _ (by simp only; omega)
  · intro h i j e
    have u := congrFun h j
    unfold poly2Swap at u
    rwa [show (⟨d - j.val, by omega⟩ : Fin (d+1)) = i by apply Fin.ext; simp; omega] at u

lemma onto {d} (f : HomogPoly2 d) (hf : symmP f) : ∃ p, chernSplit d p = f := by
  obtain ⟨p,hp⟩ := LinearMap.injective_iff_surjective.mp (injL d)
    (fun i => f (idx i))
  have small (i : Fin (d+1)) (h : i.val ≤ d/2) : chernSplit d p i = f i :=
    congrFun hp ⟨i.val, by omega⟩
  refine ⟨p, ?_⟩
  funext i
  by_cases h : i.val ≤ d/2
  · exact small i h
  let j : Fin (d+1) := ⟨d-i.val, by omega⟩
  have e : i.val + j.val = d := by unfold j; simp; omega
  rw [symSplit d p i j e, small j (by omega), hf i j e]

def sy (d) : Submodule ℚ (HomogPoly2 d) where
  carrier := {f | symmP f}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy i j e
    exact congrArg₂ (· + ·) (hx i j e) (hy i j e)
  smul_mem' := by
    intro r x hx i j e
    exact congrArg (r * ·) (hx i j e)

def algebraOf (V : ℕ → Type) [∀ d, AddCommGroup (V d)] [∀ d, Module ℚ (V d)]
    (u : V 0) (m : ∀ {i j}, V i → V j → V (i+j)) : GradedQAlg where
  deg := V
  zero _ := 0
  add _ := (· + ·)
  neg _ := (-·)
  smul _ := (· • ·)
  one := u
  mul := m
  add_comm _ := add_comm
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_neg_cancel _ := add_neg_cancel
  smul_add _ := smul_add
  add_smul _ := add_smul
  smul_mul _ := mul_smul
  one_smul _ := one_smul ℚ
  zero_smul _ := zero_smul ℚ

abbrev bigA := algebraOf HomogPoly2 (fun _ => 1) poly2Mul
abbrev smallA := algebraOf (fun d => ↥(sy d)) ⟨fun _ => 1, fun _ _ _ => rfl⟩
  (fun x y => ⟨poly2Mul x.val y.val, symProd x.property y.property⟩)

abbrev twoW : FinGrp where
  card := 2
  card_pos := by decide
  one := 0
  mul := (· + ·)
  inv := (-·)
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel

lemma swapTwice {d} (x : HomogPoly2 d) : poly2Swap (poly2Swap x) = x := by
  funext i
  unfold poly2Swap
  congr 1
  apply Fin.ext
  simp
  omega

abbrev actionW : GradedWAction twoW bigA where
  act _ w x := if w = 0 then x else poly2Swap x
  act_one := by intro d x; exact if_pos rfl
  act_mul := by
    intro d (w : Fin 2) (v : Fin 2) (x : HomogPoly2 d)
    fin_cases w <;> fin_cases v <;> first | rfl | exact (swapTwice x).symm
  act_add := by intro d w x y; by_cases h : w = 0 <;> (simp only [h, ↓reduceIte]; try rfl)
  act_smul := by intro d w r x; by_cases h : w = 0 <;> (simp only [h, ↓reduceIte]; try rfl)
  act_zero := by intro d w; by_cases h : w = 0 <;> (simp only [h, ↓reduceIte]; try rfl)

abbrev restriction : GradedQAlgHom smallA bigA where
  toFun _ x := x.val
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_one := rfl
  map_mul _ _ := rfl

def traceP (d) (x : HomogPoly2 d) : sy d := by
  refine ⟨x + poly2Swap x, (symIff _).mpr ?_⟩
  change poly2Swap x + poly2Swap (poly2Swap x) = _
  rw [swapTwice, add_comm]

abbrev dataW : CompactTransferData where
  WK := twoW
  HBK := smallA
  HBTK := bigA
  actK := actionW
  rhoK := restriction
  tau := traceP
  tau_smul := by
    intro d r (x : HomogPoly2 d)
    apply Subtype.ext
    change r • x + r • poly2Swap x = r • (x + poly2Swap x)
    rw [smul_add]
  tau_rho := by
    intro d (x : sy d)
    apply Subtype.ext
    change x.val + poly2Swap x.val = ((2 : ℕ) : ℚ) • x.val
    rw [(symIff _).mp x.property, Nat.cast_ofNat, two_smul]
  rho_tau := by
    intro d (x : HomogPoly2 d)
    change x + poly2Swap x = (0 + x) + poly2Swap x
    rw [zero_add]
  rho_inv := by
    intro d (x : sy d) w
    change (if w = 0 then x.val else poly2Swap x.val) = x.val
    rw [(symIff _).mp x.property, ite_self]

def idAlg (A : GradedQAlg) : GradedQAlgHom A A where
  toFun _ x := x
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_one := rfl
  map_mul _ _ := rfl

def retr : ReductiveRetraction dataW where
  WG := twoW
  HBG := smallA
  HBT := bigA
  actG := actionW
  rhoG := restriction
  isoW := id
  isoWInv := id
  isoW_left _ := rfl
  isoW_right _ := rfl
  alphaG := idAlg _
  alphaGInv := idAlg _
  alphaG_left _ _ := rfl
  alphaG_right _ _ := rfl
  alphaT := idAlg _
  alphaTInv := idAlg _
  alphaT_left _ _ := rfl
  alphaT_right _ _ := rfl
  comm_sq _ _ := rfl
  alphaT_equiv _ _ _ := rfl

theorem part2 : ((∃ C : CartanPolarPair,
        C.G.carrier = Monom2 ∧
        ∃ h : C.G.carrier = Monom2,
          (∀ a, h ▸ C.theta (h.symm ▸ a) = monom2Theta a) ∧
          (∀ a b, h ▸ C.G.mul (h.symm ▸ a) (h.symm ▸ b) = monom2Mul a b) ∧
          (∀ a, h ▸ C.G.inv (h.symm ▸ a) = monom2Inv a) ∧
          (h ▸ C.G.one = monom2One) ∧
          InNormK C (h.symm ▸ monom2Swap) ∧
          ¬ C.inT (h.symm ▸ monom2Swap)) ∧
     (∀ d : Nat,
        (∀ p1 p2 : ChernPoly2 d, chernSplit d p1 = chernSplit d p2 → p1 = p2) ∧
        (∀ f : HomogPoly2 d, (∃ p : ChernPoly2 d, chernSplit d p = f) ↔ poly2Swap f = f)) ∧
     (∃ (D : CompactTransferData) (R : ReductiveRetraction D),
        D.WK.card = 2 ∧ R.WG.card = 2 ∧ R.HBT.deg = HomogPoly2)) := by
  refine ⟨⟨pairM,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,rfl,swapK,?_⟩,
    fun d => ⟨?_,?_⟩, ⟨dataW,retr,rfl,rfl,rfl⟩⟩
  · exact Bool.noConfusion
  · intro p q e
    apply injL d
    funext i
    exact congrFun e (idx i)
  · intro f
    rw [← symIff]
    constructor
    · rintro ⟨p,rfl⟩
      exact symSplit d p
    · exact onto f

end OMA.Aux_mo_272861

open OMA.Aux_mo_272861

theorem OMA.solution : type_of% @OMA.S_mo_272861.main := by
  exact ⟨part0, part1, part2⟩
