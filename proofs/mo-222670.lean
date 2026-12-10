import OMAStatements.S_mo_222670
import Mathlib

-- Problem: mo-222670
-- Upstream: https://mathoverflow.net/questions/222670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_222670
open OMA.S_mo_222670
open scoped BigOperators

abbrev V (g : ℕ) := Fin g → ZMod 2

def dot {g : ℕ} (a b : V g) : ZMod 2 := ∑ i, a i * b i

theorem dot_comm {g : ℕ} (a b : V g) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_add_left {g : ℕ} (a b c : V g) : dot (a+b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {g : ℕ} (a b c : V g) : dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_zero_left {g : ℕ} (a : V g) : dot 0 a = 0 := by simp [dot]
theorem dot_zero_right {g : ℕ} (a : V g) : dot a 0 = 0 := by simp [dot]

theorem dot_single {g : ℕ} (a : V g) (i : Fin g) : dot a (Pi.single i 1) = a i := by
  classical
  simp [dot, Pi.single_apply, mul_ite, Finset.sum_ite_eq']

theorem zz (a : ZMod 2) : a+a=0 := by
  fin_cases a <;> decide

theorem vv {g : ℕ} (a : V g) : a+a=0 := by
  ext i
  exact zz _

theorem ssZ (a b : ZMod 2) : signZ (a+b) = signZ a * signZ b := by
  fin_cases a <;> fin_cases b <;> decide

theorem ssQ (a b : ZMod 2) : signQ (a+b) = signQ a * signQ b := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> norm_num [signQ, zz]
  decide

theorem sqZ (a : ZMod 2) : signZ a * signZ a = 1 := by
  fin_cases a <;> decide
theorem sqQ (a : ZMod 2) : signQ a * signQ a = 1 := by
  rw [← ssQ, zz]
  rfl

theorem sZzero : signZ 0 = 1 := rfl
theorem sQzero : signQ 0 = 1 := rfl
theorem sZone : signZ 1 = -1 := rfl
theorem sQone : signQ 1 = -1 := rfl

theorem weil_dot {g : ℕ} (a b c d : V g) :
    weilPairing g (a,b) (c,d) = dot a d + dot b c := by
  simp [weilPairing, dot, Finset.sum_add_distrib]

theorem qzero {g : ℕ} (q : ThetaChar g) : q.val 0 = 0 := by
  have h := q.property 0 0
  simp [weilPairing, zz] at h
  exact h

theorem linear_coords {g : ℕ} (f : V g → ZMod 2)
    (h0 : f 0 = 0) (ha : ∀ a b, f (a+b) = f a + f b) (x : V g) :
    f x = dot (fun i => f (Pi.single i 1)) x := by
  classical
  have hx : x = ∑ i : Fin g, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hf : ∀ s : Finset (Fin g), f (∑ i ∈ s, Pi.single i (x i)) =
      ∑ i ∈ s, f (Pi.single i (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih => simp [Finset.sum_insert hi, ha, ih]
  conv_lhs => rw [hx, hf]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  have ht : x i = 0 ∨ x i = 1 := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h _
  rcases ht with hz | ho
  · simp [hz, h0]
  · simp [ho]

theorem qformula {g : ℕ} (q : ThetaChar g) (a b : V g) :
    q.val (a,b) = dot a b + dot (thetaVec g q).1 b + dot (thetaVec g q).2 a := by
  have ha : ∀ c d : V g, q.val (c+d,0) = q.val (c,0) + q.val (d,0) := by
    intro c d
    have h := q.property (c,0) (d,0)
    simpa [weil_dot, dot_zero_left, dot_zero_right] using h
  have hb : ∀ c d : V g, q.val (0,c+d) = q.val (0,c) + q.val (0,d) := by
    intro c d
    have h := q.property (0,c) (0,d)
    simpa [weil_dot, dot_zero_left, dot_zero_right] using h
  have h1 := linear_coords (fun c => q.val (c,0)) (qzero q) ha a
  have h2 := linear_coords (fun c => q.val (0,c)) (qzero q) hb b
  have h := q.property (a,0) (0,b)
  simp only [Prod.mk_add_mk, add_zero, zero_add, weil_dot, dot_zero_left] at h
  rw [h, h1, h2]
  simp [thetaVec]
  ring

def mkTheta {g : ℕ} (v : SymplecticSpace g) : ThetaChar g :=
  ⟨fun x => dot x.1 x.2 + dot v.1 x.2 + dot v.2 x.1, by
    intro x y
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp only [Prod.fst_add, Prod.snd_add, dot_add_left, dot_add_right, weil_dot]
    rw [dot_comm c b]
    ring⟩

theorem vec_mk {g : ℕ} (v : SymplecticSpace g) : thetaVec g (mkTheta v) = v := by
  apply Prod.ext <;> funext i <;>
    simp [thetaVec, mkTheta, dot_single, dot_zero_right]

theorem mk_vec {g : ℕ} (q : ThetaChar g) : mkTheta (thetaVec g q) = q := by
  apply Subtype.ext
  funext x
  exact (qformula q x.1 x.2).symm

def thetaEquiv (g : ℕ) : ThetaChar g ≃ SymplecticSpace g :=
  ⟨thetaVec g, mkTheta, mk_vec, vec_mk⟩

theorem vec_translate {g : ℕ} (v : SymplecticSpace g) (q : ThetaChar g) :
    thetaVec g (thetaTranslate g v q) = v + thetaVec g q := by
  rcases v with ⟨a,b⟩
  apply Prod.ext <;> funext i <;>
    simp [thetaVec, thetaTranslate, weil_dot, dot_single, dot_zero_right, add_comm]

theorem torsor {g : ℕ} (q₁ q₂ : ThetaChar g) :
    ∃! v : SymplecticSpace g, thetaTranslate g v q₁ = q₂ := by
  let a := thetaVec g q₁
  let b := thetaVec g q₂
  refine ⟨b-a, ?_, ?_⟩
  · apply (thetaEquiv g).injective
    change thetaVec g (thetaTranslate g (b-a) q₁) = b
    rw [vec_translate]
    change b-a+a=b
    abel
  · intro v h
    have hv := congrArg (thetaVec g) h
    rw [vec_translate] at hv
    change v+a=b at hv
    rw [← hv]
    abel

end OMA.Aux_mo_222670

namespace OMA.Aux_mo_222670
open OMA.S_mo_222670

theorem cardV (g : ℕ) : Fintype.card (V g) = 2 ^ g := by
  simp [ZMod.card]

theorem sumZ {g : ℕ} (a : V g) :
    ∑ b : V g, signZ (dot a b) = if a = 0 then (2 : ℤ)^g else 0 := by
  classical
  split_ifs with h
  · subst a
    simp [dot_zero_left, sZzero]
  · have hi : ∃ i, a i ≠ 0 := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hi
    have ha : a i = 1 := by
      have hh : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact (hh _).resolve_left hi
    have ht : (∑ b : V g, signZ (dot a (b + Pi.single i 1))) =
        ∑ b : V g, signZ (dot a b) :=
      Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : V g)) (fun b : V g => signZ (dot a b))
    simp only [dot_add_right, dot_single, ha, ssZ, sZone, mul_neg, mul_one,
      Finset.sum_neg_distrib] at ht
    omega

theorem castSign (z : ZMod 2) : (signZ z : ℚ) = signQ z := by
  unfold signZ signQ
  split <;> norm_num

theorem sumQ {g : ℕ} (a : V g) :
    ∑ b : V g, signQ (dot a b) = if a = 0 then (2 : ℚ)^g else 0 := by
  classical
  have h := congrArg (fun z : ℤ => (z : ℚ)) (sumZ a)
  push_cast at h
  simpa only [castSign] using h

theorem gauss {g : ℕ} (q : ThetaChar g) :
    thetaSum g q = signZ (dot (thetaVec g q).1 (thetaVec g q).2) * (2 : ℤ)^g := by
  classical
  let a := (thetaVec g q).1
  let b := (thetaVec g q).2
  unfold thetaSum
  rw [Fintype.sum_prod_type]
  simp only [qformula]
  change (∑ x : V g, ∑ y : V g, signZ (dot x y + dot a y + dot b x)) = _
  simp_rw [← dot_add_left, ssZ, ← Finset.sum_mul, sumZ]
  have h (x : V g) : x + a = 0 ↔ x = a := by
    constructor
    · intro hx
      have hh := congrArg (fun z => z+a) hx
      simpa [add_assoc, vv] using hh
    · rintro rfl
      exact vv _
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq']
  rw [dot_comm b a, mul_comm]
  simp [a,b]

theorem even_iff {g : ℕ} (q : ThetaChar g) :
    IsEvenTheta g q ↔ dot (thetaVec g q).1 (thetaVec g q).2 = 0 := by
  unfold IsEvenTheta
  rw [gauss]
  have hp : (0 : ℤ) < 2^g := by positivity
  by_cases h : dot (thetaVec g q).1 (thetaVec g q).2 = 0
  · simp [signZ, h]
  · simp [signZ, h]
    all_goals omega

theorem odd_iff {g : ℕ} (q : ThetaChar g) :
    IsOddTheta g q ↔ dot (thetaVec g q).1 (thetaVec g q).2 ≠ 0 := by
  unfold IsOddTheta
  rw [gauss]
  have hp : (0 : ℤ) < 2^g := by positivity
  by_cases h : dot (thetaVec g q).1 (thetaVec g q).2 = 0
  · simp [signZ, h]
    all_goals omega
  · simp [signZ, h]

theorem counts (g : ℕ) :
    ∃ (eEven : Fintype { q : ThetaChar g // IsEvenTheta g q })
      (eOdd : Fintype { q : ThetaChar g // IsOddTheta g q }),
        2 * @Fintype.card _ eEven = 2 ^ g * (2 ^ g + 1) ∧
        2 * @Fintype.card _ eOdd = 2 ^ g * (2 ^ g - 1) := by
  classical
  let : Fintype (ThetaChar g) := Fintype.ofEquiv _ (thetaEquiv g).symm
  let E : ThetaChar g → Prop := IsEvenTheta g
  let O : ThetaChar g → Prop := IsOddTheta g
  let : Fintype {q // E q} := Subtype.fintype E
  let : Fintype {q // O q} := Subtype.fintype O
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hc : Fintype.card (ThetaChar g) = (2^g)^2 := by
    rw [Fintype.card_congr (thetaEquiv g), Fintype.card_prod, cardV, sq]
  have hnot (q : ThetaChar g) : O q ↔ ¬ E q := by
    exact (odd_iff q).trans (not_congr (even_iff q)).symm
  have htotal : Fintype.card {q // E q} + Fintype.card {q // O q} = (2^g)^2 := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← hc]
    simpa only [hnot, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) E)
  have hs : ∑ q : ThetaChar g, signZ (dot (thetaVec g q).1 (thetaVec g q).2) = (2 : ℤ)^g := by
    calc
      _ = ∑ v : SymplecticSpace g, signZ (dot v.1 v.2) :=
        Fintype.sum_equiv (thetaEquiv g) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [sumZ]
        simp
  have hd : (Fintype.card {q // E q} : ℤ) - Fintype.card {q // O q} = (2 : ℤ)^g := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [← hs]
    simp only [signZ, ← even_iff]
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hnot]
    by_cases he : E q <;> simp [E] at he <;> simp [E, he]
  have hp : 1 ≤ (2 : ℕ)^g := Nat.one_le_pow g 2 (by decide)
  have h1 : 2^g * (2^g + 1) = (2^g)^2 + (2^g) := by ring
  have h2 : 2^g * (2^g - 1) = (2^g)^2 - (2^g) := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
  change 2 * Fintype.card {q // E q} = _ ∧ 2 * Fintype.card {q // O q} = _
  have hd' : (Fintype.card {q // E q} : ℤ) - Fintype.card {q // O q} = ((2 : ℕ)^g : ℤ) := by exact_mod_cast hd
  constructor <;> omega

end OMA.Aux_mo_222670

namespace OMA.Aux_mo_222670
open OMA.S_mo_222670

theorem op_apply {g : ℕ} (c : ZMod 2) (a b x y : V g) :
    schrodingerOp g (c,a,b) x y = if y = x+a then signQ (c+dot b y) else 0 := rfl

theorem op_mul {g : ℕ} (c d : ZMod 2) (a b e f : V g) :
    schrodingerOp g (c,a,b) * schrodingerOp g (d,e,f) =
      schrodingerOp g (c+d+dot b e,a+e,b+f) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, op_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [← add_assoc]
  split_ifs with h
  · rw [← ssQ, dot_add_left, h, dot_add_right b (x+a) e]
    ring_nf
    rw [show (2 : ZMod 2) = 0 by decide]
    ring
  · ring

theorem rep {g : ℕ} (h₁ h₂ : HeisElem g) :
    schrodingerOp g h₁ * schrodingerOp g h₂ = schrodingerOp g (heisMul g h₁ h₂) := by
  rcases h₁ with ⟨c,a,b⟩
  rcases h₂ with ⟨d,e,f⟩
  exact op_mul c d a b e f

theorem op_scale {g : ℕ} (c : ZMod 2) (a b : V g) :
    schrodingerOp g (c,a,b) = signQ c • schrodingerOp g (0,a,b) := by
  ext x y
  simp only [op_apply, Matrix.smul_apply, smul_eq_mul, zero_add, ssQ]
  split_ifs <;> ring

theorem eigen {g : ℕ} (q : ThetaChar g) (h : HeisElem g) :
    schrodingerOp g h * thetaOp g q =
      signQ (weilPairing g (h.2.1,h.2.2) (thetaVec g q)) •
        (thetaOp g q * schrodingerOp g h) := by
  rcases h with ⟨c,a,b⟩
  let e := (thetaVec g q).1
  let f := (thetaVec g q).2
  change schrodingerOp g (c,a,b) * schrodingerOp g (0,e,f) =
    signQ (weilPairing g (a,b) (e,f)) •
      (schrodingerOp g (0,e,f) * schrodingerOp g (c,a,b))
  rw [op_mul, op_mul, weil_dot, add_zero, zero_add,
    op_scale (c + dot b e), op_scale (c + dot f a), smul_smul,
    add_comm e a, add_comm f b, ← ssQ]
  congr 2
  rw [dot_comm a f]
  calc
    c + dot b e = c + dot b e + 0 := by ring
    _ = dot f a + dot b e + (c + dot f a) := by
      rw [← zz (dot f a)]
      ring

theorem equivariance {g : ℕ} (v : SymplecticSpace g) (q : ThetaChar g) :
    thetaOp g (thetaTranslate g v q) =
      signQ (∑ i : Fin g, v.2 i * (thetaVec g q).1 i) •
        (schrodingerOp g (0,v.1,v.2) * thetaOp g q) := by
  unfold thetaOp
  rw [vec_translate]
  rcases v with ⟨a,b⟩
  let e := (thetaVec g q).1
  let f := (thetaVec g q).2
  change schrodingerOp g (0,a+e,b+f) =
    signQ (dot b e) • (schrodingerOp g (0,a,b) * schrodingerOp g (0,e,f))
  rw [op_mul, add_zero, zero_add, op_scale (dot b e), smul_smul, sqQ, one_smul]

theorem op_zero {g : ℕ} : schrodingerOp g (0,(0 : V g),0) = 1 := by
  ext x y
  simp [op_apply, Matrix.one_apply, dot_zero_left, sQzero, eq_comm]

theorem square {g : ℕ} (a b : V g) :
    schrodingerOp g (0,a,b) * schrodingerOp g (0,a,b) =
      signQ (dot a b) • (1 : Matrix (V g) (V g) ℚ) := by
  rw [op_mul, add_zero, zero_add, vv, vv, op_scale, op_zero, dot_comm]

theorem transpose_op {g : ℕ} (a b : V g) :
    (schrodingerOp g (0,a,b)).transpose = signQ (dot a b) • schrodingerOp g (0,a,b) := by
  classical
  ext x y
  simp only [Matrix.transpose_apply, op_apply, zero_add, Matrix.smul_apply, smul_eq_mul]
  have h : x = y + a ↔ y = x + a := by
    constructor <;> intro h <;> rw [h,add_assoc,vv,add_zero]
  simp only [h]
  split_ifs with hxy
  · rw [hxy, ← ssQ, dot_add_right, dot_comm a b]
    congr 1
    calc
      dot b x = dot b x + 0 := by ring
      _ = dot b a + (dot b x + dot b a) := by
        rw [← zz (dot b a)]
        ring
  · ring

theorem inner_op {g : ℕ} (a b e f : V g) :
    matInner g (schrodingerOp g (0,a,b)) (schrodingerOp g (0,e,f)) =
      if (a,b) = (e,f) then (2 : ℚ)^g else 0 := by
  classical
  unfold matInner
  simp only [op_apply, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hae : a = e
  · subst e
    simp only [if_true, ← ssQ, ← dot_add_left, Prod.mk.injEq, true_and]
    calc
      _ = ∑ x : V g, signQ (dot (b+f) x) :=
        Equiv.sum_comp (Equiv.addRight a) (fun x : V g => signQ (dot (b+f) x))
      _ = _ := by
        rw [sumQ]
        have h : b+f=0 ↔ b=f := by
          constructor
          · intro h
            have hh := congrArg (fun z => z+f) h
            simpa [add_assoc, vv] using hh
          · rintro rfl
            exact vv _
        simp only [h]
  · have h (x : V g) : x+a ≠ x+e := fun he => hae (add_left_cancel he)
    simp [h, hae]

theorem orthog {g : ℕ} (q₁ q₂ : ThetaChar g) :
    matInner g (thetaOp g q₁) (thetaOp g q₂) =
      if q₁ = q₂ then (2 : ℚ)^g else 0 := by
  classical
  unfold thetaOp
  rw [inner_op]
  have h : ((thetaVec g q₁).1, (thetaVec g q₁).2) =
      ((thetaVec g q₂).1, (thetaVec g q₂).2) ↔ q₁ = q₂ :=
    (thetaEquiv g).injective.eq_iff
  simp only [h]

end OMA.Aux_mo_222670

namespace OMA.Aux_mo_222670
open OMA.S_mo_222670

theorem parity {g : ℕ} (q : ThetaChar g) :
    (IsEvenTheta g q ↔ (thetaOp g q).transpose = thetaOp g q) ∧
    (IsEvenTheta g q ↔ thetaOp g q * thetaOp g q = 1) ∧
    (IsOddTheta g q ↔ (thetaOp g q).transpose = -(thetaOp g q)) ∧
    (IsOddTheta g q ↔ thetaOp g q * thetaOp g q = -1) := by
  let a := (thetaVec g q).1
  let b := (thetaVec g q).2
  let T := schrodingerOp g (0,a,b)
  have hn : T ≠ -T := by
    intro h
    have he := congrArg (fun M : Matrix (V g) (V g) ℚ => M 0 a) h
    change schrodingerOp g (0,a,b) 0 a = (-schrodingerOp g (0,a,b)) 0 a at he
    simp only [Matrix.neg_apply, op_apply, zero_add, if_true, signQ] at he
    split at he <;> norm_num at he
  have hI : (1 : Matrix (V g) (V g) ℚ) ≠ -1 := by
    intro h
    have he := congrArg (fun M : Matrix (V g) (V g) ℚ => M 0 0) h
    norm_num [Matrix.one_apply] at he
  simp only [even_iff, odd_iff, thetaOp, transpose_op, square]
  change (dot a b = 0 ↔ signQ (dot a b) • T = T) ∧
    (dot a b = 0 ↔ signQ (dot a b) • (1 : Matrix (V g) (V g) ℚ) = 1) ∧
    (dot a b ≠ 0 ↔ signQ (dot a b) • T = -T) ∧
    (dot a b ≠ 0 ↔ signQ (dot a b) • (1 : Matrix (V g) (V g) ℚ) = -1)
  by_cases h : dot a b = 0
  · simp [signQ, h, hn, hI]
  · simp [signQ, h, Ne.symm hn, Ne.symm hI]

theorem inner_entry {g : ℕ} (M : Matrix (V g) (V g) ℚ) (a b : V g) :
    matInner g M (schrodingerOp g (0,a,b)) =
      ∑ u : V g, M u (u+a) * signQ (dot b (u+a)) := by
  classical
  simp only [matInner, op_apply, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem cancelV {g : ℕ} (a b : V g) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    have hh := congrArg (fun z => z+b) h
    simpa [add_assoc, vv] using hh
  · rintro rfl
    exact vv _

theorem fourier_entry {g : ℕ} (M : Matrix (V g) (V g) ℚ) (x y : V g) :
    (∑ v : SymplecticSpace g, matInner g M (schrodingerOp g (0,v.1,v.2)) *
      schrodingerOp g (0,v.1,v.2) x y) = (2 : ℚ)^g * M x y := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [op_apply, zero_add, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have h (a : V g) : y = x+a ↔ a = x+y := by
    constructor
    · intro ha
      rw [ha, ← add_assoc, vv, zero_add]
    · rintro rfl
      rw [← add_assoc, vv, zero_add]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, inner_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (z : V g) : (∑ b : V g, signQ (dot b z)) =
      if z = 0 then (2 : ℚ)^g else 0 := by
    simpa only [dot_comm z] using sumQ z
  simp only [mul_assoc, ← ssQ, ← dot_add_right, ← Finset.mul_sum, hs, cancelV]
  have hh (u : V g) : u + (x+y) = y ↔ u = x := by
    constructor
    · intro hu
      have hu' : u + x + y = y := by simpa only [add_assoc] using hu
      exact (cancelV u x).mp (add_right_cancel (hu'.trans (zero_add y).symm))
    · rintro rfl
      rw [← add_assoc, vv, zero_add]
  simp only [hh, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← add_assoc, vv, zero_add, mul_comm]

theorem full_expansion {g : ℕ} (M : Matrix (V g) (V g) ℚ)
    [Fintype (ThetaChar g)] :
    ((2 : ℚ)^g) • M = ∑ q : ThetaChar g, matInner g M (thetaOp g q) • thetaOp g q := by
  classical
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  symm
  calc
    _ = ∑ v : SymplecticSpace g, matInner g M (schrodingerOp g (0,v.1,v.2)) *
      schrodingerOp g (0,v.1,v.2) x y :=
      Fintype.sum_equiv (thetaEquiv g) _ _ (fun _ => rfl)
    _ = _ := fourier_entry M x y

theorem inner_transpose {g : ℕ} (M N : Matrix (V g) (V g) ℚ) :
    matInner g M.transpose N.transpose = matInner g M N := by
  simp only [matInner, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem inner_scale {g : ℕ} (M N : Matrix (V g) (V g) ℚ) (a b : ℚ) :
    matInner g (a • M) (b • N) = (a*b) * matInner g M N := by
  simp only [matInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expansion {g : ℕ} (M : Matrix (V g) (V g) ℚ) :
    (M.transpose = M →
      ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsEvenTheta g q) ∧
        ((2 : ℚ)^g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) ∧
    (M.transpose = -M →
      ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsOddTheta g q) ∧
        ((2 : ℚ)^g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) := by
  classical
  let : Fintype (ThetaChar g) := Fintype.ofEquiv _ (thetaEquiv g).symm
  constructor
  · intro hM
    refine ⟨Finset.univ.filter (IsEvenTheta g), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
    rw [full_expansion, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : IsEvenTheta g q
    · simp [hq]
    · have ho : IsOddTheta g q := (odd_iff q).mpr (fun hz => hq ((even_iff q).mpr hz))
      have ht := inner_transpose M (thetaOp g q)
      rw [hM, (parity q).2.2.1.mp ho] at ht
      have he := inner_scale M (thetaOp g q) 1 (-1)
      simp at he
      rw [he] at ht
      have hz : matInner g M (thetaOp g q) = 0 := by linarith
      simp [hz, hq]
  · intro hM
    refine ⟨Finset.univ.filter (IsOddTheta g), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
    rw [full_expansion, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : IsOddTheta g q
    · simp [hq]
    · have ho : IsEvenTheta g q := (even_iff q).mpr (by
        by_contra hz
        exact hq ((odd_iff q).mpr hz))
      have ht := inner_transpose M (thetaOp g q)
      rw [hM, (parity q).1.mp ho] at ht
      have he := inner_scale M (thetaOp g q) (-1) 1
      simp at he
      rw [he] at ht
      have hz : matInner g M (thetaOp g q) = 0 := by linarith
      simp [hz, hq]

end OMA.Aux_mo_222670

theorem OMA.solution : type_of% @OMA.S_mo_222670.main := by
  classical
  open OMA.S_mo_222670 OMA.Aux_mo_222670 in
  intro g
  refine ⟨torsor, ?_, counts g, rep, eigen, equivariance, ?_, parity, expansion⟩
  · intro q
    rw [even_iff, odd_iff]
    tauto
  · intro q₁ q₂
    rw [orthog]
    constructor <;> intro h <;> simp [h]
