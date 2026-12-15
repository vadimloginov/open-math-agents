import OMAStatements.S_mo_283880
import Mathlib

-- Problem: mo-283880
-- Upstream: https://mathoverflow.net/questions/283880
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_283880
open OMA.S_mo_283880

section
variable {F A : Type} [Field F] [Ring A] (s : F → A)
  (two : ∀ x : A, x + x = 0)
  (sm : ∀ a b, a ≠ 0 → b ≠ 0 → s (a*b) = s a + s b)
  (st : ∀ a, a ≠ 0 → a ≠ 1 → s a * s (1 + -a) = 0)

include two sm st in
lemma algebra :
    s 1 = 0 ∧
    (∀ a, a ≠ 0 → s (a*a) = 0) ∧
    (∀ a, a ≠ 0 → s a⁻¹ = s a) ∧
    (∀ a, a ≠ 0 → s a * s (-a) = 0) ∧
    (∀ a, a ≠ 0 → s a * s a = s a * s (-1)) ∧
    (∀ a b, a ≠ 0 → b ≠ 0 → s a * s b = s b * s a) ∧
    (∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      s a * s b = s (a+b) * s (a*b*(a+b))) ∧
    (∀ a b, a ≠ 0 → b ≠ 0 →
      (1+s (-a))*((1+s (-b))*((1+s (a*b))*1)) =
      1+(s a*s b+s (-1)*s (-1))) := by
  have eq {x y : A} (h : x+y = 0) : x = y := add_right_cancel (h.trans (two y).symm)
  have sq a ha := (sm a a ha ha).trans (two _)
  have o : s 1 = 0 := by simpa using sq 1 one_ne_zero
  have iv (a : F) (ha : a ≠ 0) : s a⁻¹ = s a := by
    apply eq
    rw [← sm _ _ (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, o]
  have neg (a : F) (ha : a ≠ 0) : s (-a) = s (-1) + s a := by
    rw [← sm _ _ (neg_ne_zero.mpr one_ne_zero) ha, neg_one_mul]
  have an (a : F) (ha : a ≠ 0) : s a * s (-a) = 0 := by
    by_cases h : a = 1
    · rw [h, o, zero_mul]
    have t := st a⁻¹ (inv_ne_zero ha) (by simpa using h)
    rw [iv a ha] at t
    have e : -a * (1 + -a⁻¹) = 1 + -a := by
      rw [mul_add, mul_one, neg_mul_neg, mul_inv_cancel₀ ha, add_comm]
    have p := st a ha h
    rw [← e, sm _ _ (neg_ne_zero.mpr ha) (by
      intro he
      rw [he, mul_zero] at e
      exact h (by linear_combination e)), mul_add, t, add_zero] at p
    exact p
  have d (a : F) (ha : a ≠ 0) : s a * s a = s a * s (-1) := by
    apply eq
    rw [← mul_add, add_comm, ← neg a ha, an a ha]
  have c (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : s a*s b = s b*s a := by
    have p := d (a*b) (mul_ne_zero ha hb)
    rw [sm a b ha hb, add_mul, mul_add, mul_add, d a ha, d b hb, add_mul,
      add_add_add_comm, add_assoc, add_comm (s b * s a), ← add_assoc] at p
    apply eq
    grind [add_assoc, add_comm]
  refine ⟨o, sq, iv, an, d, c, ?_, ?_⟩
  · intro a b ha hb h
    have u := inv_ne_zero h
    have e : 1 + -(a*(a+b)⁻¹) = b*(a+b)⁻¹ := by field_simp; ring
    have p := st (a*(a+b)⁻¹) (mul_ne_zero ha u) (by
      intro he
      rw [he, add_neg_cancel] at e
      exact mul_ne_zero hb u e.symm)
    rw [e, sm _ _ ha u, sm _ _ hb u, iv _ h, add_mul, mul_add, mul_add,
      c a _ ha h, add_assoc, ← add_assoc (s (a+b)*s a), ← mul_add, ← mul_add] at p
    rw [sm _ _ (mul_ne_zero ha hb) h, sm _ _ ha hb]
    exact eq p
  · intro a b ha hb
    let x := s (-a)
    let y := s (-b)
    have xy : s (a*b) = x+y := by
      rw [← sm _ _ (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb), neg_mul_neg]
    have z : x*y*(x+y) = 0 := by
      rw [mul_add, mul_assoc, c (-b) (-a) (by simpa) (by simpa), ← mul_assoc,
        d (-a) (by simpa), mul_assoc, c (-1) (-b) (by simp) (by simpa),
        mul_assoc x y y, d (-b) (by simpa), two]
    have w : (1+x)*((1+y)*((1+(x+y))*1)) =
        1 + (x*y + (x*x+y*y)) := by
      calc
        _ = 1 + (x*y + (x*x+y*y)) + ((x+y)+(x+y)) + (y*x+x*y) + x*y*(x+y) := by noncomm_ring
        _ = _ := by rw [c (-b) (-a) (by simpa) (by simpa), two, two, z, add_zero, add_zero, add_zero]
    rw [xy, w]
    dsimp [x,y]
    rw [d _ (neg_ne_zero.mpr ha), d _ (neg_ne_zero.mpr hb), neg a ha, neg b hb,
      add_mul, mul_add, mul_add, add_mul, add_mul, c (-1) b (by simp) hb]
    congr 1
    calc
      _ = s a*s b+s (-1)*s (-1) + (s b*s (-1)+s b*s (-1)) +
        (s a*s (-1)+s a*s (-1)) + (s (-1)*s (-1)+s (-1)*s (-1)) := by ac_rfl
      _ = _ := by rw [two, two, two, add_zero, add_zero, add_zero]
end

variable {F A : Type} (K : BaseField F) (R : Char2Ring A) (M : MilnorSymbol K R)

lemma general :
    (M.sym K.one = R.zero ∧
      (∀ c, c ≠ K.zero → M.sym (K.mul c c) = R.zero) ∧
      (∀ a, a ≠ K.zero → M.sym (K.inv a) = M.sym a) ∧
      (∀ a, a ≠ K.zero → R.mul (M.sym a) (M.sym (K.neg a)) = R.zero) ∧
      (∀ a, a ≠ K.zero → R.mul (M.sym a) (M.sym a) = R.mul (M.sym a) (M.sym (K.neg K.one))) ∧
      (∀ a b, a ≠ K.zero → b ≠ K.zero →
        R.mul (M.sym a) (M.sym b) = R.mul (M.sym b) (M.sym a)) ∧
      (∀ a b, a ≠ K.zero → b ≠ K.zero → K.add a b ≠ K.zero →
        R.mul (M.sym a) (M.sym b) =
          R.mul (M.sym (K.add a b)) (M.sym (K.mul (K.mul a b) (K.add a b))))) ∧
    ((∀ q₁ q₂, totalSW K R M (q₁ ++ q₂) = R.mul (totalSW K R M q₁) (totalSW K R M q₂)) ∧
      (∀ q₁ q₂, WittIso K q₁ q₂ → totalSW K R M q₁ = totalSW K R M q₂) ∧
      (∀ a b, a ≠ K.zero → b ≠ K.zero →
        totalSW K R M [K.one, K.neg a, K.neg b, K.mul a b] =
          R.add R.one (R.add (R.mul (M.sym a) (M.sym b))
            (R.mul (M.sym (K.neg K.one)) (M.sym (K.neg K.one)))))) := by
  classical
  let _ : Zero F := ⟨K.zero⟩
  let _ : One F := ⟨K.one⟩
  let _ : Add F := ⟨K.add⟩
  let _ : Neg F := ⟨K.neg⟩
  let _ : Mul F := ⟨K.mul⟩
  let _ : Inv F := ⟨fun a => if a = K.zero then K.zero else K.inv a⟩
  let _ : Field F := Field.ofMinimalAxioms F K.add_assoc K.zero_add K.neg_add_cancel
    K.mul_assoc K.mul_comm K.one_mul (by
      intro a ha
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      change a ≠ K.zero at ha
      rw [if_neg ha, K.mul_comm, K.inv_mul_cancel a ha])
    (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩
  let _ : Zero A := ⟨R.zero⟩
  let _ : One A := ⟨R.one⟩
  let _ : Add A := ⟨R.add⟩
  let _ : Neg A := ⟨id⟩
  let _ : Mul A := ⟨R.mul⟩
  let _ : Ring A := Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_self R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib
  obtain ⟨o,sq,iv,an,d,c,bn,pf⟩ := algebra M.sym R.add_self M.sym_mul M.steinberg
  have ap (q r : List F) : totalSW K R M (q ++ r) =
      R.mul (totalSW K R M q) (totalSW K R M r) := by
    induction q with
    | nil => simp only [List.nil_append, totalSW, R.one_mul]
    | cons a q ih => rw [List.cons_append, totalSW, totalSW, ih, R.mul_assoc]
  refine ⟨⟨o,sq,?_,an,d,c,bn⟩, ap, ?_, ?_⟩
  · intro a ha
    have e : a⁻¹ = K.inv a := if_neg ha
    exact e ▸ iv a ha
  · intro q r h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | congr_append _ _ i j => rw [ap, ap, i, j]
    | scale u a hu ha =>
      simp only [totalSW]
      erw [M.sym_mul _ _ (mul_ne_zero hu hu) ha, sq u hu, R.zero_add]
    | swap a b ha hb =>
      simp only [totalSW, R.mul_one, R.left_distrib, R.right_distrib, R.one_mul]
      change (1:A) + M.sym a + (M.sym b + M.sym a * M.sym b) =
        1 + M.sym b + (M.sym a + M.sym b * M.sym a)
      rw [c a b ha hb]
      ac_rfl
    | binary a b ha hb h =>
      have t := bn a b ha hb h
      change R.mul (M.sym a) (M.sym b) = R.mul _ _ at t
      simp only [totalSW, R.mul_one, R.left_distrib, R.right_distrib, R.one_mul]
      erw [← t, M.sym_mul _ _ (mul_ne_zero ha hb) h, M.sym_mul _ _ ha hb]
      change (1:A) + M.sym a + (M.sym b + M.sym a * M.sym b) =
        1 + M.sym (a+b) + (M.sym a + M.sym b + M.sym (a+b) + M.sym a * M.sym b)
      conv_rhs => rw [show ∀ x y z w : A, 1+x+(y+z+x+w) = 1+y+(z+w)+(x+x) from
        fun _ _ _ _ => by ac_rfl]
      rw [show ∀ x : A, x+x = 0 from R.add_self, add_zero]
  · intro a b ha hb
    rw [totalSW, show M.sym K.one = R.zero from o, R.add_comm, R.zero_add, R.one_mul]
    exact pf a b ha hb

lemma sign (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    realSignSym (x*y) = f2pAdd (realSignSym x) (realSignSym y) := by
  simp only [realSignSym, f2pAdd, ← not_le, Rat.num_nonneg, Bool.false_xor]
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · simp [mul_pos_of_neg_of_neg h k |>.le, not_le.mpr h, not_le.mpr k]
  · simp [not_le.mpr (mul_neg_of_neg_of_pos h k), not_le.mpr h, k.le]
  · simp [not_le.mpr (mul_neg_of_pos_of_neg h k), h.le, not_le.mpr k]
  · simp [(mul_pos h k).le, h.le, k.le]

def realM : MilnorSymbol ratField realKRing where
  sym := realSignSym
  sym_mul := sign
  steinberg := by
    intro x _ _
    change f2pMul (realSignSym x) (realSignSym (1 + -x)) = ⟨false,false,false,false⟩
    by_cases h : 0 ≤ x
    · simp [realSignSym, f2pMul, ← not_le, Rat.num_nonneg, h]
    · have k : 0 ≤ 1 + -x := by linarith
      simp [realSignSym, f2pMul, ← not_le, Rat.num_nonneg, k]

def v (x : ℤ) := decide (v11Nat x.natAbs % 2 = 1)
def u (x : ℤ) := xor (decide (x < 0)) (isNonSq11 (part11Nat x.natAbs))
def res (x : ℤ) := isNonSq11 (x % 11).toNat

lemma step (x : ℤ) (hx : x ≠ 0) :
    v (11*x) = (!v x) ∧ u (11*x) = u x := by
  have hn : 11*x.natAbs ≠ 0 := by omega
  have e : v11Nat (11*x.natAbs) = 1 + v11Nat x.natAbs ∧
      part11Nat (11*x.natAbs) = part11Nat x.natAbs := by
    generalize he : 11*x.natAbs = n at *
    cases n with
    | zero => contradiction
    | succ n =>
      rw [v11Nat, part11Nat, if_pos (by omega), if_pos (by omega),
        show (n+1)/11 = x.natAbs by omega]
      exact ⟨rfl,rfl⟩
  simp only [v,u,Int.natAbs_mul, show (11:ℤ).natAbs = 11 from rfl, e.1,e.2,
    show 11*x < 0 ↔ x < 0 by omega]
  refine ⟨Bool.eq_iff_iff.mpr ?_, trivial⟩
  simp
  omega

lemma unit11 (x : ℤ) (h : x % 11 ≠ 0) : v x = false ∧ u x = res x := by
  have e : v11Nat x.natAbs = 0 ∧ part11Nat x.natAbs = x.natAbs := by
    generalize he : x.natAbs = n
    cases n with
    | zero => omega
    | succ n =>
      rw [v11Nat, part11Nat, if_neg (by omega), if_neg (by omega)]
      exact ⟨rfl,rfl⟩
  simp only [v,u,e.1,e.2,res]
  constructor
  · rfl
  by_cases hx : x < 0
  · have f : ∀ i : Fin 11, i.val ≠ 0 →
        xor true (isNonSq11 (11-i.val)) = isNonSq11 i.val := by decide
    rw [decide_eq_true hx]
    unfold isNonSq11
    rw [show x.natAbs % 11 = (11-(x%11).toNat)%11 by omega]
    exact f ⟨(x%11).toNat, by omega⟩ (by simp; omega)
  · rw [decide_eq_false hx, Bool.false_xor]
    unfold isNonSq11
    rw [show x.natAbs % 11 = (x%11).toNat%11 by omega]

lemma imul (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    v (x*y) = xor (v x) (v y) ∧ u (x*y) = xor (u x) (u y) := by
  by_cases a : x%11 = 0
  · obtain ⟨z,rfl⟩ := Int.dvd_of_emod_eq_zero a
    have hz : z ≠ 0 := by omega
    obtain ⟨p,q⟩ := imul z y hz hy
    rw [mul_assoc, (step _ (mul_ne_zero hz hy)).1, (step _ (mul_ne_zero hz hy)).2,
      (step z hz).1, (step z hz).2, p,q]
    cases v z <;> cases v y <;> exact ⟨rfl,rfl⟩
  by_cases b : y%11 = 0
  · obtain ⟨z,rfl⟩ := Int.dvd_of_emod_eq_zero b
    have hz : z ≠ 0 := by omega
    obtain ⟨p,q⟩ := imul x z hx hz
    rw [mul_left_comm, (step _ (mul_ne_zero hx hz)).1, (step _ (mul_ne_zero hx hz)).2,
      (step z hz).1, (step z hz).2, p,q]
    cases v x <;> cases v z <;> exact ⟨rfl,rfl⟩
  have ab : x*y%11 ≠ 0 := by
    intro h
    exact ((show Prime (11:ℤ) by norm_num).dvd_or_dvd (Int.dvd_of_emod_eq_zero h)).elim
      (fun t => a (Int.emod_eq_zero_of_dvd t)) (fun t => b (Int.emod_eq_zero_of_dvd t))
  rw [(unit11 _ ab).1,(unit11 _ ab).2,(unit11 _ a).1,(unit11 _ a).2,
    (unit11 _ b).1,(unit11 _ b).2]
  refine ⟨rfl, ?_⟩
  have f : ∀ i j : Fin 11, i.val ≠ 0 → j.val ≠ 0 →
      isNonSq11 ((i.val*j.val)%11) = xor (isNonSq11 i.val) (isNonSq11 j.val) := by decide
  unfold res
  rw [Int.mul_emod, Int.toNat_emod (mul_nonneg (by omega) (by omega)) (by decide), Int.toNat_mul (by omega) (by omega)]
  exact f ⟨(x%11).toNat,by omega⟩ ⟨(y%11).toNat,by omega⟩ (by simp; omega) (by simp; omega)
termination_by x.natAbs + y.natAbs
decreasing_by all_goals omega

def frac (x d : ℤ) : K11Elem :=
  ⟨false, xor (v x) (v d), xor (u x) (u d), false⟩

lemma rep (r : ℚ) : q11Sym r = frac r.num r.den := by
  have e (a b : ℕ) : decide ((a+b)%2 = 1) = xor (decide (a%2=1)) (decide (b%2=1)) := by
    by_cases h : a%2=1 <;> by_cases k : b%2=1 <;>
      simp [h,k] <;> omega
  simp [q11Sym,frac,v,u,e, show ¬ (r.den : ℤ) < 0 by omega]

lemma denNZ (r : ℚ) : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_pos.ne'

lemma represent (r : ℚ) (x d : ℤ) (hx : x ≠ 0) (hd : d ≠ 0)
    (h : r.num*d = x*r.den) : q11Sym r = frac x d := by
  have hn : r.num ≠ 0 := fun t => mul_ne_zero hx (denNZ r) (by rw [← h,t,zero_mul])
  obtain ⟨p,q⟩ := imul r.num d hn hd
  rw [h, (imul x _ hx (denNZ r)).1] at p
  rw [h, (imul x _ hx (denNZ r)).2] at q
  have f : ∀ a b c e : Bool, xor c b = xor a e → xor a b = xor c e := by decide
  rw [rep]
  exact congrArg₂ (fun i j => K11Elem.mk false i j false) (f _ _ _ _ p) (f _ _ _ _ q)

lemma qmul (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    q11Sym (x*y) = k11Add (q11Sym x) (q11Sym y) := by
  have a := Rat.num_ne_zero.mpr hx
  have b := Rat.num_ne_zero.mpr hy
  rw [represent _ _ _ (mul_ne_zero a b) (mul_ne_zero (denNZ x) (denNZ y))
    (by rw [← mul_assoc, Rat.mul_num_den']), rep x, rep y]
  obtain ⟨p,q⟩ := imul _ _ a b
  obtain ⟨t,w⟩ := imul _ _ (denNZ x) (denNZ y)
  simp only [frac,k11Add,p,q,t,w,Bool.false_xor,Bool.xor_assoc,Bool.xor_left_comm]

lemma istein (x d : ℤ) (hc : IsCoprime x d) :
    k11Mul (frac x d) (frac (d-x) d) = k11Ring.zero := by
  have no (a : x%11 = 0) (b : d%11 = 0) : False := by
    obtain ⟨m,n,e⟩ := hc
    have t : (11:ℤ) ∣ 1 := e ▸ dvd_add
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero a) m)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero b) n)
    norm_num at t
  change k11Mul _ _ = ⟨false,false,false,false⟩
  by_cases a : x%11 = 0
  · have b : d%11 ≠ 0 := no a
    have c : (d-x)%11 ≠ 0 := by omega
    have e : res (d-x) = res d := by unfold res; rw [show (d-x)%11 = d%11 by omega]
    simp [frac,k11Mul,(unit11 _ b).1,(unit11 _ b).2,(unit11 _ c).1,(unit11 _ c).2,e]
  by_cases b : d%11 = 0
  · have c : (d-x)%11 ≠ 0 := by omega
    have e : res (d-x) = res (-x) := by unfold res; rw [show (d-x)%11 = (-x)%11 by omega]
    have t := (imul (-1) x (by decide) (by omega)).2
    rw [neg_one_mul, (unit11 (-x) (by omega)).2, (unit11 _ a).2,
      show u (-1) = true by decide +kernel] at t
    simp only [frac,k11Mul,(unit11 _ a).1,(unit11 _ a).2,(unit11 _ c).1,(unit11 _ c).2,e,t]
    cases v d <;> cases u d <;> cases res x <;> rfl
  by_cases c : (d-x)%11 = 0
  · have e : res x = res d := by unfold res; rw [show x%11 = d%11 by omega]
    simp [frac,k11Mul,(unit11 _ b).1,(unit11 _ b).2,(unit11 _ a).1,(unit11 _ a).2,e]
  simp [frac,k11Mul,(unit11 _ a).1,(unit11 _ b).1,(unit11 _ c).1]

lemma numeq (r : ℚ) : (r.num : ℚ) = r * r.den :=
  (div_eq_iff (by exact_mod_cast r.den_pos.ne')).mp (Rat.num_div_den r)

def localM : MilnorSymbol ratField k11Ring where
  sym := q11Sym
  sym_mul := qmul
  steinberg := by
    intro x _ h
    change x ≠ 1 at h
    have ne : (x.den:ℤ) - x.num ≠ 0 := by
      intro e
      have t : (x.num : ℚ) = x.den := by exact_mod_cast (sub_eq_zero.mp e).symm
      rw [numeq] at t
      exact h (mul_right_cancel₀ (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_pos.ne')
        (t.trans (one_mul _).symm))
    change k11Mul (q11Sym x) (q11Sym (1 + -x)) = k11Ring.zero
    rw [rep x, represent _ _ _ ne (denNZ x) (by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [numeq,numeq x]
      ring)]
    exact istein _ _ (Int.isCoprime_iff_nat_coprime.mpr x.reduced)

end OMA.Aux_mo_283880

open OMA.Aux_mo_283880 OMA.S_mo_283880

theorem OMA.solution : type_of% @OMA.S_mo_283880.main := by
  refine ⟨fun _ _ K R M => (general K R M).1, fun _ _ K R M => (general K R M).2,
    ⟨⟨realM,rfl⟩, ?_, ?_, ?_⟩, ⟨localM,rfl⟩, ?_, ?_⟩
  · exact fun h => (by decide : totalSW _ _ realM [1,1,1] ≠ totalSW _ _ realM [1,1,-1])
      ((general _ _ realM).2.2.1 _ _ h)
  · exact fun h => (by decide : totalSW _ _ realM [1,1,1] ≠ totalSW _ _ realM [1,-1,-1])
      ((general _ _ realM).2.2.1 _ _ h)
  · exact fun h => (by decide : totalSW _ _ realM [1,1,1,1] ≠ totalSW _ _ realM [1,-1,-1,1])
      ((general _ _ realM).2.2.1 _ _ h)
  · exact fun h => (by decide +kernel : totalSW _ _ localM [1,11] ≠ totalSW _ _ localM [1,1])
      ((general _ _ localM).2.2.1 _ _ h)
  · exact fun h => (by decide +kernel : totalSW _ _ localM [1,-11] ≠ totalSW _ _ localM [-1,11])
      ((general _ _ localM).2.2.1 _ _ h)
