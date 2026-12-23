import OMAStatements.S_mo_317033
import Mathlib

-- ID: mo-317033
-- UTC: 2026-12-23T02:39:00Z
-- SHA: abcb9a83abeaa80429fb0754fd528376e82c8c28
-- Model: unknown
-- Upstream: c688b82f6e3177ec0c6b5d0e4cfde129d205a284

open OMA.S_mo_317033 Matrix.ProjGenLinGroup InfiniteGalois
open HahnSeries hiding mk

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_317033.main := by
  classical
  let X : kE := HahnSeries.single 1 1
  have xn : X ≠ 0 := single_ne_zero one_ne_zero
  -- A nonzero square has even order, whereas X times a nonzero square has odd order.
  have odd (u v : kE) (hv : v ≠ 0) :
      (u^2).orderTop ≠ (X*v^2).orderTop := by
    have hn := mul_ne_zero xn (pow_ne_zero 2 hv)
    intro e
    have hu : u ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide), orderTop_zero] at e
      exact orderTop_ne_top.mpr hn e.symm
    rw [← order_eq_orderTop_of_ne_zero (pow_ne_zero 2 hu),
        ← order_eq_orderTop_of_ne_zero hn] at e
    have eq := WithTop.coe_eq_coe.mp e
    have ox : X.order = 1 := order_single one_ne_zero
    rw [order_mul xn (pow_ne_zero 2 hv), pow_two, pow_two, order_mul hu hu,
        order_mul hv hv, ox] at eq
    omega
  have bad (u : kE) : (u^2).leadingCoeff ≠ (-1 : kE).leadingCoeff := by
    rw [pow_two, leadingCoeff_mul, leadingCoeff_neg, leadingCoeff_one]
    exact (by decide : ∀ a : ZMod 3, a*a ≠ -1) _
  -- At nonnegative order the obstruction is that -1 is not a square in the residue field.
  have norm (u v : kE) : u^2 + 1 ≠ X*v^2 := by
    intro e
    have f : u^2 = X*v^2 + -1 := by rw [← e]; ring
    by_cases hv : v = 0
    · simp [hv] at f
      exact bad u (congrArg HahnSeries.leadingCoeff f)
    rcases lt_trichotomy (X*v^2).orderTop (-1 : kE).orderTop with l|l|l
    · exact odd u v hv (by rw [f, orderTop_add_eq_left l])
    · rw [orderTop_neg] at l
      exact odd 1 v hv (by rw [one_pow, l])
    · exact bad u (by rw [f, leadingCoeff_add_eq_right l])
  let L := SeparableClosure kE
  let i := algebraMap kE L
  have inj := (algebraMap kE L).injective
  have two : (2 : L) ≠ 0 := by
    intro h
    apply bad 1
    congr 1
    rw [one_pow]
    apply inj
    rw [map_one, map_neg, map_one]
    exact eq_neg_of_add_eq_zero_left (by rw [one_add_one_eq_two, h])
  let _ : NeZero (2 : L) := ⟨two⟩
  obtain ⟨x, hx⟩ := IsSepClosed.exists_pow_nat_eq (i X) 2
  have x0 : x ≠ 0 := by
    intro e
    exact xn (inj (by rw [map_zero]; exact hx.symm.trans (by simp [e])))
  have sign (g : G) : g x = x ∨ g x = -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hx]
    exact g.commutes X
  obtain ⟨s, hs⟩ : ∃ s : G, s x ≠ x := by
    by_contra! h
    obtain ⟨u, hu⟩ := (mem_range_algebraMap_iff_fixed (k := kE) x).mpr h
    have e : u^2 = X := inj (by rw [map_pow, hu]; exact hx)
    exact odd u 1 one_ne_zero (by rw [e, one_pow, mul_one])
  have sx := (sign s).resolve_left hs
  let M := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)
  let J : M := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;-1,0]
    (by norm_num [Matrix.det_fin_two])
  have jj : J * J = -1 := by
    apply Units.ext
    change (!![0,1;-1,0] * !![0,1;-1,0] : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1
    decide
  have neg : (-1 : M) ≠ 1 := by
    intro h
    have e := congrArg Units.val h
    exact (by decide : (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ≠ 1) e
  have fiber (a b : M) (e : mk a = mk b) : b = a ∨ b = -a := by
    obtain ⟨z, rfl⟩ := mk_eq_mk_iff.mp e
    have zz : z.val = 1 ∨ z.val = -1 :=
      (by decide : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1) z.val z.ne_zero
    rcases zz with h|h
    · left
      rw [show z = 1 from Units.ext h, map_one, mul_one]
    · right
      have ez : Matrix.GeneralLinearGroup.scalar (Fin 2) z = -1 := by
        apply Units.ext
        rw [Matrix.GeneralLinearGroup.coe_scalar, h]
        change Matrix.scalar (Fin 2) (-1 : ZMod 3) = -1
        rw [map_neg, map_one]
      rw [ez, mul_neg, mul_one]
  have mm : mk J * mk J = 1 := by
    rw [← map_mul, jj, mk_eq_one, Subgroup.mem_center_iff]
    intro a
    simp
  have jn : mk J ≠ 1 := by
    intro h
    rcases fiber 1 J (by rw [h, map_one]) with e|e
    · exact neg (jj.symm.trans (by rw [e, one_mul]))
    · exact neg (jj.symm.trans (by rw [e, neg_mul_neg, one_mul]))
  have nx : -x ≠ x := by
    intro eq
    exact hs (sx.trans eq)
  -- Send the nontrivial action on the square root of X to the projective class of J.
  let φ : G →* Matrix.ProjGenLinGroup (Fin 2) (ZMod 3) :=
    { toFun := fun g => if g x = x then 1 else mk J
      map_one' := if_pos rfl
      map_mul' := by
        intro g h
        rw [AlgEquiv.mul_apply]
        rcases sign h with a|a <;> rcases sign g with b|b <;>
          simp [a, b, nx, mm] }
  have phi (g : G) : φ g = 1 ↔ g x = x := by
    change (if g x = x then 1 else mk J) = 1 ↔ _
    simp [jn]
  refine ⟨φ, ?_, ?_⟩
  · have eq : φ.ker = MulAction.stabilizer G x := by
      ext g
      exact phi g
    rw [eq]
    exact stabilizer_isOpen_of_isIntegral x
  rintro ⟨ψ, op, lift⟩
  have ps : ψ s = J ∨ ψ s = -J := fiber J _ (by rw [lift]; exact (if_neg hs).symm)
  have ss : ψ (s*s) = -1 := by
    rw [map_mul]
    rcases ps with e|e <;> simp [e, jj]
  have four : ψ ((s*s)*(s*s)) = 1 := by rw [map_mul, ss]; simp
  -- In the field fixed by the kernel of a lift, the square of s acts nontrivially.
  let H : ClosedSubgroup G := ⟨ψ.ker, ψ.ker.isClosed_of_isOpen op⟩
  let E := IntermediateField.fixedField ψ.ker
  have notfix : s*s ∉ E.fixingSubgroup := by
    have eq : E.fixingSubgroup = ψ.ker := fixingSubgroup_fixedField H
    rw [eq, MonoidHom.mem_ker, ss]
    exact neg
  rw [IntermediateField.mem_fixingSubgroup_iff] at notfix
  push Not at notfix
  obtain ⟨y, hy, diff⟩ := notfix
  have same (g h : G) (eq : ψ g = ψ h) : g y = h y := by
    have f := (IntermediateField.mem_fixedField_iff ψ.ker y).mp hy (h⁻¹*g)
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, eq, inv_mul_cancel])
    simpa using congrArg (fun z => h z) f
  let w := y - (s*s) y
  have wn : w ≠ 0 := sub_ne_zero.mpr (Ne.symm diff)
  have sw : s (s w) = -w := by
    have f : ((s*s)*(s*s)) y = y := same _ 1 (by rw [four, map_one])
    change s (s (s (s y))) = y at f
    change s (s (y - s (s y))) = -(y - s (s y))
    rw [map_sub, map_sub, f, neg_sub]
  have samew (g h : G) (eq : ψ g = ψ h) : g w = h w := by
    unfold w
    rw [map_sub, map_sub, same g h eq]
    exact congrArg (h y - ·) (same (g*(s*s)) (h*(s*s)) (by simp only [map_mul, eq]))
  -- The ratio s(w)/w has norm -1 and its conjugates depend only on the projective action.
  let a := s w / w
  have act (g h : G) (eq : ψ g = ψ h) : g a = h a := by
    unfold a
    rw [map_div₀, map_div₀, samew g h eq]
    exact congrArg (· / h w) (samew (g*s) (h*s) (by simp only [map_mul, eq]))
  have sa : s (s a) = a := by
    unfold a
    rw [map_div₀, map_div₀, sw, map_neg, neg_div_neg_eq]
  have proj (g h : G) (eq : φ g = φ h) : g a = h a := by
    rcases fiber (ψ h) (ψ g) (by rw [lift, lift, eq]) with q|q
    · exact act g h q
    · have e := act g (h*(s*s)) (by rw [map_mul, ss, mul_neg, mul_one, q])
      simpa only [AlgEquiv.mul_apply, sa] using e
  have pair (g : G) :
      (g x = x ∧ g a = a ∧ g (s a) = s a) ∨
      (g x = -x ∧ g a = s a ∧ g (s a) = a) := by
    by_cases h : g x = x
    · have e := (phi g).mpr h
      exact Or.inl ⟨h, proj g 1 (by rw [e, map_one]),
        proj (g*s) s (by rw [map_mul, e, one_mul])⟩
    · have e : φ g = φ s := (if_neg h).trans (if_neg hs).symm
      exact Or.inr ⟨(sign g).resolve_left h, proj g s e,
        (proj (g*s) (s*s) (by rw [map_mul, map_mul, e])).trans sa⟩
  -- Descend the two coefficients of a = u + v*x to the base field.
  obtain ⟨u, hu⟩ := (mem_range_algebraMap_iff_fixed (k := kE) ((a + s a)/2)).mpr (by
    intro g
    rw [map_div₀, map_add, map_ofNat]
    rcases pair g with ⟨_, b, c⟩|⟨_, b, c⟩ <;> rw [b,c]; ring)
  obtain ⟨v, hv⟩ := (mem_range_algebraMap_iff_fixed (k := kE) ((a - s a)/(2*x))).mpr (by
    intro g
    rw [map_div₀, map_sub, map_mul, map_ofNat]
    rcases pair g with ⟨d, b, c⟩|⟨d, b, c⟩ <;> rw [b,c,d]
    rw [mul_neg, ← neg_sub, neg_div_neg_eq])
  have prod : a * s a = -1 := by
    have sn : s w ≠ 0 := (map_ne_zero_iff s s.injective).mpr wn
    unfold a
    rw [map_div₀, sw]
    field_simp
  apply norm u v
  apply inj
  change i u = _ at hu
  change i v = _ at hv
  change i _ = i _
  rw [map_add, map_pow, map_one, map_mul, map_pow, hu, hv, ← hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 two)
  rw [mul_add, mul_one, ← mul_pow, mul_div_cancel₀ _ two, ← mul_assoc, ← mul_pow,
    ← mul_pow, mul_div_cancel₀ _ (mul_ne_zero two x0)]
  linear_combination 4 * prod
