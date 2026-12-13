import OMAStatements.S_mo_334734
import Mathlib

-- Problem: mo-334734
-- Upstream: https://mathoverflow.net/questions/334734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_334734
open OMA.S_mo_334734 P1

def X : P1 → ℚ
  | fin z => z
  | infty => 1

def Y : P1 → ℚ
  | fin _ => 1
  | infty => 0

def D (p q : P1) := X p * Y q - Y p * X q
def det (M : GL2) := M.a * M.d - M.b * M.c
def U (M : GL2) (p : P1) := M.a * X p + M.b * Y p
def V (M : GL2) (p : P1) := M.c * X p + M.d * Y p

lemma distinct {p q : P1} (h : p ≠ q) : D p q ≠ 0 := by
  cases p <;> cases q <;> simp_all [D, X, Y, sub_eq_zero]

lemma coords (M : GL2) (p : P1) :
    ∃ t : ℚ, t ≠ 0 ∧ U M p = t * X (pgl2Act M p) ∧ V M p = t * Y (pgl2Act M p) := by
  have hd := M.det_ne
  cases p with
  | fin z =>
    simp only [pgl2Act, U, V, X, Y, mul_one]
    split_ifs
    · refine ⟨M.a * z + M.b, ?_, by simp, by simp_all⟩
      intro h
      apply hd
      linear_combination M.a * ‹M.c * z + M.d = 0› - M.c * h
    · exact ⟨M.c * z + M.d, by assumption, by simp [mul_div_cancel₀, *], by simp⟩
  | infty =>
    simp only [pgl2Act, U, V, X, Y, mul_one, mul_zero, add_zero]
    split_ifs
    · exact ⟨M.a, by grind, by simp, by simp_all⟩
    · exact ⟨M.c, by assumption, by simp [mul_div_cancel₀, *], by simp⟩

lemma identify (M : GL2) (p q : P1)
    (h : U M p * Y q = V M p * X q) : pgl2Act M p = q := by
  obtain ⟨t, ht, hu, hv⟩ := coords M p
  rw [hu, hv, mul_assoc, mul_assoc] at h
  by_contra hn
  exact distinct hn (sub_eq_zero.mpr (mul_left_cancel₀ ht h))

lemma comp (M N : GL2) (p : P1) :
    pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p) := by
  obtain ⟨t, _, hu, hv⟩ := coords N p
  obtain ⟨s, _, ha, hb⟩ := coords M (pgl2Act N p)
  apply identify
  have e : U (gl2Mul M N) p = t * U M (pgl2Act N p) := by
    unfold U V at *
    simp only [gl2Mul]
    linear_combination M.a * hu + M.b * hv
  have f : V (gl2Mul M N) p = t * V M (pgl2Act N p) := by
    unfold U V at *
    simp only [gl2Mul]
    linear_combination M.c * hu + M.d * hv
  rw [e, f, ha, hb]
  ring

lemma wedge (M : GL2) (p q : P1) :
    U M p * V M q - V M p * U M q = det M * D p q := by
  unfold U V det D
  ring

lemma scale (M N : GL2) (p : P1) (h : pgl2Act M p = pgl2Act N p) :
    ∃ t : ℚ, t ≠ 0 ∧ U M p = t * U N p ∧ V M p = t * V N p := by
  obtain ⟨t, ht, hu, hv⟩ := coords M p
  obtain ⟨s, hs, ha, hb⟩ := coords N p
  refine ⟨t / s, div_ne_zero ht hs, ?_, ?_⟩ <;> simp only [hu, hv, h, ha, hb] <;> field_simp

lemma unique {p q r : P1} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (M N : GL2) (hp : pgl2Act M p = pgl2Act N p)
    (hq : pgl2Act M q = pgl2Act N q) (hr : pgl2Act M r = pgl2Act N r) :
    pgl2Eq M N := by
  obtain ⟨t, ht, a, b⟩ := scale M N p hp
  obtain ⟨s, _, c, d⟩ := scale M N q hq
  obtain ⟨u, hu, e, f⟩ := scale M N r hr
  have aux (x : P1) (hx : x ≠ r) (v : ℚ) (i : U M x = v * U N x)
      (j : V M x = v * V N x) : det M = v * (u * det N) := by
    apply mul_right_cancel₀ (distinct hx)
    rw [← wedge, i, j, e, f, mul_assoc v (u * det N), mul_assoc u (det N), ← wedge]
    ring
  have st := mul_right_cancel₀ (mul_ne_zero hu (show det N ≠ 0 from N.det_ne))
    ((aux q qr s c d).symm.trans (aux p pr t a b))
  subst s
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩ <;> apply mul_right_cancel₀ (distinct pq) <;>
    unfold D <;> unfold U V at *
  · linear_combination Y q * a - Y p * c
  · linear_combination X p * c - X q * a
  · linear_combination Y q * b - Y p * d
  · linear_combination X p * d - X q * b

lemma frame {p q r : P1} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ∃ M : GL2, pgl2Act M p = fin 0 ∧ pgl2Act M q = fin 1 ∧ pgl2Act M r = infty := by
  have hd : D q r * Y p * (-(D q p * X r)) - (-(D q r * X p)) * (D q p * Y r) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (distinct qr) (distinct pq.symm)) (distinct pr) using 1
    unfold D
    ring
  refine ⟨⟨_, _, _, _, hd⟩, ?_, ?_, ?_⟩ <;> apply identify <;>
    simp only [U, V, X, Y, D] <;> ring

lemma actEq {M N : GL2} (h : pgl2Eq M N) (p : P1) : pgl2Act M p = pgl2Act N p := by
  obtain ⟨t, _, a, b, c, d⟩ := h
  obtain ⟨s, _, e, f⟩ := coords N p
  apply identify
  unfold U V at *
  rw [a, b, c, d]
  linear_combination t * Y (pgl2Act N p) * e - t * X (pgl2Act N p) * f

lemma ratio (p q r w : P1) (pq : p ≠ q) (pr : p ≠ r) (pw : p ≠ w)
    (qr : q ≠ r) (qw : q ≠ w) (rw' : r ≠ w) :
    crossRatio p q r w = D w p * D q r / (D w r * D q p) := by
  cases p <;> cases q <;> cases r <;> cases w <;>
    simp_all [crossRatio, D, X, Y]
  all_goals rw [← neg_div_neg_eq]; simp only [neg_sub]

lemma invariant (M : GL2) (p q r w : P1) (pq : p ≠ q) (pr : p ≠ r) (pw : p ≠ w)
    (qr : q ≠ r) (qw : q ≠ w) (rw' : r ≠ w) :
    crossRatio (pgl2Act M p) (pgl2Act M q) (pgl2Act M r) (pgl2Act M w) =
    crossRatio p q r w := by
  have hd : det M ≠ 0 := M.det_ne
  choose t ht hu hv using coords M
  have eq (x y : P1) :
      D (pgl2Act M x) (pgl2Act M y) = det M * D x y / (t x * t y) := by
    apply (eq_div_iff (mul_ne_zero (ht x) (ht y))).mpr
    rw [← wedge, hu, hv, hu, hv]
    unfold D
    ring
  have inj : Function.Injective (pgl2Act M) := by
    intro x y h
    by_contra hn
    have ne := div_ne_zero (mul_ne_zero hd (distinct hn)) (mul_ne_zero (ht x) (ht y))
    rw [← eq, h] at ne
    exact ne (by unfold D; ring)
  rw [ratio _ _ _ _ (inj.ne pq) (inj.ne pr) (inj.ne pw) (inj.ne qr) (inj.ne qw) (inj.ne rw'),
    ratio p q r w pq pr pw qr qw rw', eq, eq, eq, eq]
  have h₁ := distinct rw'.symm
  have h₂ := distinct pq.symm
  field_simp [ht]

lemma one (p : P1) : pgl2Act gl2One p = p := by
  cases p <;> simp [gl2One, pgl2Act]

end OMA.Aux_mo_334734

open OMA.S_mo_334734 OMA.Aux_mo_334734 OMA.S_mo_334734.P1

theorem OMA.solution : type_of% @OMA.S_mo_334734.main := by
  have basic := OMA.Aux_mo_334734.unique (p := fin 0) (q := fin 1) (r := infty)
    (by simp) (by simp) (by simp)
  have stab (M : GL2) (a : pgl2Act M (fin 0) = fin 0) (b : pgl2Act M (fin 1) = fin 1)
      (c : pgl2Act M infty = infty) : pgl2Eq M gl2One :=
    basic M gl2One (a.trans (one _).symm) (b.trans (one _).symm) (c.trans (one _).symm)
  refine ⟨⟨?_, comp, one, ?_⟩, ?_, ?_, ⟨invariant, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun M N => ⟨actEq, fun h => basic M N (h _) (h _) (h _)⟩
  · intro M
    exact ⟨fun h => stab M h.1 h.2.1 h.2.2, fun h =>
      ⟨(actEq h _).trans (one _), (actEq h _).trans (one _), (actEq h _).trans (one _)⟩⟩
  · intro p q r a b c
    exact ⟨frame a b c, OMA.Aux_mo_334734.unique a b c⟩
  · intro I n hn g s hs hg
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let k : Fin n := ⟨2, by omega⟩
    have a := fun α => hs i j α (by simp [i, j])
    have b := fun α => hs i k α (by simp [i, k])
    have c := fun α => hs j k α (by simp [j, k])
    choose h hh using fun α => frame (a α) (b α) (c α)
    refine ⟨h, ?_, hh⟩
    intro α β
    apply OMA.Aux_mo_334734.unique (a β) (b β) (c β)
    · rw [comp, hg, (hh α).1, (hh β).1]
    · rw [comp, hg, (hh α).2.1, (hh β).2.1]
    · rw [comp, hg, (hh α).2.2, (hh β).2.2]
  · norm_num [crossRatio]
  · norm_num [crossRatio]
  · rintro ⟨M, a, b, c, d⟩
    rw [actEq (stab M a b c), one] at d
    norm_num at d
  · refine ⟨⟨2, 0, 0, 1, by norm_num⟩, ?_, ?_, ?_⟩ <;> norm_num [pgl2Eq, gl2One, pgl2Act]
  · intro x y z h
    have := sq_nonneg x
    have := sq_nonneg y
    have := sq_nonneg z
    constructor
    · nlinarith
    constructor <;> nlinarith
