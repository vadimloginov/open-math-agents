import OMAStatements.S_mo_232025
import Mathlib

-- Problem: mo-232025
-- Upstream: https://mathoverflow.net/questions/232025
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P232025
open OMA.S_mo_232025

abbrev ring (D : IntDomainData) : CommRing D.carrier where
  zero := D.zero
  one := D.one
  add := D.add
  neg := D.neg
  mul := D.mul
  add_assoc := D.add_assoc
  add_comm := D.add_comm
  zero_add := D.zero_add
  add_zero a := (D.add_comm a D.zero).trans (D.zero_add a)
  neg_add_cancel a := (D.add_comm (D.neg a) a).trans (D.add_neg a)
  mul_assoc := D.mul_assoc
  mul_comm := D.mul_comm
  one_mul := D.one_mul
  mul_one a := (D.mul_comm a D.one).trans (D.one_mul a)
  left_distrib := D.left_distrib
  right_distrib a b c := by
    change D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c)
    rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]
  zero_mul a := by
    change D.mul D.zero a = D.zero
    have h : D.mul a D.zero = D.add (D.mul a D.zero) (D.mul a D.zero) := by
      rw [← D.left_distrib, D.zero_add]
    have h2 := congrArg (fun t => D.add t (D.neg (D.mul a D.zero))) h
    simp only [D.add_assoc, D.add_neg] at h2
    rw [D.add_comm _ D.zero, D.zero_add] at h2
    rw [D.mul_comm]; exact h2.symm
  mul_zero a := by
    change D.mul a D.zero = D.zero
    have h : D.mul a D.zero = D.add (D.mul a D.zero) (D.mul a D.zero) := by
      rw [← D.left_distrib, D.zero_add]
    have h2 := congrArg (fun t => D.add t (D.neg (D.mul a D.zero))) h
    simp only [D.add_assoc, D.add_neg] at h2
    rw [D.add_comm _ D.zero, D.zero_add] at h2
    exact h2.symm
  nsmul := @nsmulRec _ ⟨D.zero⟩ ⟨D.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨D.zero⟩ ⟨D.add⟩ ⟨D.neg⟩ (@nsmulRec _ ⟨D.zero⟩ ⟨D.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem nzd (D : IntDomainData) : letI := ring D; NoZeroDivisors D.carrier :=
  letI := ring D
  ⟨fun {a b} h => D.no_zero_div a b h⟩

theorem pow_eq (D : IntDomainData) (x : D.carrier) (n : Nat) :
    letI := ring D; domPow D x n = x ^ n := by
  let _ := ring D
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    change D.mul (domPow D x n) x = x ^ (n + 1)
    rw [ih, pow_succ]; rfl

section R
variable {R : Type} [CommRing R] [NoZeroDivisors R]

theorem fwd (k : Nat) (u v a b : R) (h1 : u ≠ 0 ∨ v ≠ 0) (h2 : a ≠ 0 ∨ b ≠ 0)
    (h : u * b = a * v) : ∃ l n : R, l ≠ 0 ∧ n ≠ 0 ∧
      l * (u ^ (k+1) * v) = n * (a ^ (k+1) * b) ∧ l * u ^ (k+2) = n * a ^ (k+2) ∧
      l * v ^ (k+2) = n * b ^ (k+2) := by
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := by simpa using h1
    have ha : a = 0 := by
      rw [zero_mul] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hv
    subst ha
    have hb : b ≠ 0 := by simpa using h2
    exact ⟨b ^ (k+2), v ^ (k+2), pow_ne_zero _ hb, pow_ne_zero _ hv, by simp, by simp,
      mul_comm _ _⟩
  · have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      have := (mul_eq_zero.1 h).resolve_left hu
      simp [this] at h2
    refine ⟨a ^ (k+2), u ^ (k+2), pow_ne_zero _ ha, pow_ne_zero _ hu, ?_, mul_comm _ _, ?_⟩
    · linear_combination (-(a ^ (k+1) * u ^ (k+1))) * h
    · rw [← mul_pow, ← mul_pow, h]

theorem bwd (k : Nat) (u v a b l n : R) (hl : l ≠ 0) (hn : n ≠ 0)
    (e1 : l * (u ^ (k+1) * v) = n * (a ^ (k+1) * b)) (e2 : l * u ^ (k+2) = n * a ^ (k+2)) :
    u * b = a * v := by
  by_cases hu : u = 0
  · subst hu
    have : a = 0 := by
      have h : n * a ^ (k+2) = 0 := by rw [← e2]; simp
      exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 h).resolve_left hn)
    simp [this]
  · have h : (l * u ^ (k+2)) * (u * b - a * v) = 0 := by
      linear_combination (-(u * a)) * e1 + (u * b) * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (mul_ne_zero hl (pow_ne_zero _ hu)))

theorem surj (k : Nat) (h01 : (1 : R) ≠ 0) (x y z : R) (h0 : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : y ^ (k+1) * z = x ^ (k+2)) : ∃ u v : R, (u ≠ 0 ∨ v ≠ 0) ∧ ∃ l n : R, l ≠ 0 ∧ n ≠ 0 ∧
      l * (u ^ (k+1) * v) = n * x ∧ l * u ^ (k+2) = n * y ∧ l * v ^ (k+2) = n * z := by
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      have : x ^ (k+2) = 0 := by rw [← h]; simp
      exact pow_eq_zero_iff (by omega) |>.1 this
    subst hx
    have hz : z ≠ 0 := by simpa using h0
    exact ⟨0, 1, Or.inr h01, z, 1, hz, h01, by simp, by simp, by simp⟩
  · exact ⟨y, x, Or.inl hy, 1, y ^ (k+1), h01, pow_ne_zero _ hy, by ring, by ring,
      by rw [h]; ring⟩
end R

theorem part1 (D : IntDomainData) (m : Nat) (hm : 2 ≤ m) :
      (∀ p : P1Point D, ∃ q : P2Point D,
        q.x = nuX D m p ∧ q.y = nuY D m p ∧ q.z = nuZ D m p ∧ OnCurveCm D m q) ∧
      (∀ (p1 p2 : P1Point D) (q1 q2 : P2Point D),
        q1.x = nuX D m p1 → q1.y = nuY D m p1 → q1.z = nuZ D m p1 →
        q2.x = nuX D m p2 → q2.y = nuY D m p2 → q2.z = nuZ D m p2 →
        (P1Eq D p1 p2 ↔ P2Eq D q1 q2)) ∧
      (∀ q : P2Point D, OnCurveCm D m q →
        ∃ (p : P1Point D) (qp : P2Point D),
          qp.x = nuX D m p ∧ qp.y = nuY D m p ∧ qp.z = nuZ D m p ∧ P2Eq D qp q) := by
  let _ := ring D
  have := nzd D
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hX : ∀ p : P1Point D, nuX D (k+2) p = p.u ^ (k+1) * p.v := fun p => by
    unfold nuX; rw [pow_eq]; rfl
  have hY : ∀ p : P1Point D, nuY D (k+2) p = p.u ^ (k+2) := fun p => pow_eq D _ _
  have hZ : ∀ p : P1Point D, nuZ D (k+2) p = p.v ^ (k+2) := fun p => pow_eq D _ _
  have hC : ∀ q : P2Point D, OnCurveCm D (k+2) q ↔ q.y ^ (k+1) * q.z = q.x ^ (k+2) := fun q => by
    unfold OnCurveCm; rw [pow_eq, pow_eq]; rfl
  have hnz : ∀ p : P1Point D, nuX D (k+2) p ≠ D.zero ∨ nuY D (k+2) p ≠ D.zero ∨
      nuZ D (k+2) p ≠ D.zero := fun p => by
    rw [hY, hZ]
    rcases p.nz with h | h
    · exact Or.inr (Or.inl (pow_ne_zero (M₀ := D.carrier) _ h))
    · exact Or.inr (Or.inr (pow_ne_zero (M₀ := D.carrier) _ h))
  refine ⟨fun p => ⟨⟨_, _, _, hnz p⟩, rfl, rfl, rfl, ?_⟩, ?_, ?_⟩
  · rw [hC]
    change nuY D (k+2) p ^ (k+1) * nuZ D (k+2) p = nuX D (k+2) p ^ (k+2)
    rw [hX, hY, hZ]; ring
  · intro p1 p2 q1 q2 a1 a2 a3 b1 b2 b3
    rw [hX] at a1 b1
    rw [hY] at a2 b2
    rw [hZ] at a3 b3
    unfold P1Eq P2Eq
    rw [a1, a2, a3, b1, b2, b3]
    constructor
    · intro h
      exact fwd k p1.u p1.v p2.u p2.v p1.nz p2.nz h
    · rintro ⟨l, n, hl, hn, e1, e2, -⟩
      exact bwd k p1.u p1.v p2.u p2.v l n hl hn e1 e2
  · intro q hq
    rw [hC] at hq
    obtain ⟨u, v, h, l, n, hl, hn, e1, e2, e3⟩ :=
      surj k (fun h => D.zero_ne_one h.symm) q.x q.y q.z q.nz hq
    refine ⟨⟨u, v, h⟩, ⟨_, _, _, hnz ⟨u, v, h⟩⟩, rfl, rfl, rfl, l, n, hl, hn, ?_, ?_, ?_⟩
    · change l * nuX D (k+2) ⟨u, v, h⟩ = n * q.x
      rw [hX]; exact e1
    · change l * nuY D (k+2) ⟨u, v, h⟩ = n * q.y
      rw [hY]; exact e2
    · change l * nuZ D (k+2) ⟨u, v, h⟩ = n * q.z
      rw [hZ]; exact e3

theorem inj_of {G H : AbGrp} (f : AbHom G H) (h : ∀ x, f.toFun x = H.zero → x = G.zero)
    (x y : G.carrier) (e : f.toFun x = f.toFun y) : x = y := by
  have h1 : G.add x (G.neg y) = G.zero := by
    apply h
    rw [f.map_add, e, ← f.map_add, G.add_neg, f.map_zero]
  calc x = G.add G.zero x := (G.zero_add x).symm
    _ = G.add x (G.add (G.neg y) y) := by
        rw [G.add_comm (G.neg y) y, G.add_neg, G.add_comm]
    _ = y := by rw [← G.add_assoc, h1, G.zero_add]

theorem iso_of {G H : AbGrp} (f : AbHom G H) (h : ∀ x, f.toFun x = H.zero → x = G.zero)
    (s : ∀ y, ∃ x, f.toFun x = y) : Nonempty (AbIso G H) := by
  choose g hg using s
  have hi := inj_of f h
  exact ⟨⟨f, ⟨g, hi _ _ (by rw [hg, f.map_zero]),
    fun x y => hi _ _ (by rw [hg, f.map_add, hg, hg])⟩, fun x => hi _ _ (hg _), hg⟩⟩

theorem part2 (E : AbGrp) (m : Nat) (hE : IsUniquelyDivisible E m)
    (D : ExcisionP2CmData E m) (d : Nat) (hd : 2 ≤ d) :
        (∀ i : Nat, i ≠ 2 * d → IsZeroAb (kunnethHc D d i)) ∧
        Nonempty (AbIso (kunnethHc D d (2 * d)) E) := by
  have z0 : IsZeroAb (D.Hc 0) := fun x => by
    obtain ⟨a, ha⟩ := (D.ex_0 x).1 ((D.ex_0E _).2 ⟨x, rfl⟩)
    exact ha.symm
  have z1 : IsZeroAb (D.Hc 1) := fun x => by
    obtain ⟨a, ha⟩ := (D.ex_1 x).1 rfl
    rw [← ha]; exact (D.ex_0C a).2 ⟨a, rfl⟩
  have z2 : IsZeroAb (D.Hc 2) := fun x => by
    have h : abNatMul E m (D.j2.toFun x) = E.zero := (D.ex_2E _).2 ⟨x, rfl⟩
    have h' : D.j2.toFun x = E.zero := hE.1 _ _ (h.trans (abNatMulHom E m).map_zero.symm)
    obtain ⟨a, ha⟩ := (D.ex_2 x).1 h'
    exact ha.symm
  have z3 : IsZeroAb (D.Hc 3) := fun x => by
    obtain ⟨a, ha⟩ := (D.ex_3 x).1 rfl
    rw [← ha]; exact (D.ex_2C a).2 (hE.2 a)
  constructor
  · intro i hi
    unfold kunnethHc
    split_ifs with h1 h2
    · have h4 : i - 2 * (d - 2) ≠ 4 := by omega
      generalize i - 2 * (d - 2) = k at h2 h4
      interval_cases k
      · exact z0
      · exact z1
      · exact z2
      · exact z3
      · exact absurd rfl h4
    · exact fun _ => rfl
    · exact fun _ => rfl
  · have e : kunnethHc D d (2 * d) = D.Hc 4 := by
      have h4 : 2 * d - 2 * (d - 2) = 4 := by omega
      unfold kunnethHc
      rw [if_pos (by omega), dif_pos (by omega)]
      congr 1
      exact Fin.ext h4
    rw [e]
    refine iso_of D.j4 (fun x hx => ?_) (fun y => (D.ex_4R y).1 rfl)
    obtain ⟨a, ha⟩ := (D.ex_4L x).1 hx
    exact ha.symm

end OMA.P232025

theorem OMA.solution : type_of% @OMA.S_mo_232025.main := by
  refine ⟨OMA.P232025.part1, fun E m _ hE D d hd => OMA.P232025.part2 E m hE D d hd, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨fun _ => (), rfl, fun _ _ => rfl⟩,
      ⟨fun _ => ⟨0, Nat.one_pos⟩, rfl, fun _ _ => rfl⟩,
      fun x => Subsingleton.elim (α := Fin 1) _ x, fun _ => rfl⟩⟩
  · rintro m hm ⟨f⟩
    have h : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ :=
      (f.left_inv ⟨0, by omega⟩).symm.trans (f.left_inv ⟨1, by omega⟩)
    have := congrArg Fin.val h
    simp at this
  · intro g m
    unfold OMA.S_mo_232025.curveB0c OMA.S_mo_232025.curveB1c
    by_cases hm : m = 0
    · rw [if_pos hm]
      exact ⟨fun h => absurd h.1 Nat.one_ne_zero, fun h => absurd (hm.symm.trans h.2) (by decide)⟩
    · rw [if_neg hm]
      exact ⟨fun ⟨_, h⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨rfl, by omega⟩⟩
