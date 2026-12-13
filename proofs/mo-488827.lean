import OMAStatements.S_mo_488827
import Mathlib

-- Problem: mo-488827
-- Upstream: https://mathoverflow.net/questions/488827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_488827
open OMA.S_mo_488827
variable {R : Type*} [CommRing R] (A : CoordDiffAlg R) (f g h : R)

def V (i : Fin 4) : R :=
  match i.val with
  | 0 => 2 * A.coord 0 * A.coord 1 * A.der 1 f + 2 * A.coord 1 * A.coord 2 * A.der 3 f
  | 1 => -2 * A.coord 0 * A.coord 1 * A.der 0 f - 2 * A.coord 1 * A.coord 2 * A.der 2 f
  | 2 => 2 * A.coord 1 * A.coord 2 * A.der 1 f + 2 * A.coord 2 * A.coord 3 * A.der 3 f
  | _ => -2 * A.coord 1 * A.coord 2 * A.der 0 f - 2 * A.coord 2 * A.coord 3 * A.der 2 f

lemma action : sklyaninBracket A f g = ∑ i, V A f i * A.der i g := by
  simp [Fin.sum_univ_succ, V, sklyaninBracket]
  ring

lemma skew : sklyaninBracket A f g = -sklyaninBracket A g f := by
  unfold sklyaninBracket
  ring

lemma leib : sklyaninBracket A f (g*h) =
    sklyaninBracket A f g * h + g * sklyaninBracket A f h := by
  simp only [action, A.der_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

lemma dneg (i : Fin 4) : A.der i (-f) = - A.der i f := by
  have z : A.der i 0 = 0 := by simpa using (A.der_add i 0 0).symm
  apply eq_neg_of_add_eq_zero_left
  rw [← A.der_add, neg_add_cancel, z]

lemma dtwo (i : Fin 4) : A.der i 2 = 0 := by
  have o : A.der i 1 = 0 := by simpa using (A.der_mul i 1 1).symm
  rw [← one_add_one_eq_two, A.der_add, o, zero_add]

def C (i : Fin 4) : R :=
  (-2 * A.coord 0 * A.coord 1 |> A.der i) * (A.der 0 f * A.der 1 g - A.der 1 f * A.der 0 g) +
  A.der i (-2 * A.coord 1 * A.coord 2) * (A.der 0 f * A.der 3 g - A.der 3 f * A.der 0 g) +
  A.der i (2 * A.coord 1 * A.coord 2) * (A.der 1 f * A.der 2 g - A.der 2 f * A.der 1 g) +
  A.der i (-2 * A.coord 2 * A.coord 3) * (A.der 2 f * A.der 3 g - A.der 3 f * A.der 2 g)

lemma diff (i : Fin 4) : A.der i (sklyaninBracket A f g) =
    C A f g i + sklyaninBracket A (A.der i f) g + sklyaninBracket A f (A.der i g) := by
  simp only [C, sklyaninBracket, sub_eq_add_neg, A.der_add, A.der_mul, dneg,
    A.der_comm i]
  ring

def T := ∑ i, V A f i * C A g h i

lemma cyc : T A f g h + T A g h f + T A h f g = 0 := by
  simp [T, Fin.sum_univ_succ, V, C, A.der_mul, dneg, dtwo, A.der_coord]
  ring

def H := ∑ i, V A f i * sklyaninBracket A g (A.der i h)

lemma symH : H A f g h = H A g f h := by
  simp only [H, action, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [A.der_comm i j, mul_left_comm]

lemma expandB : sklyaninBracket A f (sklyaninBracket A g h) =
    T A f g h - H A f h g + H A f g h := by
  rw [action, T, H, H, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [diff, skew A (A.der i g)]
  ring

lemma jac : sklyaninBracket A f (sklyaninBracket A g h) +
    sklyaninBracket A g (sklyaninBracket A h f) +
    sklyaninBracket A h (sklyaninBracket A f g) = 0 := by
  rw [expandB, expandB A g, expandB A h, symH A f h, symH A f g, symH A g h]
  linear_combination cyc A f g h
variable {k : Type*} [CommRing k]
lemma coc0 (u v : DbPlus k) (j : Fin 4) : (u.bracket v).cobracket 0 j =
          DbPlus.adTensor u v.cobracket 0 j - DbPlus.adTensor v u.cobracket 0 j := by
  fin_cases j <;> simp [DbPlus.cobracket, DbPlus.adTensor, sum4, DbPlus.coord, DbPlus.basis, DbPlus.bracket] <;> ring
lemma coc1 (u v : DbPlus k) (j : Fin 4) : (u.bracket v).cobracket 1 j =
          DbPlus.adTensor u v.cobracket 1 j - DbPlus.adTensor v u.cobracket 1 j := by
  fin_cases j <;> simp [DbPlus.cobracket, DbPlus.adTensor, sum4, DbPlus.coord, DbPlus.basis, DbPlus.bracket] <;> ring
lemma coc2 (u v : DbPlus k) (j : Fin 4) : (u.bracket v).cobracket 2 j =
          DbPlus.adTensor u v.cobracket 2 j - DbPlus.adTensor v u.cobracket 2 j := by
  fin_cases j <;> simp [DbPlus.cobracket, DbPlus.adTensor, sum4, DbPlus.coord, DbPlus.basis, DbPlus.bracket] <;> ring
lemma coc3 (u v : DbPlus k) (j : Fin 4) : (u.bracket v).cobracket 3 j =
          DbPlus.adTensor u v.cobracket 3 j - DbPlus.adTensor v u.cobracket 3 j := by
  fin_cases j <;> simp [DbPlus.cobracket, DbPlus.adTensor, sum4, DbPlus.coord, DbPlus.basis, DbPlus.bracket] <;> ring
lemma mult0 (g h : Mat2 k) (j : Fin 4) : sum4 (fun p => sum4 (fun q =>
        mulJacL h 0 p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g 0 p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) 0 j := by
  fin_cases j <;> simp [sum4, mulJacL, mulJacR, sklyaninPi, Mat2.mul] <;> ring
lemma mult1 (g h : Mat2 k) (j : Fin 4) : sum4 (fun p => sum4 (fun q =>
        mulJacL h 1 p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g 1 p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) 1 j := by
  fin_cases j <;> simp [sum4, mulJacL, mulJacR, sklyaninPi, Mat2.mul] <;> ring
lemma mult2 (g h : Mat2 k) (j : Fin 4) : sum4 (fun p => sum4 (fun q =>
        mulJacL h 2 p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g 2 p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) 2 j := by
  fin_cases j <;> simp [sum4, mulJacL, mulJacR, sklyaninPi, Mat2.mul] <;> ring
lemma mult3 (g h : Mat2 k) (j : Fin 4) : sum4 (fun p => sum4 (fun q =>
        mulJacL h 3 p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g 3 p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) 3 j := by
  fin_cases j <;> simp [sum4, mulJacL, mulJacR, sklyaninPi, Mat2.mul] <;> ring

lemma geq {g h : GL2 k} (e : g.mat = h.mat) : g = h := by
  have t := g.det_mul_inv
  rw [e] at t
  have q : g.detInv = h.detInv := by
    calc
      _ = g.detInv * (h.mat.det * h.detInv) := by rw [h.det_mul_inv, mul_one]
      _ = h.mat.det * g.detInv * h.detInv := by ring
      _ = _ := by rw [t, one_mul]
  cases g
  cases h
  congr

lemma assocG (g h l : GL2 k) : (g.mul h).mul l = g.mul (h.mul l) := by
  apply geq
  simp only [GL2.mul, Mat2.mul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma idG (g : GL2 k) : GL2.one.mul g = g ∧ g.mul GL2.one = g := by
  constructor <;> apply geq <;> simp [GL2.mul, GL2.one, Mat2.mul, Mat2.one]

lemma invG (g : GL2 k) : g.inv.mul g = GL2.one ∧ g.mul g.inv = GL2.one := by
  have t := g.det_mul_inv
  unfold Mat2.det at t
  constructor <;> apply geq <;>
    simp only [GL2.inv, GL2.mul, GL2.one, Mat2.one, Mat2.mul, Mat2.mk.injEq] <;>
    exact ⟨by linear_combination t, by ring, by ring, by linear_combination t⟩

lemma factor (g : GL2 k) (s : k) (hs : g.mat.d * s = 1) :
    ∃ p m : GL2 k, p.mat.c = 0 ∧ p.mat.d = 1 ∧ m.mat.a = 1 ∧ m.mat.b = 0 ∧
      p.mul m = g ∧ ∀ x y : GL2 k, x.mat.c = 0 → x.mat.d = 1 →
        y.mat.a = 1 → y.mat.b = 0 → x.mul y = g → x = p ∧ y = m := by
  let m : GL2 k := ⟨⟨1, 0, g.mat.c, g.mat.d⟩, s, by simp [Mat2.det, hs]⟩
  refine ⟨g.mul m.inv, m, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [GL2.mul, Mat2.mul, GL2.inv, m]
    ring
  · simp [GL2.mul, Mat2.mul, GL2.inv, m, hs]
  · rw [assocG, (invG m).1, (idG g).2]
  · intro x y xc xd ya yb e
    have ey : y = m := by
      apply geq
      have c := congrArg (fun z : GL2 k => z.mat.c) e
      have d := congrArg (fun z : GL2 k => z.mat.d) e
      simp [GL2.mul, Mat2.mul, xc, xd] at c d
      change y.mat = ⟨1, 0, g.mat.c, g.mat.d⟩
      rw [← ya, ← yb, ← c, ← d]
    subst y
    exact ⟨by rw [← e, assocG, (invG m).2, (idG x).2], rfl⟩

lemma lin (u : DbPlus k) (i j : Fin 4) :
    sklyaninLinAtId u.toMat2 i j = cobracketOnMat2 u i j := by
  fin_cases i <;> fin_cases j <;>
    simp [sklyaninLinAtId, cobracketOnMat2, DbPlus.toMat2, DbPlus.cobracket] <;> ring

lemma ideals (g : Mat2 k) (i j : Fin 4) :
    (g.c = 0 → g.d = 1 → (i.1 ≥ 2 ∨ j.1 ≥ 2) → sklyaninPi g i j = 0) ∧
    (g.a = 1 → g.b = 0 → (i.1 ≤ 1 ∨ j.1 ≤ 1) → sklyaninPi g i j = 0) := by
  fin_cases i <;> fin_cases j <;> simp +contextual [sklyaninPi]

end OMA.Aux_mo_488827

open OMA.S_mo_488827 OMA.Aux_mo_488827

theorem OMA.solution : type_of% @OMA.S_mo_488827.main := by
  refine ⟨?_, fun _ _ => ⟨assocG, idG, invG⟩,
    fun _ _ A f g h => ⟨skew A f h, leib A f g h, jac A f g h⟩, ?_, fun _ _ => lin, ?_⟩
  · intro k _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp only [DbPlus.bracket, DbPlus.neg, DbPlus.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · intro u v w
      simp only [DbPlus.bracket, DbPlus.add, DbPlus.zero, DbPlus.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · intro u v w
      simp only [DbPlus.pairing, DbPlus.bracket]
      exact ⟨by ring, by ring⟩
    · intro u v i j
      fin_cases i
      · exact coc0 u v j
      · exact coc1 u v j
      · exact coc2 u v j
      · exact coc3 u v j
    · intro u v
      simp only [DbPlus.bracket, DbPlus.toMat2, Mat2.bracket, Mat2.mul, Mat2.trace,
        DbPlus.pairing, Mat2.mk.injEq]
      exact ⟨⟨by ring, by ring, by ring, by ring⟩, by ring⟩
    · intro s hs
      constructor
      · intro u
        change DbPlus.mk (s * (2 * u.h)) (s * (2 * u.e)) (- -u.hStar) u.eStar = u
        rw [← mul_assoc, ← mul_assoc, mul_comm s, hs, one_mul, one_mul, neg_neg]
      · intro X
        change Mat2.mk (2 * (s * X.a)) (2 * (s * X.b)) X.c (- -X.d) = X
        rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul, neg_neg]
  · intro k _ g h i j
    fin_cases i
    · exact mult0 g h j
    · exact mult1 g h j
    · exact mult2 g h j
    · exact mult3 g h j
  · intro k _
    refine ⟨?_, ?_, ideals, factor⟩
    · intro g h gc gd hc hd
      have t := g.det_mul_inv
      simp [Mat2.det, gc, gd] at t
      simp [GL2.mul, Mat2.mul, GL2.inv, gc, gd, hc, hd, mul_comm g.detInv, t]
    · intro g h ga gb ha hb
      have t := g.det_mul_inv
      simp [Mat2.det, ga, gb] at t
      simp [GL2.mul, Mat2.mul, GL2.inv, ga, gb, ha, hb, mul_comm g.detInv, t]
