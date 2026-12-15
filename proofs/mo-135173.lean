import OMAStatements.S_mo_135173
import Mathlib

-- Problem: mo-135173
-- Upstream: https://mathoverflow.net/questions/135173
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_135173
open OMA.S_mo_135173
variable {K : Type} [Field K] {n : ℕ}
abbrev V (n : ℕ) (K : Type) := Fin n → K
abbrev Law (n : ℕ) (K : Type) := Fin n → Fin n → Fin n → K

lemma fs (f : Fin n → K) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

def D (c : Law n K) (i j l m : Fin n) := ∑ r, c i j r * c r l m

lemma cycleD {c : Law n K} (hc : IsLieLaw c) (i j l m : Fin n) :
    D c i j l m + D c j l i m + D c l i j m = 0 := by
  simpa only [jacobi, fs, Finset.sum_add_distrib, D] using hc.2 i j l m

def tri (x y z : V n K) (F : Law n K) :=
  ∑ p, ∑ q, ∑ t, x p * y q * z t * F p q t

lemma rot (x y z : V n K) (F : Law n K) :
    tri y z x F = tri x y z (fun p q t => F q t p) := by
  unfold tri
  conv_lhs =>
    enter [2, q]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun t _ => ?_
  ring

variable (g h : Fin n → V n K) (c : Law n K)

lemma collapse (hg : matMul h g = matId) (i j a : Fin n) :
    ∑ r, glAct g h c i j r * g r a =
      ∑ p, ∑ q, g i p * g j q * c p q a := by
  have H (b : Fin n) : ∑ r, h b r * g r a = if b = a then 1 else 0 := by
    simpa only [matMul, matId, fs] using congrFun (congrFun hg b) a
  simp only [glAct, fs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  simp [mul_assoc, ← Finset.mul_sum, H]

lemma transD (hg : matMul h g = matId) (i j l m : Fin n) :
    D (glAct g h c) i j l m =
      tri (g i) (g j) (g l) (fun p q t => ∑ b, D c p q t b * h b m) := by
  unfold D tri
  conv_lhs =>
    enter [2, r, 2]
    unfold glAct
  simp only [fs, Finset.mul_sum]
  rw [Finset.sum_comm]
  have E (a : Fin n) :
      ∑ r, ∑ t, ∑ b, glAct g h c i j r * (g r a * g l t * c a t b * h b m) =
      ∑ p, ∑ q, ∑ t, ∑ b, g i p * g j q * g l t * (c p q a * c a t b * h b m) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    conv_lhs =>
      enter [2, r]
      rw [← mul_assoc]
    rw [← Finset.sum_mul, collapse g h c hg]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [E]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum]

lemma altOf (h2 : (2 : K) ≠ 0) (hs : ∀ i j k, c i j k + c j i k = 0) :
    IsAlt c := by
  refine ⟨fun i k => ?_, hs⟩
  exact (mul_eq_zero.mp ((two_mul _).trans (hs i i k))).resolve_left h2

lemma changeLaw (h2 : (2 : K) ≠ 0) (hc : IsLieLaw c) (hg : matMul h g = matId) :
    IsLieLaw (glAct g h c) := by
  constructor
  · apply altOf _ h2
    intro i j k
    simp only [glAct, fs]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    apply Finset.sum_eq_zero
    intro r _
    rw [eq_neg_of_add_eq_zero_left (hc.1.2 q p r)]
    ring
  intro i j l m
  simp only [jacobi, fs, Finset.sum_add_distrib]
  change D (glAct g h c) i j l m + D (glAct g h c) j l i m + D (glAct g h c) l i j m = 0
  simp only [transD g h c hg]
  rw [rot (g i) (g j) (g l), rot (g j) (g l) (g i), rot (g i) (g j) (g l)]
  simp only [tri, ← Finset.sum_add_distrib, ← mul_add, ← add_mul, cycleD hc,
    zero_mul, mul_zero, Finset.sum_const_zero]

def E (c : Law n K) (f : Fin n → V n K) (i j l m : Fin n) :=
  ∑ r, (ceCoboundary c f i j r * c r l m + c i j r * ceCoboundary c f r l m)

lemma expandE (f : Fin n → V n K) (i j l m : Fin n) :
    E c f i j l m = ∑ a, (f i a * D c a j l m + f j a * D c i a l m +
      f l a * D c i j a m - D c i j l a * f a m) := by
  have H : ∑ r, ∑ a, c i j a * f a r * c r l m =
      ∑ r, ∑ a, c i j r * (f r a * c a l m) := by
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp only [E, ceCoboundary, fs, Finset.sum_mul, Finset.mul_sum, add_mul, sub_mul,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, H]
  unfold D
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs =>
    arg 1
    arg 1
    arg 1
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 1
    arg 1
    arg 2
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 1
    arg 2
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_comm]
  ring

lemma coc (h2 : (2 : K) ≠ 0) (hc : IsLieLaw c) (f : Fin n → V n K) :
    IsTwoCocycle c (ceCoboundary c f) := by
  constructor
  · apply altOf _ h2
    intro i j k
    simp only [ceCoboundary, fs, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r _
    linear_combination f i r * hc.1.2 r j k + f j r * hc.1.2 i r k -
      f r k * hc.1.2 i j r
  intro i j l m
  unfold ceTwoCoboundary
  rw [fs, Finset.sum_add_distrib, Finset.sum_add_distrib]
  change E c f i j l m + E c f j l i m + E c f l i j m = 0
  simp only [expandE, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a _
  linear_combination f i a * cycleD hc a j l m + f j a * cycleD hc i a l m +
    f l a * cycleD hc i j a m - f a m * cycleD hc i j l a

lemma three (f : Fin 3 → K) : finSum f = f 0 + f 1 + f 2 := by
  rw [fs, Fin.sum_univ_three]

lemma table : so3Law (K := K) =
    ![![![0,0,0], ![0,0,1], ![0,-1,0]],
      ![![0,0,-1], ![0,0,0], ![1,0,0]],
      ![![0,1,0], ![-1,0,0], ![0,0,0]]] := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma soAlt : IsAlt (so3Law (K := K)) := by
  constructor
  · intro i k
    fin_cases i <;> fin_cases k <;> rfl
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [table]

lemma soJ (i j l : Fin 3) : ∀ m, jacobi (so3Law (K := K)) i j l m = 0 := by
  intro m
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [jacobi, three, table]

lemma soK (i j : Fin 3) :
    OMA.S_mo_135173.killingForm (so3Law (K := K)) i j = if i = j then (-2 : K) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_135173.killingForm, three, table] <;> ring

lemma rigid (h2 : (2 : K) ≠ 0) : IsInfinitesimallyRigid (so3Law (K := K)) := by
  intro w hw
  have H (m : Fin 3) := hw.2 0 1 2 m
  have A := H 0
  have B := H 1
  have C := H 2
  simp [ceTwoCoboundary, three, table, hw.1.1] at A B C
  have a : w 0 1 1 = w 2 0 2 := by linear_combination A
  have b : w 0 1 0 = w 1 2 2 := by linear_combination -B
  have d : w 2 0 0 = w 1 2 1 := by linear_combination C
  have symmW (i j k : Fin 3) := eq_neg_of_add_eq_zero_left (hw.1.2 i j k)
  let s := (w 1 2 0 + w 2 0 1 + w 0 1 2) / 2
  let f : Fin 3 → V 3 K :=
    ![![s - w 1 2 0 / 2, -w 1 2 1 / 2, -w 1 2 2 / 2],
      ![-w 2 0 0 / 2, s - w 2 0 1 / 2, -w 2 0 2 / 2],
      ![-w 0 1 0 / 2, -w 0 1 1 / 2, s - w 0 1 2 / 2]]
  refine ⟨f, ?_⟩
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ceCoboundary, three, table, f, hw.1.1,
      symmW 1 0,
      symmW 2 1,
      symmW 0 2, a, b, d] <;> (try unfold s) <;> field_simp <;> ring

end OMA.Aux_mo_135173

open OMA.Aux_mo_135173 in
theorem OMA.solution : type_of% @OMA.S_mo_135173.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K _ h2 n c hc
    exact ⟨fun g h _ hg => changeLaw g h c h2 hc hg, coc c h2 hc⟩
  · intro K _ h2
    exact ⟨⟨soAlt, soJ⟩, soK, rigid h2⟩
  · intro X I U m C O cover irr nonempty disj
    choose x hx using fun a => (nonempty a).1
    choose k hk using fun a => cover (x a)
    refine ⟨k, ?_⟩
    intro a b hab
    obtain ⟨y, _, ha, hb⟩ := irr (k a) (O a) (O b) (nonempty a).2 (nonempty b).2
      ⟨x a, hk a, hx a⟩ ⟨x b, hab.symm ▸ hk b, hx b⟩
    exact disj a b y ha hb
  · intro I m h
    choose f hf using h
    have (n : ℕ) : Countable (I n) := (hf n).countable
    exact Countable.exists_injective_nat _
  exact Countable.exists_injective_nat _
