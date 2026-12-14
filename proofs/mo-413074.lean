import OMAStatements.S_mo_413074
import Mathlib

-- Problem: mo-413074
-- Upstream: https://mathoverflow.net/questions/413074
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


namespace OMA.Aux_mo_413074
open OMA.S_mo_413074 Finset
variable {p : ℕ} [Fact p.Prime]

lemma ac (x : ZMod p) : addChar x = ZMod.stdAddChar x := by
  simpa [addChar] using (ZMod.stdAddChar_coe (N := p) (x.val : ℤ)).symm

lemma plus (x y : ZMod p) : addChar (x+y) = addChar x * addChar y := by
  simp only [ac, AddChar.map_add_eq_mul]

lemma pair (x y : ZMod p) : star (addChar x) * addChar y = addChar (-x+y) := by
  rw [plus, ac, ac, ac, AddChar.map_neg_eq_conj]
  rfl

lemma orth (x : ZMod p) : ∑ i, addChar (i*x) = if x = 0 then (p : ℂ) else 0 := by
  simpa only [ac, ZMod.card, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar p)

lemma rep (l : ZMod p) (u v : Heis p) :
    schrod l (hMul u v) = schrod l u * schrod l v := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (i+u.1)]
  · simp only [schrod, Matrix.of_apply, hMul, if_true, ← add_assoc]
    split <;> simp only [mul_zero, ← plus]
    congr 1
    ring
  · intro k _ hk
    simp [schrod, hk]
  · simp

lemma scalar (a b : ZMod p) (u v : Heis p) :
    char1D a b (hMul u v) = char1D a b u * char1D a b v := by
  unfold char1D
  rw [← plus]
  congr 1
  simp only [hMul]
  ring

lemma swap {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommMonoid M]
    (s : Finset I) (F : I → J → K → M) :
    ∑ i ∈ s, ∑ j, ∑ k, F i j k = ∑ j, ∑ k, ∑ i ∈ s, F i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma cm (f g : Heis p → ℂ) (l : ZMod p) :
    fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l := by
  unfold fourierSchrod conv
  simp only [sum_smul, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [swap]
  simp [ite_smul, rep, smul_smul, mul_comm]
  rw [sum_comm]

lemma cs (f g : Heis p → ℂ) (a b : ZMod p) :
    fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b := by
  unfold fourier1D conv
  simp only [sum_mul, mul_sum]
  rw [swap]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, scalar]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma az : addChar (0 : ZMod p) = 1 := by simp [ac]

lemma sk (u v : Heis p) :
    ∑ a, ∑ b, star (char1D a b u) * char1D a b v =
    (if v.1-u.1 = 0 then (p : ℂ) else 0) *
    (if v.2.1-u.2.1 = 0 then (p : ℂ) else 0) := by
  rw [← orth, ← orth, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold char1D
  rw [pair, ← plus]
  congr 1
  ring

lemma mk (u v : Heis p) (l : ZMod p) (hl : l ≠ 0) :
    Matrix.trace ((schrod l u).conjTranspose * schrod l v) =
    if u.1 = v.1 ∧ u.2.1 = v.2.1 then
      addChar (l*(v.2.2-u.2.2)) * (p : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_comm]
  by_cases hx : u.1 = v.1
  · have e : (∑ i, ∑ j, star (schrod l u i j) * schrod l v i j) =
        addChar (l*(v.2.2-u.2.2)) * ∑ i, addChar (i*(l*(v.2.1-u.2.1))) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (i+u.1)]
      · simp only [schrod, Matrix.of_apply, hx, if_true, pair, ← plus]
        congr 1
        ring
      · intro j _ hj
        simp [schrod, hj]
      · simp
    rw [e, orth]
    simp [hx, hl, sub_eq_zero, eq_comm, mul_ite]
  · rw [if_neg (fun h => hx h.1)]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    simp only [schrod, Matrix.of_apply]
    split_ifs with h k
    · exact (hx (add_left_cancel (h.symm.trans k))).elim
    all_goals simp

lemma rest (z : ZMod p) :
    ∑ l ∈ univ.filter (· ≠ 0), addChar (l*z) =
      (if z = 0 then (p : ℂ) else 0) - 1 := by
  have e : univ.filter (fun l : ZMod p => l ≠ 0) = univ.erase 0 := by ext; simp
  rw [← orth, e, sum_erase_eq_sub (mem_univ _)]
  simp [az]

lemma kernel (u v : Heis p) :
    (1 / (p : ℂ)^3) * (∑ a, ∑ b, star (char1D a b u) * char1D a b v) +
    (1 / (p : ℂ)^2) * (∑ l ∈ univ.filter (· ≠ 0),
      Matrix.trace ((schrod l u).conjTranspose * schrod l v)) =
    if u = v then 1 else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [sk, sum_congr rfl (fun l hl => mk u v l (mem_filter.mp hl).2)]
  by_cases hx : u.1 = v.1
  · by_cases hy : u.2.1 = v.2.1
    · simp only [hx, hy, sub_self, if_true, and_self, ← sum_mul, rest,
        Prod.ext_iff, true_and, sub_eq_zero]
      by_cases hz : u.2.2 = v.2.2
      · simp only [hz, if_true]
        field_simp
        ring
      · simp only [if_neg hz, if_neg (Ne.symm hz)]
        field_simp
        ring
    · simp [hx, hy, sub_eq_zero, Ne.symm hy, Prod.ext_iff]
  · simp [hx, sub_eq_zero, Ne.symm hx, Prod.ext_iff]

lemma plank (f g : Heis p → ℂ) :
    ∑ x, star (f x) * g x =
    (1 / (p : ℂ)^3) * (∑ a, ∑ b, star (fourier1D f a b) * fourier1D g a b) +
    (1 / (p : ℂ)^2) * (∑ l ∈ univ.filter (· ≠ 0),
      Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l)) := by
  have s (a b : ZMod p) : star (fourier1D f a b) * fourier1D g a b =
      ∑ u, ∑ v, (star (f u) * g v) * (star (char1D a b u) * char1D a b v) := by
    unfold fourier1D
    rw [star_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, star_mul]
    exact sum_congr rfl fun v _ => by ring
  have m (l : ZMod p) :
      Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
      ∑ u, ∑ v, (star (f u) * g v) *
        Matrix.trace ((schrod l u).conjTranspose * schrod l v) := by
    unfold fourierSchrod
    rw [Matrix.conjTranspose_sum, sum_mul, Matrix.trace_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, Matrix.trace_sum]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, mul_assoc]
    exact sum_congr rfl fun v _ => by ring
  simp_rw [s, m]
  conv_rhs =>
    lhs
    rhs
    arg 2
    ext a
    rw [swap]
  rw [swap, swap (univ.filter (fun l : ZMod p => l ≠ 0))]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [← sum_ite_eq (s := univ) u (fun v => star (f u) * g v) |>.trans (if_pos (mem_univ u))]
  refine sum_congr rfl fun v _ => ?_
  simp only [← mul_sum]
  have h : (if u = v then star (f u) * g v else 0) =
      star (f u) * g v * (if u = v then (1 : ℂ) else 0) := by
    split <;> simp
  rw [h, ← kernel]
  ring

def delta (u x : Heis p) : ℂ := if x = u then 1 else 0

lemma point (u v x : Heis p) :
    conv (delta u) (delta v) x = delta (hMul u v) x := by
  unfold conv
  rw [sum_eq_single u]
  · rw [sum_eq_single v]
    · simp [delta, eq_comm]
    · intro w _ hw
      simp [delta, hw]
    · simp
  · intro w _ hw
    simp [delta, hw]
  · simp

end OMA.Aux_mo_413074

open OMA.S_mo_413074 OMA.Aux_mo_413074

theorem OMA.solution : type_of% @OMA.S_mo_413074.main := by
  intro p hp
  refine ⟨cs, cm, plank, ?_⟩
  intro R inst Φ inj hom
  let u : Heis p := (1,0,0)
  let v : Heis p := (0,1,0)
  have e : conv (delta u) (delta v) = conv (delta v) (delta u) := by
    apply inj
    rw [hom, hom, mul_comm]
  have h := congrFun e (hMul u v)
  rw [point, point] at h
  simp [delta, hMul, u, v] at h
