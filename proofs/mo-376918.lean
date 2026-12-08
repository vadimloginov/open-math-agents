import OMAStatements.S_mo_376918
import Mathlib

-- Problem: mo-376918
-- Upstream: https://mathoverflow.net/questions/376918
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux376918

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
  [IsScalarTower ℝ A A] [IsCommJordan A]

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
theorem J (a b c y : A) :
    a * ((b * c) * y) + b * ((c * a) * y) + c * ((a * b) * y) =
      (b * c) * (a * y) + (c * a) * (b * y) + (a * b) * (c * y) := by
  have h := congrArg (fun f => f y) (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c)
  have e1 : ∀ f g : AddMonoid.End A, (f * g) y = f (g y) := fun _ _ => rfl
  have e2 : ∀ f g : AddMonoid.End A, (f + g) y = f y + g y := fun _ _ => rfl
  have e3 : ∀ f g : AddMonoid.End A, (f - g) y = f y - g y := fun _ _ => rfl
  have e4 : ∀ (u v : A), AddMonoid.End.mulLeft u v = u * v := fun _ _ => rfl
  simp only [Ring.lie_def, two_nsmul, e1, e2, e3, AddMonoid.End.zero_apply] at h
  simp only [e4] at h
  have h2 : (2:ℝ) • ((a * ((b * c) * y) + b * ((c * a) * y) + c * ((a * b) * y)) -
      ((b * c) * (a * y) + (c * a) * (b * y) + (a * b) * (c * y))) = 0 := by
    rw [two_smul, ← h]; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
/-- Orthogonal idempotents give commuting multiplication operators. -/
theorem comm_orth {c d : A} (hc : c * c = c) (hcd : c * d = 0) (y : A) :
    d * (c * y) = c * (d * y) := by
  have h := J c c d y
  rw [hc, hcd, mul_comm d c, hcd] at h
  simpa [zero_mul] using h

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
theorem cubic {c : A} (hc : c * c = c) (y : A) :
    c * (c * (c * y)) + c * (c * (c * y)) + c * y = c * (c * y) + c * (c * y) + c * (c * y) := by
  have h := J c c y c
  simp only [hc, mul_comm (c * y) c, mul_comm y c] at h
  exact h

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
theorem half {c d : A} (hc : c * c = c) (hcd : c * d = 0) (y : A) :
    c * (c * (d * y)) + c * (c * (d * y)) = c * (d * y) := by
  have hdc : d * c = 0 := by rw [mul_comm]; exact hcd
  have h := J c d y c
  have k1 : d * (c * (c * y)) = c * (c * (d * y)) := by
    rw [comm_orth hc hcd, comm_orth hc hcd]
  simp only [hc, hcd, hdc, mul_comm (c * y) c, mul_comm (d * y) c, mul_comm y c, k1, zero_mul,
    mul_zero, add_zero] at h
  exact h


omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [IsCommJordan A] in
theorem four_eq_zero {t : A} (h : t + t + t + t = 0) : t = 0 := by
  have h4 : (4:ℝ) • t = 0 := by
    rw [show (4:ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]; exact h
  exact (smul_eq_zero.mp h4).resolve_left (by norm_num)

section Frame

variable {r : ℕ} {c : Fin r → A} (hid : ∀ k, c k * c k = c k)
  (hor : ∀ i j, i ≠ j → c i * c j = 0)
include hid hor

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
theorem ccomm (a b : Fin r) (y : A) : c a * (c b * y) = c b * (c a * y) := by
  by_cases h : a = b
  · subst h; rfl
  · exact comm_orth (hid b) (hor b a (Ne.symm h)) y

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
theorem triple {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y : A) :
    c i * (c j * (c k * y)) = 0 := by
  have hd : (c i + c j) * (c i + c j) = c i + c j := by
    rw [add_mul, mul_add, mul_add, hid, hid, hor i j hij, hor j i (Ne.symm hij)]; abel
  have hdk : (c i + c j) * c k = 0 := by rw [add_mul, hor i k hik, hor j k hjk, add_zero]
  have h := half hd hdk y
  have ha := half (hid i) (hor i k hik) y
  have hb := half (hid j) (hor j k hjk) y
  have hc := ccomm hid hor j i (c k * y)
  simp only [add_mul, mul_add, hc] at h
  apply four_eq_zero
  calc c i * (c j * (c k * y)) + c i * (c j * (c k * y)) + c i * (c j * (c k * y)) +
        c i * (c j * (c k * y))
      = (c i * (c i * (c k * y)) + c i * (c j * (c k * y)) +
          (c i * (c j * (c k * y)) + c j * (c j * (c k * y))) +
          (c i * (c i * (c k * y)) + c i * (c j * (c k * y)) +
          (c i * (c j * (c k * y)) + c j * (c j * (c k * y))))) -
        (c i * (c i * (c k * y)) + c i * (c i * (c k * y))) -
        (c j * (c j * (c k * y)) + c j * (c j * (c k * y))) := by abel
    _ = 0 := by rw [h, ha, hb]; abel

/-- The Peirce components. -/
def W (c : Fin r → A) (y : A) (i j : Fin r) : A :=
  c i * (c j * y) + c i * (c j * y) - if i = j then c i * y else 0

omit [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [IsCommJordan A] hid hor in
theorem W_sum {e : A} (he : ∀ y, e * y = y) (hsum : ∑ k, c k = e) (y : A) :
    y = ∑ i, ∑ j, W c y i j := by
  have hrow : ∀ i, ∑ j, W c y i j = c i * y := by
    intro i
    simp only [W, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, he]; abel
  simp only [hrow]
  rw [← Finset.sum_mul, hsum, he]

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
theorem W_eig (y : A) (i j k : Fin r) :
    c k * W c y i j =
      (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • W c y i j := by
  have hhalf : ∀ t : A, (1 / 2 : ℝ) • (t + t) = t := by
    intro t; rw [← two_smul ℝ t, smul_smul]; norm_num
  by_cases hij : i = j
  · subst hij
    by_cases hki : k = i
    · subst hki
      have hcoef : (((if k = k then 1 else 0) + (if k = k then 1 else 0)) / 2 : ℝ) = 1 := by
        norm_num
      rw [hcoef, one_smul]
      have hcub := cubic (hid k) y
      simp only [W, ↓reduceIte, mul_sub, mul_add]
      calc c k * (c k * (c k * y)) + c k * (c k * (c k * y)) - c k * (c k * y)
          = (c k * (c k * (c k * y)) + c k * (c k * (c k * y)) + c k * y) - c k * (c k * y)
            - c k * y := by abel
        _ = _ := by rw [hcub]; abel
    · have hcoef : (((if k = i then 1 else 0) + (if k = i then 1 else 0)) / 2 : ℝ) = 0 := by
        simp [hki]
      rw [hcoef, zero_smul]
      have h1 : c k * (c i * (c i * y)) = c i * (c i * (c k * y)) := by
        rw [ccomm hid hor k i, ccomm hid hor k i]
      have h2 : c k * (c i * y) = c i * (c k * y) := ccomm hid hor k i y
      have hh := half (hid i) (hor i k (Ne.symm hki)) y
      simp only [W, ↓reduceIte, mul_sub, mul_add, h1, h2, hh, sub_self]
  · by_cases hki : k = i
    · subst hki
      have hcoef : (((if k = k then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) = 1 / 2 := by
        simp [hij]
      rw [hcoef]
      have hh := half (hid k) (hor k j hij) y
      simp only [W, if_neg hij, sub_zero, mul_add, hh, hhalf]
    · by_cases hkj : k = j
      · subst hkj
        have hcoef : (((if k = i then 1 else 0) + (if k = k then 1 else 0)) / 2 : ℝ) = 1 / 2 := by
          simp [hki]
        rw [hcoef]
        have h1 : c k * (c i * (c k * y)) = c k * (c k * (c i * y)) := by
          rw [ccomm hid hor i k]
        have hh := half (hid k) (hor k i hki) y
        have h2 : c k * (c i * y) = c i * (c k * y) := ccomm hid hor k i y
        simp only [W, if_neg hij, sub_zero, mul_add, h1, hh, h2, hhalf]
      · have hcoef : (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) = 0 := by
          simp [hki, hkj]
        rw [hcoef, zero_smul]
        have h1 : c k * (c i * (c j * y)) = 0 := by
          rw [ccomm hid hor k i, ccomm hid hor k j]
          exact triple hid hor hij (Ne.symm hki) (Ne.symm hkj) y
        simp only [W, if_neg hij, sub_zero, mul_add, h1, add_zero]

omit [SMulCommClass ℝ A A] [IsCommJordan A] hid hor in
theorem x_mul (lam : Fin r → ℝ) {x : A} (hx : x = ∑ k, lam k • c k) (z : A) :
    x * z = ∑ k, lam k • (c k * z) := by
  rw [hx, Finset.sum_mul]; simp only [smul_mul_assoc]

omit [SMulCommClass ℝ A A] [IsCommJordan A] hid hor in
theorem claim2 (lam : Fin r → ℝ) {x : A} (hx : x = ∑ k, lam k • c k) (i j : Fin r) (w : A)
    (hw : ∀ k, c k * w = (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w) :
    x * w = ((lam i + lam j) / 2) • w := by
  rw [x_mul lam hx]
  simp only [hw, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_div_assoc', mul_add, mul_ite, mul_one, mul_zero, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem x_comm (lam : Fin r → ℝ) {x : A} (hx : x = ∑ k, lam k • c k) (a : Fin r) (z : A) :
    x * (c a * z) = c a * (x * z) := by
  rw [x_mul lam hx, x_mul lam hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ccomm hid hor k a]

theorem W_x (lam : Fin r → ℝ) {x : A} (hx : x = ∑ k, lam k • c k) (y : A) (i j : Fin r) :
    W c (x * y) i j = x * W c y i j := by
  simp only [W, mul_sub, mul_add, x_comm hid hor lam hx]
  split_ifs <;> simp [x_comm hid hor lam hx]

omit [IsScalarTower ℝ A A] [IsCommJordan A] hid hor in
theorem W_smul (μ : ℝ) (y : A) (i j : Fin r) : W c (μ • y) i j = μ • W c y i j := by
  simp only [W, mul_smul_comm, smul_sub, smul_add]
  split_ifs <;> simp

end Frame

theorem solution_aux (A : Type) [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [IsScalarTower ℝ A A] [IsCommJordan A] (e : A) (he : ∀ y, e * y = y)
    (r : ℕ) (c : Fin r → A) (hid : ∀ k, c k * c k = c k) (hor : ∀ i j, i ≠ j → c i * c j = 0)
    (hsum : ∑ k, c k = e) (lam : Fin r → ℝ) (x : A) (hx : x = ∑ k, lam k • c k) :
    (∀ y : A, ∃ w : Fin r → Fin r → A, y = ∑ i, ∑ j, w i j ∧
      ∀ i j k, c k * w i j =
        (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w i j) ∧
    (∀ (i j : Fin r) (w : A),
      (∀ k, c k * w = (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w) →
      x * w = ((lam i + lam j) / 2) • w) ∧
    (∀ (μ : ℝ) (y : A), y ≠ 0 → x * y = μ • y → ∃ i j : Fin r, μ = (lam i + lam j) / 2) := by
  refine ⟨fun y => ⟨W c y, W_sum he hsum y, W_eig hid hor y⟩, claim2 lam hx, ?_⟩
  intro μ y hy hxy
  by_contra hne
  push Not at hne
  apply hy
  rw [W_sum he hsum y]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : x * W c y i j = ((lam i + lam j) / 2) • W c y i j :=
    claim2 lam hx i j _ (fun k => W_eig hid hor y i j k)
  have h2 : x * W c y i j = μ • W c y i j := by
    rw [← W_x hid hor lam hx, hxy, W_smul]
  have h3 : (μ - (lam i + lam j) / 2) • W c y i j = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (hne i j))

end OMA.Aux376918

theorem OMA.solution : type_of% @OMA.S_mo_376918.main := by
  intro A _ _ _ _ _ B _ _ _ e he r c hid hor hsum lam x hx
  exact OMA.Aux376918.solution_aux A e he r c hid hor hsum lam x hx
