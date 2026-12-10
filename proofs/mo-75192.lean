import OMAStatements.S_mo_75192
import Mathlib

-- Problem: mo-75192
-- Upstream: https://mathoverflow.net/questions/75192
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_75192
open LaurentPolynomial

theorem unit_eq_T (f g : LaurentPolynomial (ZMod 2)) (hfg : f * g = 1) : ∃ k : ℤ, f = T k := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  obtain ⟨m, q, hq⟩ := exists_T_pow g
  have hpq : p * q = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow]
    calc f * T n * (g * T m) = (f * g) * (T n * T m) := by ring
      _ = T ((n + m : ℕ) : ℤ) := by rw [hfg, one_mul, ← T_add]; push_cast; rfl
  have hdvd : p ∣ Polynomial.X ^ (n + m) := ⟨q, hpq.symm⟩
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hdvd
  obtain ⟨u, hu⟩ := hi
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hr1 : r = 1 := by
    have key : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    exact key r hr.ne_zero
  rw [← hru, hr1, map_one, mul_one] at hu
  refine ⟨(i : ℤ) - n, ?_⟩
  have h2 : f * T n = T i := by rw [← hp, hu, Polynomial.toLaurent_X_pow]
  calc f = f * T n * T (-(n : ℤ)) := by rw [mul_assoc, ← T_add]; simp
    _ = T ((i : ℤ) - n) := by rw [h2, ← T_add]; rfl

noncomputable def psi : Multiplicative ℤ →* (LaurentPolynomial (ZMod 2))ˣ where
  toFun n := ⟨T (Multiplicative.toAdd n), T (-(Multiplicative.toAdd n)),
    by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  map_one' := by ext : 1; simp
  map_mul' a b := by
    ext : 1
    show (T (Multiplicative.toAdd a + Multiplicative.toAdd b) : LaurentPolynomial (ZMod 2)) =
      T (Multiplicative.toAdd a) * T (Multiplicative.toAdd b)
    exact T_add _ _

theorem psi_bij : Function.Bijective psi := by
  constructor
  · intro a b h
    have h1 : (T (Multiplicative.toAdd a) : LaurentPolynomial (ZMod 2)) =
        T (Multiplicative.toAdd b) := congrArg Units.val h
    have h2 : (T (Multiplicative.toAdd a) : LaurentPolynomial (ZMod 2)).coeff
        (Multiplicative.toAdd a) = (T (Multiplicative.toAdd b) : LaurentPolynomial (ZMod 2)).coeff
        (Multiplicative.toAdd a) := by rw [h1]
    by_contra hne
    rw [T_apply, T_apply, if_pos rfl,
      if_neg (fun h => hne (Multiplicative.toAdd.injective h.symm))] at h2
    exact one_ne_zero h2
  · intro u
    obtain ⟨k, hk⟩ := unit_eq_T u.val u⁻¹.val (by simp)
    exact ⟨Multiplicative.ofAdd k, Units.ext (by simp [psi, hk])⟩

end OMA.Aux_mo_75192

theorem OMA.solution : type_of% @OMA.S_mo_75192.main := by
  refine ⟨⟨LaurentPolynomial (ZMod 2), inferInstance,
    ⟨(MulEquiv.ofBijective _ OMA.Aux_mo_75192.psi_bij).symm⟩⟩, ?_⟩
  intro R _ ⟨e⟩
  have h1 : e (-1) * e (-1) = 1 := by rw [← map_mul]; simp
  have h2 : e (-1) = 1 := by
    have h3 : Multiplicative.toAdd (e (-1)) + Multiplicative.toAdd (e (-1)) = 0 := by
      rw [← toAdd_mul, h1]; rfl
    have h4 : Multiplicative.toAdd (e (-1)) = 0 := by omega
    exact Multiplicative.toAdd.injective h4
  have h5 : (-1 : Rˣ) = 1 := e.injective (by rw [h2, map_one])
  have h6 : (-1 : R) = 1 := by
    have := congrArg Units.val h5
    simpa using this
  have : (2 : R) = 1 + 1 := by norm_num
  rw [this]
  nth_rewrite 1 [← h6]
  simp
