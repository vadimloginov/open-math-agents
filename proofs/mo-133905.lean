import OMAStatements.S_mo_133905
import Mathlib

-- Problem: mo-133905
-- Upstream: https://mathoverflow.net/questions/133905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux133905

open Module

lemma nonunit {p n : ℕ} [Fact p.Prime] [NeZero (p ^ n)] (r : ZMod (p ^ n)) (hr : ¬ IsUnit r) :
    ∃ r' : ZMod (p ^ n), r = p * r' := by
  have hp := (Fact.out : p.Prime)
  rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime] at hr
  have h2 : p ∣ r.val := by
    by_contra h
    exact hr (Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm)
  obtain ⟨m, hm⟩ := h2
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val r, hm]; push_cast; rfl

/-- Normal form: basis `(1, x)` with `x^2 = s x - t` and `s^2 - 4t` a unit. -/
lemma normal_form {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {A : Type} [CommRing A]
    [Algebra (ZMod (p ^ n)) A] (b : Basis (Fin 2) (ZMod (p ^ n)) A)
    (hb : IsUnit (Algebra.discr (ZMod (p ^ n)) b)) :
    ∃ (x : A) (s t : ZMod (p ^ n)), IsUnit (s * s - 4 * t) ∧
      x * x = algebraMap _ A s * x - algebraMap _ A t ∧
      ∃ α β : A →ₗ[ZMod (p ^ n)] ZMod (p ^ n),
        (∀ a : A, a = algebraMap _ A (α a) + algebraMap _ A (β a) * x) ∧
        ∀ r r' : ZMod (p ^ n), α (algebraMap _ A r + algebraMap _ A r' * x) = r ∧
          β (algebraMap _ A r + algebraMap _ A r' * x) = r' := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' hp.one_lt⟩
  have hpR : ((p : (ZMod (p ^ n)))) ^ n = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  -- find a basis containing 1
  obtain ⟨c, hc0, hcd⟩ : ∃ c : Basis (Fin 2) (ZMod (p ^ n)) A, c 0 = 1 ∧ IsUnit (Algebra.discr (ZMod (p ^ n)) c) := by
    have key : ∀ v : Fin 2 → A, v 0 = 1 → IsUnit (b.det v) →
        ∃ c : Basis (Fin 2) (ZMod (p ^ n)) A, c 0 = 1 ∧ IsUnit (Algebra.discr (ZMod (p ^ n)) c) := by
      intro v hv0 hdet
      have hb2 := (Module.Basis.is_basis_iff_det b).mpr hdet
      refine ⟨Basis.mk hb2.1 hb2.2.ge, by simp [hv0], ?_⟩
      have : (⇑(Basis.mk hb2.1 hb2.2.ge) : Fin 2 → A) =
          Matrix.vecMul (⇑b : Fin 2 → A) ((b.toMatrix v).map (algebraMap (ZMod (p ^ n)) A)) := by
        rw [Basis.coe_mk]
        ext j
        rw [← b.sum_toMatrix_smul_self v j]
        simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]
      rw [this, Algebra.discr_of_matrix_vecMul]
      rw [Basis.det_apply] at hdet
      exact (hdet.pow 2).mul hb
    by_cases hu : IsUnit (b.repr 1 0)
    · apply key ![1, b 1] rfl
      rw [Basis.det_apply, Matrix.det_fin_two]
      simpa [Basis.toMatrix_apply, Finsupp.single_apply] using hu
    by_cases hv : IsUnit (b.repr 1 1)
    · apply key ![1, b 0] rfl
      rw [Basis.det_apply, Matrix.det_fin_two]
      simpa [Basis.toMatrix_apply, Finsupp.single_apply] using hv
    exfalso
    obtain ⟨u', hu'⟩ := nonunit _ hu
    obtain ⟨v', hv'⟩ := nonunit _ hv
    have h1 : (1 : A) = algebraMap (ZMod (p ^ n)) A p * (u' • b 0 + v' • b 1) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [Fin.sum_univ_two, hu', hv']
      simp only [Algebra.smul_def, map_mul]; ring
    have h2 : (1 : A) = 0 := by
      calc (1 : A) = 1 ^ n := by simp
        _ = (algebraMap (ZMod (p ^ n)) A p * (u' • b 0 + v' • b 1)) ^ n := by rw [← h1]
        _ = 0 := by rw [mul_pow, ← map_pow, hpR]; simp
    have h3 : b 0 = 0 := by rw [← mul_one (b 0), h2, mul_zero]
    exact b.ne_zero 0 h3
  set x := c 1 with hx
  set s := c.repr (x * x) 1 with hs
  set t := - c.repr (x * x) 0 with ht
  have hxx : x * x = algebraMap (ZMod (p ^ n)) A s * x - algebraMap (ZMod (p ^ n)) A t := by
    conv_lhs => rw [← c.sum_repr (x * x)]
    rw [Fin.sum_univ_two, hc0, ← hx, ← hs, ht]
    simp only [Algebra.smul_def, map_neg]; ring
  have hdecomp : ∀ a : A, a = algebraMap (ZMod (p ^ n)) A (c.repr a 0) + algebraMap (ZMod (p ^ n)) A (c.repr a 1) * x := by
    intro a
    conv_lhs => rw [← c.sum_repr a]
    rw [Fin.sum_univ_two, hc0, ← hx]
    simp only [Algebra.smul_def]; ring
  refine ⟨x, s, t, ?_, hxx, c.coord 0, c.coord 1, hdecomp, ?_⟩
  swap
  · intro r r'
    have e : algebraMap (ZMod (p ^ n)) A r + algebraMap (ZMod (p ^ n)) A r' * x
        = r • c 0 + r' • c 1 := by
      rw [hc0, ← hx, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [e]
    simp [Basis.coord_apply]
  have tr1 : Algebra.trace (ZMod (p ^ n)) A 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace c, Matrix.trace_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, one_mul, Basis.repr_self]
    simp; norm_num
  have trx : Algebra.trace (ZMod (p ^ n)) A x = s := by
    rw [Algebra.trace_eq_matrix_trace c, Matrix.trace_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    rw [hc0, mul_one, ← hx, ← hs, hx, Basis.repr_self]
    simp
  have trxx : Algebra.trace (ZMod (p ^ n)) A (x * x) = s * s - 2 * t := by
    rw [hxx, map_sub, ← Algebra.smul_def, map_smul, trx,
      show algebraMap (ZMod (p ^ n)) A t = t • (1 : A) from by rw [Algebra.smul_def, mul_one], map_smul, tr1]
    simp only [smul_eq_mul]; ring
  have : Algebra.discr (ZMod (p ^ n)) c = s * s - 4 * t := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hc0, ← hx, one_mul, mul_one,
      tr1, trx, trxx]
    ring
  rw [← this]; exact hcd

end OMA.Aux133905

theorem OMA.solution : type_of% @OMA.S_mo_133905.main := by
  intro p n _ hn A B _ _ _ _ ⟨bA, hbA⟩ ⟨bB, _⟩ φ
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  obtain ⟨x, s, t, hD, hxx, α, β, hdec, hαβ⟩ := OMA.Aux133905.normal_form hn bA hbA
  have hpB : ((p : B)) ^ n = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ n)) B), ZMod.natCast_self, map_zero]
  -- φ respects scalars
  have hφ : ∀ r : ZMod (p ^ n), φ (Ideal.Quotient.mk _ (algebraMap _ A r)) =
      Ideal.Quotient.mk _ (algebraMap _ B r) := by
    intro r
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod (p ^ n)) = r := ⟨r.val, ZMod.natCast_zmod_val r⟩
    simp only [map_natCast]
  let f : B → B := fun y => y * y - algebraMap _ B s * y + algebraMap _ B t
  have hmk : ∀ z : B, Ideal.Quotient.mk (Ideal.span {(p : B)}) z = 0 → ∃ z', z = p * z' := by
    intro z hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hz
    obtain ⟨z', hz'⟩ := hz
    exact ⟨z', by rw [← hz', mul_comm]⟩
  -- Newton iteration
  have newton : ∀ k : ℕ, ∃ y : B, Ideal.Quotient.mk _ y = φ (Ideal.Quotient.mk _ x) ∧
      ∃ z, f y = p ^ (k + 1) * z := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y0, hy0⟩ := Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk _ x))
      refine ⟨y0, hy0, ?_⟩
      have : Ideal.Quotient.mk (Ideal.span {(p : B)}) (f y0) = 0 := by
        simp only [f, map_add, map_sub, map_mul, hy0]
        have h := congrArg (fun a => φ (Ideal.Quotient.mk _ a)) hxx
        simp only [map_sub, map_mul] at h
        rw [hφ, hφ] at h
        linear_combination h
      obtain ⟨z, hz⟩ := hmk _ this
      exact ⟨z, by rw [hz]; ring⟩
    | succ k ih =>
      obtain ⟨y, hy, z, hz⟩ := ih
      have hnil : IsNilpotent (4 * f y) := by
        refine ⟨n, ?_⟩
        rw [hz, show (4 * ((p : B) ^ (k + 1) * z)) = p * (4 * p ^ k * z) by ring, mul_pow, hpB,
          zero_mul]
      have hsq : (2 * y - algebraMap _ B s) ^ 2 = 4 * f y + algebraMap _ B (s * s - 4 * t) := by
        simp only [f, map_sub, map_mul, map_ofNat]; ring
      have hu : IsUnit (2 * y - algebraMap _ B s) := by
        have : IsUnit ((2 * y - algebraMap _ B s) ^ 2) := by
          rw [hsq]
          exact hnil.isUnit_add_right_of_commute (hD.map (algebraMap (ZMod (p ^ n)) B)) (Commute.all _ _)
        exact (isUnit_pow_iff two_ne_zero).mp this
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      refine ⟨y - f y * w, ?_, p ^ k * z ^ 2 * w ^ 2, ?_⟩
      · rw [map_sub, hy, hz, map_mul, map_mul, map_pow]
        have : Ideal.Quotient.mk (Ideal.span {(p : B)}) (p : B) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [this]; simp
      · have h1 : f (y - f y * w) = (f y) ^ 2 * w ^ 2 +
            f y * (1 - (2 * y - algebraMap _ B s) * w) := by
          simp only [f]; ring
        rw [h1, hw, hz]; ring
  obtain ⟨y, hy, z, hz⟩ := newton (n - 1)
  have hyy : y * y = algebraMap _ B s * y - algebraMap _ B t := by
    have : f y = 0 := by rw [hz, Nat.sub_add_cancel hn, hpB, zero_mul]
    simp only [f] at this
    linear_combination this
  -- the map
  let ψl : A →ₗ[ZMod (p ^ n)] B :=
    (Algebra.linearMap (ZMod (p ^ n)) B).comp α + (LinearMap.toSpanSingleton (ZMod (p ^ n)) B y).comp β
  have hψl : ∀ a, ψl a = algebraMap _ B (α a) + algebraMap _ B (β a) * y := by
    intro a
    simp [ψl, Algebra.smul_def]
  have h1 : ψl 1 = 1 := by
    have := hαβ 1 0
    simp only [map_one, map_zero, zero_mul, add_zero] at this
    rw [hψl, this.1, this.2]; simp
  have hmul : ∀ a a', ψl (a * a') = ψl a * ψl a' := by
    intro a a'
    have e : a * a' = algebraMap _ A (α a * α a' - β a * β a' * t) +
        algebraMap _ A (α a * β a' + α a' * β a + β a * β a' * s) * x := by
      conv_lhs => rw [hdec a, hdec a']
      simp only [map_add, map_mul, map_sub]
      linear_combination (algebraMap _ A (β a) * algebraMap _ A (β a')) * hxx
    have e2 := hαβ (α a * α a' - β a * β a' * t) (α a * β a' + α a' * β a + β a * β a' * s)
    rw [← e] at e2
    rw [hψl, hψl, hψl, e2.1, e2.2]
    simp only [map_add, map_mul, map_sub]
    linear_combination (-(algebraMap _ B (β a) * algebraMap _ B (β a'))) * hyy
  let ψ : A →ₐ[ZMod (p ^ n)] B := AlgHom.ofLinearMap ψl h1 hmul
  have hψ : ∀ a, ψ a = algebraMap _ B (α a) + algebraMap _ B (β a) * y := hψl
  -- surjectivity mod p
  have hstep : ∀ b : B, ∃ a b', b = ψ a + p * b' := by
    intro b
    obtain ⟨q, hq⟩ := φ.surjective (Ideal.Quotient.mk _ b)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨a, ?_⟩
    have : Ideal.Quotient.mk (Ideal.span {(p : B)}) (b - ψ a) = 0 := by
      rw [map_sub, ← hq, hψ]
      have e : φ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap _ B (α a)) +
          Ideal.Quotient.mk _ (algebraMap _ B (β a)) * Ideal.Quotient.mk _ y := by
        conv_lhs => rw [hdec a]
        rw [map_add, map_mul, map_add, map_mul, hφ, hφ, hy]
      rw [e, map_add, map_mul, sub_self]
    obtain ⟨b', hb'⟩ := hmk _ this
    exact ⟨b', by rw [← hb']; ring⟩
  have hsurjk : ∀ k : ℕ, ∀ b : B, ∃ a z, b = ψ a + p ^ k * z := by
    intro k
    induction k with
    | zero => intro b; exact ⟨0, b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨a, z, rfl⟩ := ih b
      obtain ⟨a1, z1, rfl⟩ := hstep z
      refine ⟨a + p ^ k * a1, z1, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast]; ring
  have hsurj : Function.Surjective ψ := by
    intro b
    obtain ⟨a, z, rfl⟩ := hsurjk n b
    exact ⟨a, by rw [hpB, zero_mul, add_zero]⟩
  have : Finite A := Finite.of_equiv _ bA.equivFun.toEquiv.symm
  have hcard : Nat.card A ≤ Nat.card B := by
    rw [Nat.card_congr bA.equivFun.toEquiv, Nat.card_congr bB.equivFun.toEquiv]
  exact ⟨AlgEquiv.ofBijective ψ (hsurj.bijective_of_nat_card_le hcard)⟩
