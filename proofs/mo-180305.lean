import OMAStatements.S_mo_180305
import Mathlib

-- Problem: mo-180305
-- Upstream: https://mathoverflow.net/questions/180305
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux180305

open CliffordAlgebra Module OMA.S_mo_180305
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma qf_apply (v : V) : qf V v = ‖v‖ ^ 2 := by
  simp [qf]

lemma polar_qf (v w : V) : QuadraticMap.polar (qf V) v w = 2 * ⟪v, w⟫_ℝ := by
  simp only [QuadraticMap.polar, qf_apply, norm_add_sq_real]
  ring

lemma ι_sq (v : V) (hv : ‖v‖ = 1) : ι (qf V) v * ι (qf V) v = 1 := by
  rw [ι_sq_scalar, qf_apply, hv]; simp

lemma ι_swap (v w : V) : ι (qf V) v * ι (qf V) w =
    algebraMap ℝ _ (2 * ⟪v, w⟫_ℝ) - ι (qf V) w * ι (qf V) v := by
  rw [ι_mul_ι_comm, polar_qf]

/-- twisted commutator -/
noncomputable def D (v : V) (x : CliffordAlgebra (qf V)) : CliffordAlgebra (qf V) :=
  ι (qf V) v * x - involute x * ι (qf V) v

lemma D_add (v : V) (x y : CliffordAlgebra (qf V)) : D v (x + y) = D v x + D v y := by
  simp only [D, map_add, mul_add, add_mul]; abel

lemma D_algebraMap (v : V) (r : ℝ) : D v (algebraMap ℝ (CliffordAlgebra (qf V)) r) = 0 := by
  simp only [D, AlgHom.commutes]
  rw [Algebra.commutes, sub_self]

lemma D_ι_mul (v w : V) (b : CliffordAlgebra (qf V)) :
    D v (ι (qf V) w * b) = (2 * ⟪v, w⟫_ℝ) • b - ι (qf V) w * D v b := by
  simp only [D, map_mul, involute_ι]
  rw [← mul_assoc, ι_swap v w, Algebra.smul_def]
  simp only [sub_mul, mul_sub, mul_assoc, neg_mul]
  abel

/-- the span of ordered sub-products -/
noncomputable def W : List V → Submodule ℝ (CliffordAlgebra (qf V))
  | [] => 1
  | v :: l => W l ⊔ (W l).map (LinearMap.mulLeft ℝ (ι (qf V) v))

lemma mem_W_cons {v : V} {l : List V} {x : CliffordAlgebra (qf V)} :
    x ∈ W (v :: l) ↔ ∃ a ∈ W l, ∃ b ∈ W l, x = a + ι (qf V) v * b := by
  simp only [W, Submodule.mem_sup, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩

lemma algebraMap_mem_W (l : List V) (r : ℝ) :
    algebraMap ℝ (CliffordAlgebra (qf V)) r ∈ W l := by
  induction l with
  | nil => exact Submodule.mem_one.2 ⟨r, rfl⟩
  | cons v l ih => exact mem_W_cons.2 ⟨_, ih, 0, zero_mem _, by simp⟩

lemma ι_mul_mem_W (l : List V) : ∀ w ∈ l, ∀ x ∈ W l, ι (qf V) w * x ∈ W l := by
  induction l with
  | nil => intro w hw; simp at hw
  | cons v l ih =>
    intro w hw x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_W_cons.1 hx
    rcases List.mem_cons.1 hw with rfl | hw
    · refine mem_W_cons.2 ⟨qf V w • b, (W l).smul_mem _ hb, a, ha, ?_⟩
      rw [mul_add, ← mul_assoc, ι_sq_scalar, Algebra.smul_def]
      abel
    · refine mem_W_cons.2 ⟨ι (qf V) w * a + (2 * ⟪w, v⟫_ℝ) • b, ?_, -(ι (qf V) w * b), ?_, ?_⟩
      · exact add_mem (ih w hw a ha) ((W l).smul_mem _ hb)
      · exact neg_mem (ih w hw b hb)
      · rw [mul_add, ← mul_assoc, ι_swap w v, Algebra.smul_def]
        simp only [sub_mul, mul_neg, mul_assoc]
        abel

lemma W_top (l : List V) (h : ∀ v : V, v ∈ Submodule.span ℝ {w | w ∈ l})
    (x : CliffordAlgebra (qf V)) : x ∈ W l := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact algebraMap_mem_W l r
  | add x y hx hy => exact add_mem hx hy
  | ι_mul x m hx =>
    have := h m
    induction this using Submodule.span_induction with
    | mem w hw => exact ι_mul_mem_W l w hw x hx
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, smul_mul_assoc]; exact (W l).smul_mem _ ha

lemma D_kill (v : V) (l : List V) (h : ∀ w ∈ l, ⟪v, w⟫_ℝ = 0) :
    ∀ x ∈ W l, D v x = 0 := by
  induction l with
  | nil =>
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact D_algebraMap v r
  | cons w l ih =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_W_cons.1 hx
    have ih' := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [D_add, D_ι_mul, ih' a ha, ih' b hb, h w List.mem_cons_self]
    simp

lemma scalar_of_D (l : List V) (hp : l.Pairwise (fun v w => ⟪v, w⟫_ℝ = 0))
    (hu : ∀ v ∈ l, ‖v‖ = 1) :
    ∀ x ∈ W l, (∀ v ∈ l, D v x = 0) → ∃ r : ℝ, algebraMap ℝ _ r = x := by
  induction l with
  | nil =>
    intro x hx _
    exact Submodule.mem_one.1 hx
  | cons v l ih =>
    intro x hx hD
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_W_cons.1 hx
    rw [List.pairwise_cons] at hp
    have hk := D_kill v l hp.1
    have h1 := hD v List.mem_cons_self
    rw [D_add, D_ι_mul, hk a ha, hk b hb, real_inner_self_eq_norm_sq,
      hu v List.mem_cons_self] at h1
    have hb0 : b = 0 := by
      have : (2 : ℝ) • b = 0 := by simpa using h1
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    subst hb0
    simp only [mul_zero, add_zero] at hD ⊢
    exact ih hp.2 (fun u hu' => hu u (List.mem_cons_of_mem _ hu')) a ha
      (fun u hu' => hD u (List.mem_cons_of_mem _ hu'))

lemma center [FiniteDimensional ℝ V] (z : CliffordAlgebra (qf V))
    (hz : z ∈ CliffordAlgebra.even (qf V))
    (hc : ∀ x : V, z * ι (qf V) x = ι (qf V) x * z) :
    ∃ r : ℝ, algebraMap ℝ _ r = z := by
  let b := stdOrthonormalBasis ℝ V
  refine scalar_of_D (List.ofFn b) ?_ ?_ z (W_top _ ?_ z) ?_
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact b.orthonormal.2 hij.ne
  · intro v hv
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hv
    exact b.orthonormal.1 i
  · intro v
    have := b.toBasis.mem_span v
    rw [b.coe_toBasis] at this
    have e : {w | w ∈ List.ofFn (b : Fin (finrank ℝ V) → V)} = Set.range b := by
      ext w
      simp [List.mem_ofFn']
    rw [e]; exact this
  · intro v _
    have : involute z = z := involute_eq_of_mem_even (by simpa [← even_toSubmodule] using hz)
    rw [D, this, hc, sub_self]

/-- reflection in the hyperplane orthogonal to v -/
noncomputable abbrev refl [FiniteDimensional ℝ V] (v : V) : V ≃ₗᵢ[ℝ] V :=
  (ℝ ∙ v)ᗮ.reflection

lemma refl_apply [FiniteDimensional ℝ V] (v : V) (hv : ‖v‖ = 1) (x : V) :
    refl v x = x - (2 * ⟪v, x⟫_ℝ) • v := by
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hv]
  simp [two_smul, two_mul, add_smul]

lemma refl_zero [FiniteDimensional ℝ V] : refl (0 : V) = 1 := by
  ext x
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp

lemma refl_smul [FiniteDimensional ℝ V] (c : ℝ) (hc : c ≠ 0) (v : V) : refl (c • v) = refl v := by
  simp only [refl, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- product of vectors -/
noncomputable def P (l : List V) : CliffordAlgebra (qf V) := (l.map (ι (qf V))).prod

lemma P_cons (v : V) (l : List V) : P (v :: l) = ι (qf V) v * P l := by simp [P]

lemma P_mul_rev (l : List V) (hu : ∀ v ∈ l, ‖v‖ = 1) :
    P l * reverse (P l) = 1 ∧ reverse (P l) * P l = 1 := by
  induction l with
  | nil => simp [P]
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := ih (fun u hu' => hu u (List.mem_cons_of_mem _ hu'))
    have hv := ι_sq v (hu v List.mem_cons_self)
    rw [P_cons, reverse.map_mul, reverse_ι]
    constructor
    · calc ι (qf V) v * P l * (reverse (P l) * ι (qf V) v)
          = ι (qf V) v * (P l * reverse (P l)) * ι (qf V) v := by simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one, hv]
    · calc reverse (P l) * ι (qf V) v * (ι (qf V) v * P l)
          = reverse (P l) * (ι (qf V) v * ι (qf V) v) * P l := by simp only [mul_assoc]
        _ = 1 := by rw [hv, mul_one, h2]

lemma P_mem (l : List V) : P l ∈ evenOdd (qf V) (l.length : ZMod 2) := by
  induction l with
  | nil => simpa [P] using SetLike.one_mem_graded (evenOdd (qf V))
  | cons v l ih =>
    rw [P_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact SetLike.mul_mem_graded (ι_mem_evenOdd_one _ v) ih

lemma P_conj [FiniteDimensional ℝ V] (l : List V) (hu : ∀ v ∈ l, ‖v‖ = 1) (x : V) :
    P l * ι (qf V) x * reverse (P l) =
      ((-1 : ℝ) ^ l.length) • ι (qf V) ((l.map refl).prod x) := by
  induction l generalizing x with
  | nil => simp [P]
  | cons v l ih =>
    have ih' := ih (fun u hu' => hu u (List.mem_cons_of_mem _ hu')) x
    have hv := hu v List.mem_cons_self
    set y := (l.map refl).prod x with hy
    rw [P_cons, reverse.map_mul, reverse_ι]
    have e1 : ι (qf V) v * P l * ι (qf V) x * (reverse (P l) * ι (qf V) v) =
        ι (qf V) v * (P l * ι (qf V) x * reverse (P l)) * ι (qf V) v := by
      simp only [mul_assoc]
    rw [e1, ih', List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← hy,
      refl_apply v hv, mul_smul_comm, smul_mul_assoc, ι_swap v y, sub_mul, mul_assoc,
      ι_sq v hv, List.length_cons, pow_succ, map_sub, map_smul, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, map_mul]
    simp only [map_neg, mul_one, mul_neg, neg_mul, mul_sub]
    abel

lemma det_prod [FiniteDimensional ℝ V] (l : List V) (hu : ∀ v ∈ l, ‖v‖ = 1) :
    LinearMap.det ((l.map refl).prod).toLinearEquiv.toLinearMap = (-1 : ℝ) ^ l.length := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    exact LinearMap.det_id
  | cons v l ih =>
    have ih' := ih (fun u hu' => hu u (List.mem_cons_of_mem _ hu'))
    have hv : v ≠ 0 := by
      intro h; have := hu v List.mem_cons_self; simp [h] at this
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ← ih']
    have : ((refl v * (l.map refl).prod).toLinearEquiv.toLinearMap) =
        (refl v).toLinearEquiv.toLinearMap ∘ₗ ((l.map refl).prod).toLinearEquiv.toLinearMap := rfl
    rw [this, LinearMap.det_comp, mul_comm]
    congr 1
    have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
    exact this

lemma normalize [FiniteDimensional ℝ V] (L : List V) :
    ∃ l : List V, (∀ v ∈ l, ‖v‖ = 1) ∧ (L.map refl).prod = (l.map refl).prod := by
  induction L with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v L ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases hv : v = 0
    · refine ⟨l, hl, ?_⟩
      rw [List.map_cons, List.prod_cons, hv, refl_zero, one_mul, h]
    · refine ⟨(‖v‖⁻¹ • v) :: l, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
        · exact hl u hu
      · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, h,
          refl_smul _ (inv_ne_zero (norm_ne_zero_iff.2 hv))]

end OMA.Aux180305

open CliffordAlgebra Module OMA.S_mo_180305 OMA.Aux180305 in
theorem OMA.solution : type_of% @OMA.S_mo_180305.main := by
  intro V _ _ _ hpos u hu h1 h2 ⟨φ, hdet, hφ⟩
  obtain ⟨L, -, hL⟩ := φ.reflections_generate_dim
  obtain ⟨l, hl, hLl⟩ := normalize L
  have hφl : φ = (l.map refl).prod := hL.trans hLl
  have hev : Even l.length := by
    have := det_prod l hl
    rw [← hφl, hdet] at this
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at this
    norm_num at this
  set w := P l with hw
  obtain ⟨hw1, hw2⟩ := P_mul_rev l hl
  have hconj : ∀ x : V, w * ι (qf V) x * reverse w = ι (qf V) (φ x) := by
    intro x
    rw [hw, P_conj l hl x, hev.neg_one_pow, one_smul, hφl]
  have hwe : w ∈ evenOdd (qf V) 0 := by
    have := P_mem l
    rwa [(ZMod.natCast_eq_zero_iff_even).2 hev] at this
  have hue : u ∈ evenOdd (qf V) 0 := by simpa [← even_toSubmodule] using hu
  set z := reverse w * u with hz
  have hze : z ∈ CliffordAlgebra.even (qf V) := by
    have : z ∈ evenOdd (qf V) (0 + 0) :=
      SetLike.mul_mem_graded ((reverse_mem_evenOdd_iff (qf V)).2 hwe) hue
    simpa [← even_toSubmodule] using this
  have huw : u = w * z := by
    rw [hz, ← mul_assoc, hw1, one_mul]
  have hzc : ∀ x : V, z * ι (qf V) x = ι (qf V) x * z := by
    intro x
    have e1 : reverse w * (u * ι (qf V) x * reverse u) * w = ι (qf V) x := by
      rw [hφ, ← hconj]
      calc reverse w * (w * ι (qf V) x * reverse w) * w
          = (reverse w * w) * ι (qf V) x * (reverse w * w) := by simp only [mul_assoc]
        _ = ι (qf V) x := by rw [hw2, one_mul, mul_one]
    calc z * ι (qf V) x = z * ι (qf V) x * ((reverse u * w) * (reverse w * u)) := by
          have : (reverse u * w) * (reverse w * u) = 1 := by
            calc (reverse u * w) * (reverse w * u) = reverse u * (w * reverse w) * u := by
                  simp only [mul_assoc]
              _ = 1 := by rw [hw1, mul_one, h1]
          rw [this, mul_one]
      _ = (reverse w * (u * ι (qf V) x * reverse u) * w) * z := by
          rw [hz]; simp only [mul_assoc]
      _ = ι (qf V) x * z := by rw [e1]
  obtain ⟨r, hr⟩ := center z hze hzc
  have hzz : reverse z * z = 1 := by
    rw [hz, reverse.map_mul, reverse_reverse]
    calc reverse u * w * (reverse w * u) = reverse u * (w * reverse w) * u := by
          simp only [mul_assoc]
      _ = 1 := by rw [hw1, mul_one, h1]
  rw [← hr, reverse.commutes, ← map_mul] at hzz
  by_cases hr1 : r = 1
  · refine ⟨l, hev, hl, ?_⟩
    rw [huw, ← hr, hr1, map_one, mul_one]; rfl
  by_cases hr2 : r = -1
  · let e : V := stdOrthonormalBasis ℝ V ⟨0, hpos⟩
    have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ V).orthonormal.1 _
    refine ⟨l ++ [e, -e], ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact hev.add ⟨1, rfl⟩
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hl v hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact he
        · rw [norm_neg, he]
    · rw [huw, ← hr, hr2, List.map_append, List.prod_append]
      change w * _ = w * _
      congr 1
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_neg,
        mul_neg, ι_sq e he, map_one]
  · have hne : r * r - 1 ≠ 0 := by
      intro h
      have : (r - 1) * (r + 1) = 0 := by ring_nf; ring_nf at h; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hr1 (by linarith)
      · exact hr2 (by linarith)
    have h0 : algebraMap ℝ (CliffordAlgebra (qf V)) (r * r - 1) = 0 := by
      rw [map_sub, hzz, map_one, sub_self]
    have h10 : (1 : CliffordAlgebra (qf V)) = 0 := by
      have : algebraMap ℝ (CliffordAlgebra (qf V)) ((r * r - 1)⁻¹ * (r * r - 1)) = 0 := by
        rw [map_mul, h0, mul_zero]
      rwa [inv_mul_cancel₀ hne, map_one] at this
    have triv : ∀ a b : CliffordAlgebra (qf V), a = b := by
      intro a b
      rw [← mul_one a, ← mul_one b, h10, mul_zero, mul_zero]
    exact ⟨l, hev, hl, triv _ _⟩
