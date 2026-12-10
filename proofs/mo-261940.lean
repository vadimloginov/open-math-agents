import OMAStatements.S_mo_261940
import Mathlib

-- Problem: mo-261940
-- Upstream: https://mathoverflow.net/questions/261940
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_261940

private abbrev K := ZMod 3
private abbrev V (m : ℕ) := Fin m → K
private abbrev A (m : ℕ) := V m ≃ᵃ[K] V m
private abbrev L (m : ℕ) := V m ≃ₗ[K] V m

private def scalar (m : ℕ) : Kˣ →* L m :=
  DistribMulAction.toModuleAut K (V m)

private theorem scalar_apply (m : ℕ) (u : Kˣ) (x : V m) :
    scalar m u x = (u : K) • x := rfl

private theorem scalarRange_normal (m : ℕ) : (scalar m).range.Normal := by
  constructor
  intro x hx g
  rcases hx with ⟨u, rfl⟩
  have hc : g * scalar m u = scalar m u * g := by
    apply LinearEquiv.ext
    intro v
    change g (scalar m u v) = scalar m u (g v)
    simp only [scalar_apply, map_smul]
  exact ⟨u, by rw [hc, mul_assoc, mul_inv_cancel, mul_one]⟩

private def scalarAffine (m : ℕ) : Subgroup (A m) :=
  (scalar m).range.comap AffineEquiv.linearHom

private theorem affine_apply (m : ℕ) (g : A m) (x : V m) :
    g x = g.linear x + g 0 := by
  simpa only [vadd_eq_add, add_zero] using g.map_vadd (0 : V m) x

private def affineEquiv (m : ℕ) : A m ≃ L m × V m where
  toFun g := (g.linear, g 0)
  invFun p := AffineEquiv.ofLinearEquiv p.1 0 p.2
  left_inv g := by
    apply AffineEquiv.ext
    intro x
    simp [affine_apply m g x, vsub_eq_sub, vadd_eq_add]
  right_inv p := by
    rcases p with ⟨l, b⟩
    simp [vsub_eq_sub, vadd_eq_add]

private theorem card_vector (m : ℕ) : Nat.card (V m) = 3 ^ m := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

private theorem card_scalarAffine (m : ℕ) (hm : 0 < m) :
    Nat.card (scalarAffine m) = 2 * 3 ^ m := by
  let f : Kˣ × V m → scalarAffine m := fun p =>
    ⟨(affineEquiv m).symm (scalar m p.1, p.2), ⟨p.1, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      have h := (affineEquiv m).symm.injective (congrArg Subtype.val hpq)
      have hs := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      let i : Fin m := ⟨0, hm⟩
      have hu := congrArg (fun l : L m => l (fun _ => 1) i) hs
      change scalar m p.1 (fun _ => 1) i = scalar m q.1 (fun _ => 1) i at hu
      simp only [scalar_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hu
      exact Prod.ext (Units.ext hu) hb
    · rintro ⟨g, hg⟩
      obtain ⟨u, hu⟩ := hg
      refine ⟨(u, g 0), Subtype.ext ?_⟩
      change (affineEquiv m).symm (scalar m u, g 0) = g
      apply (affineEquiv m).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hu rfl
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, card_vector,
    Nat.card_eq_fintype_card, ZMod.card_units]

private theorem scalarAffine_centralizer (m : ℕ) :
    Subgroup.centralizer (scalarAffine m : Set (A m)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  have hc := Subgroup.mem_centralizer_iff.mp hg
  let r : A m := (scalar m (-1)).toAffineEquiv
  have hr (x : V m) : r x = -x := by
    change (scalar m (-1)) x = -x
    simp [scalar_apply]
  have hrmem : r ∈ (scalarAffine m : Set (A m)) := ⟨-1, rfl⟩
  have hzero := congrArg (fun a : A m => a 0) (hc r hrmem)
  change r (g 0) = g (r 0) at hzero
  rw [hr, hr, neg_zero] at hzero
  have hgzero : g 0 = 0 := by
    funext i
    have hi := congrFun hzero i
    change -(g 0 i) = g 0 i at hi
    have htwo : (2 : K) * g 0 i = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr hi.symm
    exact (mul_eq_zero.mp htwo).resolve_left (by decide)
  apply AffineEquiv.ext
  intro x
  let t : A m := AffineEquiv.constVAdd K (V m) x
  have ht : t ∈ (scalarAffine m : Set (A m)) := ⟨1, map_one _⟩
  have he := congrArg (fun a : A m => a 0) (hc t ht)
  change x + g 0 = g (x + 0) at he
  simpa only [hgzero, add_zero, AffineEquiv.coe_one, id_eq] using he.symm

private theorem affine_card_lower (m : ℕ) (hm : 0 < m) :
    3 ^ (m * m) ≤ Nat.card (A m) := by
  let e : Matrix.GeneralLinearGroup (Fin m) K ≃* L m :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (V m))
  rw [Nat.card_congr (affineEquiv m), Nat.card_prod, card_vector,
    ← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]
  have hprod :
      3 ^ ((m - 1) * m) ≤ ∏ i : Fin m, (3 ^ m - 3 ^ (i : ℕ)) := by
    rw [pow_mul]
    calc
      (3 ^ (m - 1)) ^ m = ∏ _i : Fin m, 3 ^ (m - 1) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod'
        intro i _
        have hi : (i : ℕ) ≤ m - 1 := by omega
        have hpow : 3 ^ (i : ℕ) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) hi
        have he : m - 1 + 1 = m := by omega
        have hsplit : 3 ^ m = 3 ^ (m - 1) * 3 := by rw [← pow_succ, he]
        omega
  have hexp : (m - 1) * m + m = m * m := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
  rw [← hexp, pow_add]
  exact Nat.mul_le_mul_right _ hprod

private theorem result (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      H.IsSubnormal ∧ H ≠ ⊤ ∧ Subgroup.centralizer (H : Set G) = ⊥ ∧
        Nat.card H = 2 * 3 ^ m ∧ 3 ^ (m * m) ≤ Nat.card G := by
  have hpos : 0 < m := by omega
  have hfinite : Finite (A m) := Finite.of_injective (fun g : A m => (g : V m → V m))
    (fun _ _ h => AffineEquiv.ext (congrFun h))
  have hcard := card_scalarAffine m hpos
  have hlower := affine_card_lower m hpos
  refine ⟨A m, inferInstance, hfinite, scalarAffine m,
    ((scalarRange_normal m).comap AffineEquiv.linearHom).isSubnormal,
    ?_, scalarAffine_centralizer m, hcard, hlower⟩
  intro htop
  have htopcard : Nat.card (scalarAffine m) = Nat.card (A m) :=
    htop ▸ Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (A m)) ≃* A m).toEquiv
  have hlarge : m + 1 ≤ m * m := by
    have h := Nat.mul_le_mul_left m hm
    omega
  have hstep : 3 ^ (m + 1) ≤ 3 ^ (m * m) := Nat.pow_le_pow_right (by decide) hlarge
  rw [← htopcard, hcard] at hlower
  rw [pow_succ] at hstep
  have : 0 < 3 ^ m := by positivity
  omega

end OMA.Aux_mo_261940

theorem OMA.solution : type_of% @OMA.S_mo_261940.main := by
  exact OMA.Aux_mo_261940.result
