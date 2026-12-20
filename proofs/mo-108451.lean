import OMAStatements.S_mo_108451
import Mathlib

-- Problem: mo-108451
-- Upstream: https://mathoverflow.net/questions/108451
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_108451
open OMA.S_mo_108451
variable {G k K Γ : Type} [Group G] [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ]

lemma indices [Finite G] (H : Subgroup G) (hc : Nat.card H = 7)
    (hg : Nat.card G = 1092) :
    (Subgroup.normalizer (H : Set G)).index = 1 ∨ (Subgroup.normalizer (H : Set G)).index = 78 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hi : H.index = 156 := by
    have e := H.index_mul_card
    rw [hc, hg] at e
    omega
  let P := (IsPGroup.of_card (p := 7) (n := 1) hc).toSylow (by rw [hi]; decide)
  have hd : Nat.card (Sylow 7 G) ∣ 156 := hi ▸ (show Nat.card (Sylow 7 G) ∣ H.index from P.card_dvd_index)
  have hm' := card_sylow_modEq_one (p := 7) (G := G)
  have e : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 78 := by
    revert hd hm'
    generalize Nat.card (Sylow 7 G) = n
    intro d m
    have b := Nat.le_of_dvd (by decide : 0 < 156) d
    change n % 7 = 1 at m
    have t : n = 7 * (n / 7) + 1 := by omega
    generalize n / 7 = j at t
    subst n
    have l : j ≤ 22 := by omega
    interval_cases j <;> revert d <;> decide
  rw [P.card_eq_index_normalizer] at e
  change (Subgroup.normalizer (H : Set G)).index = 1 ∨ (Subgroup.normalizer (H : Set G)).index = 78 at e
  exact e

lemma period [Finite G] (H : Subgroup G) (hc : Nat.card H = 7)
    (hg : Nat.card G = 1092) (x y : G) (hx : orderOf x = 2)
    (hy : y^3 = 1) (hm : x*y ∈ H) (h : G) (hh : h ∈ Subgroup.normalizer (H : Set G)) :
    h^14 = 1 := by
  have e := indices H hc hg
  rcases e with e | e
  · have : H.Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp e)
    let q := QuotientGroup.mk' H
    have eq : q x * q y = 1 := by rw [← map_mul]; exact QuotientGroup.eq_one_iff _ |>.mpr hm
    have ey : q y = (q x)⁻¹ := eq_inv_of_mul_eq_one_right eq
    have ex : q x ^ 3 = 1 := by
      have t := congrArg q hy
      rw [map_pow, ey, inv_pow, map_one, inv_eq_one] at t
      exact t
    have t : q x ^ 2 = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    rw [pow_succ, t, one_mul] at ex
    have mx : x ∈ H := (QuotientGroup.eq_one_iff _).mp ex
    have d := orderOf_dvd_natCard (⟨x,mx⟩ : H)
    rw [← Subgroup.orderOf_coe, hx, hc] at d
    exact False.elim ((by decide : ¬ 2 ∣ 7) d)
  · have t := (Subgroup.normalizer (H : Set G)).index_mul_card
    rw [e, hg] at t
    have c : Nat.card (Subgroup.normalizer (H : Set G)) = 14 := by omega
    exact congrArg Subtype.val (show (⟨h,hh⟩ : Subgroup.normalizer (H : Set G))^14 = 1 by
      rw [← c]; exact pow_card_eq_one')

lemma eigen (ρ : G →* (K ≃ₐ[k] K)) (hi : Function.Injective ρ)
    (g : G) (hg : orderOf g = 7) (r : k) (hr : r^7 = 1) :
    ∃ a : K, a ≠ 0 ∧ ρ g a = algebraMap k K r * a := by
  let f : Fin 7 → K →* K := fun i => (ρ (g^i.val)).toAlgHom.toMonoidHom
  have hf : Function.Injective f := by
    intro i j e
    have eq : g^i.val = g^j.val := hi (AlgEquiv.ext fun a => DFunLike.congr_fun e a)
    exact Fin.ext (pow_injOn_Iio_orderOf (x := g)
      (show i.val < orderOf g by rw [hg]; exact i.isLt)
      (show j.val < orderOf g by rw [hg]; exact j.isLt) eq)
  let c : Fin 7 → K := fun i => algebraMap k K (r^(6-i.val))
  have hn : ∃ a : K, (∑ i, c i * f i a) ≠ 0 := by
    by_contra! h
    have t := Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom K K).comp f hf)
      c (by ext a; simpa [Finset.sum_apply] using h a) 6
    change algebraMap k K (r^0) = 0 at t
    simp at t
  obtain ⟨a,ha⟩ := hn
  refine ⟨_,ha,?_⟩
  rw [map_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (1 : Fin 7))
  intro i
  change ρ g (algebraMap k K (r^(6-i.val)) * ρ (g^i.val) a) =
    algebraMap k K r * (algebraMap k K (r^(6-(i+1).val)) * ρ (g^(i+1).val) a)
  rw [map_mul, AlgEquiv.commutes, ← AlgEquiv.mul_apply, ← map_mul, ← pow_succ',
    ← mul_assoc, ← map_mul, ← pow_succ', Fin.val_add_one]
  split
  · subst i
    have t := pow_orderOf_eq_one g
    rw [hg] at t
    change algebraMap k K (r^0) * ρ (g^7) a = algebraMap k K (r^7) * ρ (g^0) a
    rw [hr,t,pow_zero,pow_zero]
  · rename_i h
    have l : i.val ≠ 6 := fun e => h (Fin.ext e)
    rw [show 6 - (i.val + 1) + 1 = 6 - i.val by omega]

lemma same (v : Valuation K Γ) (hv : point k v) (u : K ≃ₐ[k] K)
    (hu : ∀ a, v (u a) = v a) (a b : K) (ha : a ≠ 0) (he : v b = v a)
    (r s : k) (hr : r ≠ 0) (ea : u a = algebraMap k K r * a)
    (eb : u b = algebraMap k K s * b) : s = r := by
  have t : v (b/a) = 1 := by rw [map_div₀, he, div_self (by simp [ha])]
  obtain ⟨c,hc⟩ := hv.2.2 _ t
  have hd := v.map_sub_lt (show v (u (b/a - algebraMap k K c)) < 1 by rw [hu]; exact hc) hc
  rw [map_sub u, AlgEquiv.commutes, sub_sub_sub_cancel_right, map_div₀, eb, ea,
    mul_div_mul_comm, ← map_div₀, ← sub_one_mul, ← map_one (algebraMap k K),
    ← map_sub (algebraMap k K), map_mul, t, mul_one] at hd
  by_contra h
  rw [hv.2.1 _ (sub_ne_zero.mpr (mt (div_eq_one_iff_eq hr).mp h))] at hd
  exact lt_irrefl _ hd

lemma transport [CharZero k] (ρ : G →* (K ≃ₐ[k] K))
    (v : Valuation K Γ) (hv : point k v) (hc : Nat.card (stab ρ v) = 7)
    (ho : ∀ w : Valuation K Γ, point k w → Nat.card (stab ρ w) = 7 →
       ∃ h : G, ∀ a, w a = v (ρ h a))
    (τ : k ≃ₐ[ℚ] k) (σ : K ≃+* K)
    (hs : ∀ c : k, σ (algebraMap k K c) = algebraMap k K (τ c))
    (ht : ∀ g a, σ (ρ g a) = ρ g (σ a)) :
    ∃ h ∈ Subgroup.normalizer (stab ρ v), ∀ a, v (σ a) = v (ρ h a) := by
  let w := v.comap σ.toRingHom
  have hw : point k w := by
    refine ⟨hv.1.comp σ.surjective, ?_, ?_⟩
    · intro c hn
      change v (σ _) = 1
      rw [hs, hv.2.1 _ (by simpa using hn)]
    · intro a ha
      obtain ⟨c,ht'⟩ := hv.2.2 (σ a) ha
      refine ⟨τ.symm c, ?_⟩
      change v (σ _) < 1
      rw [map_sub σ, hs, τ.apply_symm_apply]
      exact ht'
  have eq : stab ρ w = stab ρ v := by
    ext g
    change (∀ a, v (σ (ρ g a)) = v (σ a)) ↔ ∀ a, v (ρ g a) = v a
    simp only [ht]
    exact (σ.surjective.forall (p := fun a => v (ρ g a) = v a)).symm
  obtain ⟨h,hh⟩ := ho w hw (by rw [eq,hc])
  refine ⟨h, Subgroup.mem_normalizer_iff.mpr ?_, hh⟩
  intro g
  conv_lhs => rw [← eq]
  constructor
  · intro hg a
    have t := hg (ρ h⁻¹ a)
    rw [hh, hh, ← AlgEquiv.mul_apply (ρ h) (ρ h⁻¹), ← map_mul, mul_inv_cancel,
      map_one, AlgEquiv.one_apply] at t
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    exact t
  · intro hg a
    have t := hg (ρ h a)
    rw [map_mul, map_mul, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (ρ h⁻¹) (ρ h),
      ← map_mul ρ h⁻¹ h, inv_mul_cancel, map_one, AlgEquiv.one_apply, AlgEquiv.mul_apply] at t
    rw [hh,hh]
    exact t

lemma repeatLift (ρ : G →* (K ≃ₐ[k] K)) (v : Valuation K Γ)
    (g h : G) (σ : K ≃+* K) (z : k)
    (hs : σ (algebraMap k K z) = algebraMap k K (z^53))
    (ht : ∀ g a, σ (ρ g a) = ρ g (σ a))
    (hh : ∀ a, v (σ a) = v (ρ h a)) (a : K)
    (ea : ρ g a = algebraMap k K z * a) (n : ℕ) :
    ∃ b, (∀ l, v (ρ l b) = v (ρ (h^n * l) a)) ∧
      ρ g b = algebraMap k K (z^(53^n)) * b := by
  induction n with
  | zero => exact ⟨a, by simp, by simpa using ea⟩
  | succ n ih =>
    obtain ⟨b,hb,eb⟩ := ih
    refine ⟨σ b, ?_, ?_⟩
    · intro l
      rw [← ht, hh, ← AlgEquiv.mul_apply, ← map_mul, hb, pow_succ, mul_assoc]
    · rw [← ht, eb, map_mul, map_pow, map_pow, hs, ← map_pow, ← pow_mul, pow_succ']

end OMA.Aux_mo_108451

open OMA.Aux_mo_108451

theorem OMA.solution : type_of% @OMA.S_mo_108451.main := by
  intro G k K Γ _ _ _ _ _ _ _ _ ρ hi hg x y hx hy hxy v hv hc hm ho ζ hz
  have conj : IsConjRoot ℚ (ζ^53) ζ :=
    (Polynomial.cyclotomic_eq_minpoly_rat (hz.pow_of_coprime 53 (by decide)) (by decide)).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hz (by decide))
  obtain ⟨τ,hτ⟩ := conj.exists_algEquiv
  have red (n : ℕ) : ζ^n = ζ^(n%91) := by
    simpa only [← hz.eq_orderOf] using (pow_mod_orderOf ζ n).symm
  refine ⟨τ, ?_, ?_⟩
  · rw [map_pow, hτ, ← pow_mul, red (53*7)]
  rintro ⟨σ,hs,ht⟩
  obtain ⟨h,hh,he⟩ := transport ρ v hv hc ho τ σ hs ht
  have ph := period _ hc hg x y hx hy hm h hh
  have hr : (ζ^13)^7 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  obtain ⟨a,ha,ea⟩ := eigen ρ hi _ hxy _ hr
  have es : σ (algebraMap k K (ζ^13)) = algebraMap k K ((ζ^13)^53) := by
    rw [hs, map_pow, hτ, ← pow_mul, ← pow_mul, Nat.mul_comm 53]
  obtain ⟨b,hb,eb⟩ := repeatLift ρ v (x*y) h σ _ es ht he a ea 14
  have vb := hb 1
  rw [ph, one_mul, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply] at vb
  have eq := same v hv (ρ (x*y)) hm a b ha vb _ _ (pow_ne_zero _ (hz.ne_zero (by decide))) ea eb
  rw [← pow_mul, red (13 * 53^14)] at eq
  have bad := hz.pow_inj (by decide) (by decide) eq
  exact (by decide : 13 * 53^14 % 91 ≠ 13) bad
