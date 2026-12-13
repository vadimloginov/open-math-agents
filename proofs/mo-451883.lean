import OMAStatements.S_mo_451883
import Mathlib

-- Problem: mo-451883
-- Upstream: https://mathoverflow.net/questions/451883
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_451883
namespace OMA.Aux_mo_451883

theorem criterion :
    (∀ {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R) (s : R → E),
      IsEquivExt actA actE actR ι π →
      IsSplitting π s →
      ∃ (rho : R → A → A) (c : G → R → A),
        (∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹) ∧
        (∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹) ∧
        IsAddGroupAct rho ∧
        (∀ h r₁ r₂, c h (r₁ * r₂) = c h r₁ + rho (actR h r₁) (c h r₂)) ∧
        (∀ h₁ h₂ r, c (h₁ * h₂) r = actA h₁ (c h₂ r) + c h₁ (actR h₂ r)) ∧
        ((∃ s' : R → E, IsEquivSplitting actE actR π s') ↔
          (∃ d : R → A, IsOneCocycle rho d ∧
            ∀ h r, c h r = d (actR h r) - actA h (d r)))) := by
  intro G A E R _ _ _ _ a e b i p s H S
  obtain ⟨_, he, hb, hi, inj, hp, ker, ai, pe⟩ := H
  have piInv (x : E) : p x⁻¹ = (p x)⁻¹ := map_inv (MonoidHom.mk' p hp) x
  have piI (x : A) : p (i x) = 1 := (ker _).mpr ⟨x, rfl⟩
  have lift (x : E) (r : R) (h : p x = r) : ∃ t, i t = x * (s r)⁻¹ :=
    (ker _).mp (by rw [hp, piInv, S.2, h, mul_inv_cancel])
  have hr (r : R) (x : A) : ∃ t, i t = s r * i x * (s r)⁻¹ :=
    lift _ _ (by rw [hp, piI, mul_one, S.2])
  have hc (g : G) (r : R) : ∃ t, i t = e g (s r) * (s (b g r))⁻¹ :=
    lift _ _ (by rw [pe, S.2])
  choose f F using hr
  choose c C using hc
  refine ⟨f, c, F, C, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x
      apply inj
      have u : s 1 = 1 := map_one (MonoidHom.mk' s S.1)
      simp [F, u]
    · intro r t x
      apply inj
      rw [F, F, F, S.1]
      group
    · intro r x y
      apply inj
      rw [F, hi, hi, F, F]
      group
  · intro g r t
    apply inj
    rw [C, hi, F, C, C, S.1, he.2.2, hb.2.2, S.1]
    group
  · intro g h r
    apply inj
    have ei (x : E) : e g x⁻¹ = (e g x)⁻¹ := map_inv (MonoidHom.mk' _ (he.2.2 g)) x
    rw [C, hi, ai, C, C, he.2.1, hb.2.1, he.2.2, ei]
    group
  · constructor
    · rintro ⟨t, T, eq⟩
      choose d D using fun r => lift (t r) r (T.2 r)
      refine ⟨d, ?_, ?_⟩
      · intro r u
        apply inj
        rw [D, hi, F, D, D, T.1, S.1]
        group
      · intro g r
        symm
        apply sub_eq_iff_eq_add.mpr
        rw [add_comm]
        apply inj
        have ei (x : E) : e g x⁻¹ = (e g x)⁻¹ := map_inv (MonoidHom.mk' _ (he.2.2 g)) x
        rw [hi, ai, D, C, D, eq, he.2.2, ei]
        group
    · rintro ⟨d, D, eq⟩
      refine ⟨fun r => i (d r) * s r, ⟨?_, ?_⟩, ?_⟩
      · intro r t
        dsimp
        rw [D r t, hi, F, S.1]
        group
      · intro r
        simp [hp, piI, S.2]
      · intro g r
        dsimp
        have k := sub_eq_iff_eq_add.mp (eq g r).symm
        rw [add_comm] at k
        rw [k, hi, ai, C, he.2.2]
        group

end OMA.Aux_mo_451883

open OMA.Aux_mo_451883

theorem OMA.solution : type_of% @OMA.S_mo_451883.main := by
  refine ⟨criterion, ?_, ?_⟩
  · intro G A E R _ _ _ _ _ a e b i p s H S div
    obtain ⟨v, hv, vh⟩ := div
    obtain ⟨f, c, _, _, hf, cr, cg, iff⟩ := criterion a e b i p s H S
    have B := H.2.2.1
    have cancel (g : G) (r : R) : b g (b g⁻¹ r) = r := by
      rw [← B.2.1, mul_inv_cancel, B.1]
    let t (r : R) (g : G) := c g (b g⁻¹ r)
    let d (r : R) := v (∑ g, t r g)
    have D (r : R) : Fintype.card G • d r = ∑ g, t r g := hv _
    have inj : Function.Injective (fun x : A => Fintype.card G • x) :=
      Function.LeftInverse.injective (g := v) vh
    refine iff.mpr ⟨d, ?_, ?_⟩
    · intro r u
      let F := AddMonoidHom.mk' (f r) (hf.2.2 r)
      change d (r * u) = d r + F (d u)
      apply inj
      dsimp only
      rw [smul_add, ← map_nsmul, D, D, D, map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      dsimp only [t]
      rw [B.2.2, cr, cancel]
      rfl
    · intro h r
      let L := AddMonoidHom.mk' (a h) (H.1.2.2 h)
      change c h r = d (b h r) - L (d r)
      rw [eq_sub_iff_add_eq, add_comm]
      apply inj
      dsimp only
      rw [smul_add, ← map_nsmul, D, D, map_sum]
      have k : Fintype.card G • c h r = ∑ _g : G, c h r := by simp
      rw [k, ← Finset.sum_add_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
      intro g
      change L (c g (b g⁻¹ r)) + c h r = c (h * g) (b (h * g)⁻¹ (b h r))
      rw [mul_inv_rev, B.2.1, ← B.2.1 h⁻¹ h, inv_mul_cancel, B.1, cg, cancel]
      rfl
  · let K := ZMod 2
    let M := Multiplicative K
    let u : K ≃ M := Multiplicative.ofAdd
    let z : M ≃ K := Multiplicative.toAdd
    let e (g : M) (x : M × M) := (u (z x.1 + z g * z x.2), x.2)
    refine ⟨M, K, M × M, M, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ x => x, e, fun _ x => x, fun x => (u x, 1), Prod.snd, ?_, ?_, ?_⟩
    · refine ⟨⟨by intros; rfl, by intros; rfl, by intros; rfl⟩, ?_,
        ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro x
          refine Prod.ext ?_ rfl
          change u (z x.1 + 0 * z x.2) = x.1
          rw [zero_mul, add_zero]
          rfl
        · intro g h x
          refine Prod.ext ?_ rfl
          apply z.injective
          change z x.1 + (z g + z h) * z x.2 = z x.1 + z h * z x.2 + z g * z x.2
          ring
        · intro g x y
          refine Prod.ext ?_ rfl
          apply z.injective
          change z x.1 + z y.1 + z g * (z x.2 + z y.2) =
            z x.1 + z g * z x.2 + (z y.1 + z g * z y.2)
          ring
      · intro x y
        exact Prod.ext rfl (one_mul _).symm
      · intro x y h
        exact u.injective (congrArg Prod.fst h)
      · intros
        rfl
      · rintro ⟨x, y⟩
        constructor
        · intro h
          exact ⟨z x, Prod.ext rfl h.symm⟩
        · rintro ⟨a, h⟩
          exact (congrArg Prod.snd h).symm
      · intro g x
        refine Prod.ext ?_ rfl
        change u x = u (x + z g * 0)
        rw [mul_zero, add_zero]
      · intros
        rfl
    · exact ⟨fun r => (1, r), fun _ _ => Prod.ext (one_mul _).symm rfl, fun _ => rfl⟩
    · rintro ⟨s, S, H⟩
      have h := congrArg (fun x : M × M => z x.1) (H (u 1) (u 1))
      have k : (s (u 1)).2 = u 1 := S.2 _
      change z (s (u 1)).1 = z (s (u 1)).1 + 1 * z (s (u 1)).2 at h
      rw [k, one_mul] at h
      exact one_ne_zero (show (1 : K) = 0 from (add_left_cancel (h.symm.trans (add_zero _).symm)))
