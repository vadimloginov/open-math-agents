import OMAStatements.S_mo_211566
import Mathlib
-- ID: mo-211566
-- UTC: 2026-12-22T11:34:58Z
-- SHA: 8350e111ea579c0292d049781e09303804ede3e4
-- Model: GPT-6
-- This proves dominance from independence of n+1 coordinates on a prime
-- hypersurface. One still needs primality and a uniform construction of
-- such forms for smooth quartics with a rational point in large dimension.
open MvPolynomial OMA.S_mo_211566

theorem OMA.partial_1 {n m : ℕ} {F : Form (n + 1)} (hF : Prime F)
    (f : Fin (n + 2) → Form n) (hm : 0 < m)
    (hf : ∀ i, (f i).IsHomogeneous m) (hz : bind₁ f F = 0)
    (s : Fin (n + 1) → Fin (n + 2)) (hi : AlgebraicIndependent ℚ (f ∘ s)) :
    UnirationalOverQ F := by
  refine ⟨m, f, hm, ?_, hf, hz, ?_⟩
  · intro h
    exact hi.ne_zero 0 (by simp [h])
  intro d G _ hG
  by_contra hn
  -- A nonzero kernel element adds one independent variable to any lift.
  have step : ∀ {A B ι : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
      [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (x : ι → A) (a : A),
      AlgebraicIndependent ℚ (φ ∘ x) → a ≠ 0 → φ a = 0 →
      AlgebraicIndependent ℚ (fun o : Option ι => o.elim a x) := by
    intro A B ι _ _ _ _ _ φ x a hx ha hφ
    apply ((hx.of_comp φ).option_iff_transcendental a).mpr
    intro halg
    obtain ⟨r, hr, hd⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
    have hzero := map_dvd φ hd
    rw [hφ, zero_dvd_iff] at hzero
    have hr' : r.val ∈ (aeval (R := ℚ) x).range :=
      SetLike.le_def.mp (Algebra.adjoin_range_eq_range_aeval ℚ x).le r.property
    obtain ⟨p, hp⟩ := hr'
    change aeval x p = r.val at hp
    change φ r.val = 0 at hzero
    rw [← hp] at hzero
    have he : φ.comp (aeval x) = aeval (φ ∘ x) := by ext; simp
    rw [← AlgHom.comp_apply, he] at hzero
    have h0 : p = 0 := (algebraicIndependent_iff_injective_aeval.mp hx)
      (hzero.trans (map_zero (aeval (R := ℚ) (φ ∘ x))).symm)
    apply hr
    apply Subtype.ext
    rw [← hp, h0, map_zero]
    rfl
  let I : Ideal (Form (n + 1)) := Ideal.span {F}
  have : I.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr hF
  let q := Ideal.Quotient.mkₐ ℚ I
  let φ := Ideal.Quotient.liftₐ I (bind₁ f) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hz, zero_mul])
  let x : Fin (n + 1) → Form (n + 1) := fun i => X (s i)
  have hi' : AlgebraicIndependent ℚ (φ ∘ (q ∘ x)) := by
    change AlgebraicIndependent ℚ (bind₁ f ∘ x)
    simpa [Function.comp_def, x] using hi
  have hg : q G ≠ 0 := fun h =>
    hn (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have h1 := step φ (q ∘ x) (q G) hi' hg hG
  let y := fun o : Option (Fin (n + 1)) => o.elim G x
  have h2 : AlgebraicIndependent ℚ (q ∘ y) := by
    have he : q ∘ y = fun o : Option (Fin (n + 1)) => o.elim (q G) (q ∘ x) := by
      funext o
      cases o <;> rfl
    rw [he]
    exact h1
  have h3 := step q y F h2 hF.ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)))
  have hb := h3.cardinalMk_le_trdeg
  unfold Form at hb
  rw [trdeg_of_isDomain, Cardinal.mk_option, Cardinal.mk_option, Cardinal.mk_fin,
    Cardinal.mk_fin, Cardinal.lift_id] at hb
  norm_cast at hb
  omega
