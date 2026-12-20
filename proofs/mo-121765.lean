import OMAStatements.S_mo_121765
import Mathlib

-- Problem: mo-121765
-- Upstream: https://mathoverflow.net/questions/121765
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial WeierstrassCurve OMA.S_mo_121765

namespace OMA.Aux_mo_121765

lemma disc {F : Type} [Field F] [CharP F 2] {t : F} (ht : t ≠ 0) :
    (E t).Δ ≠ 0 := by
  have h4 : (4 : F) = 0 := by
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    linear_combination 2 * h2
  simp [Δ, b₂, b₄, b₆, b₈, E, h4, ht]

lemma noRoot (z : K) (hz : z ^ 2 = RatFunc.X) : False := by
  have hn : z ≠ 0 := by
    intro h
    apply RatFunc.X_ne_zero (K := ZMod 2)
    rw [← hz, h]
    simp
  rw [sq] at hz
  have hd := congrArg RatFunc.intDegree hz
  rw [RatFunc.intDegree_mul hn hn, RatFunc.intDegree_X] at hd
  omega

lemma descent {L : Type} [Field L] (a : K →+* L) (y : L)
    (hy : y ^ 2 = a RatFunc.X) (I : Ideal K[X]) :
    Ideal.map (mapRingHom a) I ≠ Ideal.span {X - C y} := by
  intro he
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {p} at hp
  rw [hp, Ideal.map_span, Set.image_singleton] at he
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  change (X - C y) * (u : L[X]) = p.map a at hu
  rw [← hcu] at hu
  have h0 := congrArg (fun q : L[X] => q.coeff 0) hu
  have h1 := congrArg (fun q : L[X] => q.coeff 1) hu
  simp [coeff_mul_C, coeff_sub] at h0 h1
  apply noRoot (-(p.coeff 0) / p.coeff 1)
  apply a.injective
  rw [map_pow, map_div₀, map_neg, ← h0, ← h1, neg_neg, mul_div_cancel_right₀ _ hc.ne_zero, hy]

lemma pair {G : Type} [AddCommGroup G] (P : G) (hp : P + P = 0) :
    ∃ N : AddSubgroup G, ∀ Q, Q ∈ N ↔ Q = 0 ∨ Q = P := by
  refine ⟨{ carrier := {Q | Q = 0 ∨ Q = P}
            zero_mem' := Or.inl rfl
            add_mem' := ?_
            neg_mem' := ?_ }, fun _ => Iff.rfl⟩
  · rintro x z (rfl | rfl) (rfl | rfl) <;> simp [hp]
  · have hn : -P = P := neg_eq_of_add_eq_zero_left hp
    rintro x (rfl | rfl) <;> simp [hn]

end OMA.Aux_mo_121765

open OMA.Aux_mo_121765

theorem OMA.solution : type_of% @OMA.S_mo_121765.main := by
  intro t
  refine ⟨disc RatFunc.X_ne_zero, ?_⟩
  intro L _ _ _ _ a
  let : CharP L 2 := charP_of_injective_ringHom a.injective 2
  have ht : a t ≠ 0 := (map_ne_zero_iff a a.injective).mpr RatFunc.X_ne_zero
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a t) (show 0 < 2 by decide)
  have hn : y ≠ 0 := by
    intro he
    apply ht
    rw [← hy, he]
    simp
  have h : (E (a t)).Nonsingular 0 y := by
    simp [Affine.nonsingular_iff', Affine.equation_iff, E, hy, hn]
  refine ⟨disc ht, y, h, ?_⟩
  intro P
  have hp : P + P = 0 := by
    apply Affine.Point.add_self_of_Y_eq
    simp [Affine.negY, E, CharTwo.neg_eq]
  refine ⟨hy, Affine.Point.some_ne_zero h, hp, pair P hp, ?_, descent a y hy⟩
  intro σ
  have hs : σ y ^ 2 = y ^ 2 := by
    rw [← map_pow, hy, σ.commutes]
  simpa [CharTwo.neg_eq] using sq_eq_sq_iff_eq_or_eq_neg.mp hs
