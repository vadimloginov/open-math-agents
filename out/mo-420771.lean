import OMAStatements.S_mo_420771
import Mathlib
-- ID: mo-420771
-- UTC: 2026-12-25T16:53:02Z
-- SHA: e820ca5994bcf57344b1b44cd0158272474aa396
-- Model: GPT-6
open OMA.S_mo_420771
open Polynomial Matrix Representation Module
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_420771.main := by
  classical
  intro p hp k fk ck G gr fg θ
  have same (d : ℕ) (ρ : Representation k G (Fin d → k)) (x u : G)
      (hx : Commute x u) (hu : ∃ m : ℕ, u ^ p ^ m = 1) :
      brauerLift θ ρ (x * u) = brauerLift θ ρ x := by
    obtain ⟨m,hm⟩ := hu
    have e : (ρ (x*u)).charpoly = (ρ x).charpoly := by
      let b := Pi.basisFun k (Fin d)
      rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix (ρ x) b]
      cases (isEmpty_or_nonempty (Fin d)).symm with
      | inr h => exact congr_arg Matrix.charpoly (Subsingleton.elim _ _)
      | inl h =>
        apply (frobenius_inj k[X] p).iterate m
        repeat' rw [iterate_frobenius (R := k[X])]
        unfold Matrix.charpoly
        rw [← coe_detMonoidHom,
          ← (detMonoidHom : Matrix (Fin d) (Fin d) k[X] →* k[X]).map_pow,
          ← (detMonoidHom : Matrix (Fin d) (Fin d) k[X] →* k[X]).map_pow]
        apply congr_arg (detMonoidHom : Matrix (Fin d) (Fin d) k[X] →* k[X])
        refine matPolyEquiv.injective ?_
        rw [map_pow, map_pow, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix,
          sub_pow_char_pow_of_commute p m (C _).commute_X,
          sub_pow_char_pow_of_commute p m (C _).commute_X,
          ← C_pow, ← C_pow, LinearMap.toMatrix_pow, LinearMap.toMatrix_pow,
          ← map_pow, ← map_pow, hx.mul_pow, hm, mul_one]
    unfold brauerLift
    rw [e]
  have trivialAction (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (W : Representation ℂ G V) (hs : InBrauerSpan θ W.character)
      (u : G) (hu : ∃ m : ℕ, u ^ p ^ m = 1) : W u = 1 := by
    obtain ⟨m,hm⟩ := hu
    obtain ⟨r,d,ρ,c,hc⟩ := hs
    let H := Subgroup.zpowers u
    let R : Representation ℂ H V := MonoidHom.comp W H.subtype
    have const (g : H) : R.character g = (finrank ℂ V : ℂ) := by
      change W.character g.val = _
      rw [← W.char_one, hc, hc]
      have hg : g.val ^ p ^ m = 1 := by
        obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp g.property
        rw [← hz, ← zpow_natCast, ← _root_.zpow_mul, mul_comm z, _root_.zpow_mul, zpow_natCast, hm, _root_.one_zpow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show brauerLift θ (ρ i) g.val = brauerLift θ (ρ i) 1 by
        simpa using same (d i) (ρ i) 1 g.val (Commute.one_left _) ⟨m,hg⟩]
    letI : Fintype H := Fintype.ofFinite H
    have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    letI : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hn
    have ht : R.invariants = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hh := R.card_inv_mul_sum_char_eq_finrank
      simp only [const, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
        nsmul_eq_mul, inv_mul_cancel_left₀ hn] at hh
      exact_mod_cast hh.symm
    apply LinearMap.ext
    intro v
    exact (R.mem_invariants v).mp (by rw [ht]; trivial) ⟨u,Subgroup.mem_zpowers u⟩
  refine ⟨same, ?_, trivialAction, ?_⟩
  · intro ft d ρ g
    have e : (ρ (g ^ Fintype.card k)).charpoly = (ρ g).charpoly := by
      let b := Pi.basisFun k (Fin d)
      rw [map_pow, ← LinearMap.charpoly_toMatrix _ b, ← LinearMap.toMatrix_pow,
        FiniteField.Matrix.charpoly_pow_card, LinearMap.charpoly_toMatrix]
    unfold brauerLift
    rw [e]
  · intro simple hd V av mv fv W hw hs
    obtain ⟨g,hg⟩ := hw
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' p hd
    have hker : u ∈ W.ker := MonoidHom.mem_ker.mpr
      (trivialAction V W hs u ⟨1, by rw [pow_one, ← hu, pow_orderOf_eq_one]⟩)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W.ker inferInstance with hb|ht
    · rw [hb, Subgroup.mem_bot] at hker
      rw [hker, orderOf_one] at hu
      exact hp.out.ne_one hu.symm
    · exact hg (MonoidHom.mem_ker.mp (show g ∈ W.ker by rw [ht]; trivial))
