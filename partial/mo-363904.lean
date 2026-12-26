import OMAStatements.S_mo_363904
import Mathlib
-- ID: mo-363904
-- UTC: 2026-12-26T12:52:21Z
-- SHA: b2e0813a0e96b41520f949767802ba764a1de428
-- Model: GPT-6

-- Interpolation for two fibers of any proper flat family over affine space.
-- The missing step is to realize arbitrary given curves in such a family
-- or to establish interpolation on a more general parameter scheme.
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_363904

theorem OMA.partial_1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {σ : Type} {T : Scheme.{0}} (F : T ⟶ Spec (CommRingCat.of (MvPolynomial σ ℤ)))
    [IsProper F] [Flat F]
    (u : MvPolynomial σ ℤ →+* ZMod p) (v : MvPolynomial σ ℤ →+* ZMod q) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℤ)),
      IsProper f ∧ Flat f ∧
      Nonempty (fiberOverPrime f p ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom u))).obj (Over.mk F)) ∧
      Nonempty (fiberOverPrime f q ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom v))).obj (Over.mk F)) := by
  let : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hne)
  let z (i : σ) := e.symm (u (MvPolynomial.X i), v (MvPolynomial.X i))
  let t : MvPolynomial σ ℤ →+* ℤ := MvPolynomial.eval fun i => ((z i).val : ℤ)
  have both (i : σ) : ((t (MvPolynomial.X i) : ZMod p), (t (MvPolynomial.X i) : ZMod q)) =
      (u (MvPolynomial.X i), v (MvPolynomial.X i)) := by
    have H := congrArg e (ZMod.natCast_zmod_val (z i))
    rw [map_natCast, show e (z i) = _ from e.apply_symm_apply _] at H
    simpa [t, Prod.ext_iff] using H
  let s := Spec.map (CommRingCat.ofHom t)
  refine ⟨_, pullback.snd F s, inferInstance, inferInstance, ?_, ?_⟩
  all_goals
    refine ⟨((Over.pullbackComp _ s).app (Over.mk F)).symm ≪≫ ?_⟩
    unfold s
    apply eqToIso
    apply congrArg (fun m => (Over.pullback m).obj (Over.mk F))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun r => Spec.map (CommRingCat.ofHom r))
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      first | exact congrArg Prod.fst (both i) | exact congrArg Prod.snd (both i)
