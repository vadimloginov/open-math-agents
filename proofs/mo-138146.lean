import OMAStatements.S_mo_138146
import Mathlib

-- Problem: mo-138146
-- Upstream: https://mathoverflow.net/questions/138146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_138146 CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_138146.main := by
  let _ : HasDerivedCategory (ModuleCat.{0} QuotientRing) := HasDerivedCategory.standard _
  have h2 : (2 : ℤ) ∈ relationIdeal := Ideal.subset_span rfl
  have hc : evalZero ≫ quotientMap = evalTwo ≫ quotientMap := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    simp [evalZero, evalTwo, quotientMap]
    exact ((Ideal.Quotient.eq_zero_iff_mem (a := (2:ℤ))).mpr h2).symm
  refine ⟨hc, ⟨?_⟩, ?_⟩
  · refine Cofork.IsColimit.mk _ (fun s => CommAlgCat.ofHom
      (Ideal.Quotient.liftₐ relationIdeal (Cofork.π s).hom ?_)) ?_ ?_
    · intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have := congrArg (fun f => f.hom Polynomial.X) (Cofork.condition s)
      simp [evalZero, evalTwo] at this
      simp only [map_mul, map_ofNat]; rw [← this]; try simp
    · intro s; apply CommAlgCat.hom_ext; ext
    · intro s m hm
      apply CommAlgCat.hom_ext
      apply Ideal.Quotient.algHom_ext
      ext
  · rintro ⟨hl⟩
    have hid : 𝟙 quotientComplex = 0 := Cofork.IsColimit.hom_ext hl (by simp)
    have hz : IsZero quotientComplex := (IsZero.iff_id_eq_zero _).mpr hid
    have hz3 : IsZero (ModuleCat.of QuotientRing relationIdeal.Cotangent) :=
      ((DerivedCategory.homologyFunctor _ (-1)).map_isZero hz).of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app _).symm
    have hs := (ModuleCat.isZero_iff_subsingleton).mp hz3
    have := hs.elim (relationIdeal.toCotangent ⟨2, h2⟩) 0
    rw [Ideal.toCotangent_eq_zero] at this
    change (2:ℤ) ∈ Ideal.span ({2} : Set ℤ) ^ 2 at this
    rw [Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at this
    norm_num at this
