import OMAStatements.S_mo_281435
import Mathlib

-- Problem: mo-281435
-- Upstream: https://mathoverflow.net/questions/281435
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_281435

lemma descend (h : type_of% @OMA.S_mo_281435.main)
    (k A : Type) [Field k] [Field A] [Algebra k A] [FiniteDimensional k A]
    [CharP A 2] (x : A) (c : k) (hc : x ^ 2 = algebraMap k A c) :
    ∃ b : k, algebraMap k A b = x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : A) ≠ 0)
  have form : OMA.S_mo_281435.HasFrobeniusForm k A := by
    refine ⟨f, fun a ha => ?_⟩
    by_contra hn
    have := ha a⁻¹
    rw [mul_inv_cancel₀ hn, hf] at this
    exact one_ne_zero this
  have hj := h k A A form form
  have hb : (⊥ : Ideal A).jacobson = ⊥ := Ideal.jacobson_eq_self_of_isMaximal
  rw [hb, Ideal.map_bot, Ideal.map_bot, sup_bot_eq] at hj
  have hz : (2 : A ⊗[k] A) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
      (show (2 : A) = 0 from by exact_mod_cast CharP.cast_eq_zero A 2)
  have he : x ⊗ₜ[k] (1 : A) = (1 : A) ⊗ₜ[k] x := by
    apply sub_eq_zero.mp
    apply Ideal.mem_bot.mp
    rw [← hj]
    apply Ideal.radical_le_jacobson
    refine ⟨2, Ideal.mem_bot.mpr ?_⟩
    rw [sub_sq, hz, zero_mul, zero_mul, sub_zero, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, hc, Algebra.TensorProduct.tmul_one_eq_one_tmul,
      ← two_mul, hz, zero_mul]
  refine ⟨f x, ?_⟩
  have hh := congrArg (fun z => TensorProduct.lid k A (f.rTensor A z)) he
  simpa [hf, Algebra.smul_def] using hh

end OMA.Aux_mo_281435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro h
  let L := RatFunc (ZMod 2)
  let K := (frobenius L 2).fieldRange
  let x : L := RatFunc.X
  let c : K := ⟨x ^ 2, x, frobenius_def 2 x⟩
  have hc : x ^ 2 = algebraMap K L c := rfl
  have hi : IsIntegral K x := IsIntegral.of_pow (n := 2) (by decide)
    (hc.symm ▸ (isIntegral_algebraMap (R := K) (A := L) (x := c)))
  let E := IntermediateField.adjoin K ({x} : Set L)
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hi
  let y : E := ⟨x, IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  have hy : y ^ 2 = algebraMap K E c := by
    apply Subtype.ext
    exact hc
  obtain ⟨b, hb⟩ := OMA.Aux_mo_281435.descend h K E y c hy
  have bx : (b : L) = x := congrArg (fun z : E => (z : L)) hb
  obtain ⟨z, hz⟩ := b.property
  have ez : z ^ 2 = x := (frobenius_def 2 z).symm.trans (hz.trans bx)
  have nz : z ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide)] at ez
    exact RatFunc.X_ne_zero ez.symm
  rw [sq] at ez
  have hd := RatFunc.intDegree_mul nz nz
  rw [ez, show x = RatFunc.X from rfl, RatFunc.intDegree_X] at hd
  omega
