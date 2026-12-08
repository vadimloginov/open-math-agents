import OMAStatements.S_mo_121018
import Mathlib

-- Problem: mo-121018
-- Upstream: https://mathoverflow.net/questions/121018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux121018

theorem part1 {k E : Type} [Field k] [Field E] [Algebra k E] (W : Submodule k E)
    (hW : ∀ x : Eˣ, ∀ w ∈ W, (x : E) * w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [eq_top_iff]
  intro e _
  by_cases he : e = 0
  · rw [he]; exact W.zero_mem
  have := hW (Units.mk0 (e * w⁻¹) (mul_ne_zero he (inv_ne_zero hw0))) w hw
  simpa [mul_assoc, inv_mul_cancel₀ hw0] using this

theorem forward {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (hp : (Module.finrank k E).Prime) (V1 V2 : Submodule k E) (hc : IsCompl V1 V2)
    (h1 : V1 ≠ ⊥) (h2 : V2 ≠ ⊥) (x : Eˣ) (hx : (x : E) ∉ Set.range (algebraMap k E))
    (hV : ∀ v ∈ V1, (x : E) * v ∈ V1) : False := by
  let S : Subalgebra k E :=
    { carrier := {e | ∀ v ∈ V1, e * v ∈ V1}
      mul_mem' := by
        intro a b ha hb v hv
        rw [mul_assoc]; exact ha _ (hb v hv)
      add_mem' := by
        intro a b ha hb v hv
        rw [add_mul]; exact V1.add_mem (ha v hv) (hb v hv)
      algebraMap_mem' := by
        intro c v hv
        rw [← Algebra.smul_def]; exact V1.smul_mem c hv }
  have hadj : Algebra.adjoin k {(x : E)} ≤ S := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hV
  have halg : IsAlgebraic k (x : E) := Algebra.IsAlgebraic.isAlgebraic _
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg
  have hdvd : Module.finrank k (IntermediateField.adjoin k {(x : E)}) ∣ Module.finrank k E :=
    Module.finrank_dvd_finrank_right k _ E
  rcases (Nat.dvd_prime hp).1 hdvd with h | h
  · rw [IntermediateField.finrank_eq_one_iff] at h
    apply hx
    rw [← IntermediateField.mem_bot, ← h]
    exact IntermediateField.mem_adjoin_simple_self k _
  · have htop : IntermediateField.adjoin k {(x : E)} = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [h, IntermediateField.finrank_top'])
    have hall : ∀ e : E, e ∈ S := by
      intro e
      apply hadj
      rw [← hsub]
      show e ∈ IntermediateField.adjoin k {(x : E)}
      rw [htop]; exact IntermediateField.mem_top
    rcases part1 V1 (fun u w hw => hall u w hw) with h' | h'
    · exact h1 h'
    · apply h2
      have := hc.inf_eq_bot
      rwa [h', top_inf_eq] at this


theorem backward_of_field {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (F : IntermediateField k E) (hF1 : Module.finrank k F ≠ 1)
    (hF2 : 2 ≤ Module.finrank F E) :
    ∃ V1 V2 : Submodule k E, IsCompl V1 V2 ∧ V1 ≠ ⊥ ∧ V2 ≠ ⊥ ∧
        ∃ x : Eˣ, (x : E) ∉ Set.range (algebraMap k E) ∧
          (∀ v ∈ V1, (x : E) * v ∈ V1) ∧ (∀ v ∈ V2, (x : E) * v ∈ V2) := by
  have hFb : F ≠ ⊥ := fun h => hF1 (IntermediateField.finrank_eq_one_iff.2 h)
  obtain ⟨y, hyF, hyb⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hFb)
  have hy0 : y ≠ 0 := by
    rintro rfl; exact hyb (zero_mem _)
  let W1 : Submodule F E := Submodule.span F {(1 : E)}
  obtain ⟨W2, hW⟩ := Submodule.exists_isCompl W1
  have hW1 : W1 ≠ ⊥ := by
    intro h
    have : (1 : E) ∈ W1 := Submodule.subset_span rfl
    rw [h, Submodule.mem_bot] at this
    exact one_ne_zero this
  have hW1t : W1 ≠ ⊤ := by
    intro h
    have h1 : Module.finrank F W1 ≤ 1 := by
      have := finrank_span_le_card (R := F) ({(1 : E)} : Set E)
      simpa using this
    rw [h, finrank_top] at h1
    omega
  have hW2 : W2 ≠ ⊥ := by
    intro h
    rw [h] at hW
    exact hW1t (eq_top_of_isCompl_bot hW)
  refine ⟨W1.restrictScalars k, W2.restrictScalars k,
    (Submodule.isCompl_restrictScalars_iff k).2 hW,
    fun h => hW1 ((Submodule.restrictScalars_eq_bot_iff k F E).1 h),
    fun h => hW2 ((Submodule.restrictScalars_eq_bot_iff k F E).1 h), Units.mk0 y hy0, ?_, ?_, ?_⟩
  · intro h
    exact hyb (IntermediateField.mem_bot.2 h)
  · intro v hv
    exact W1.smul_mem (⟨y, hyF⟩ : F) hv
  · intro v hv
    exact W2.smul_mem (⟨y, hyF⟩ : F) hv

end OMA.Aux121018

theorem OMA.solution : type_of% @OMA.S_mo_121018.main := by
  intro k E _ _ _ _ n hn h2
  have : FiniteDimensional k E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite k
  refine ⟨fun W hW => OMA.Aux121018.part1 W hW, ⟨?_, ?_⟩⟩
  · rintro ⟨V1, V2, hc, h1, h2', x, hx, hV1, -⟩ hp
    rw [← hn] at hp
    exact OMA.Aux121018.forward hp V1 V2 hc h1 h2' x hx hV1
  · intro hnp
    obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 h2 hnp
    let p := ringChar k
    have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    have : NeZero d := ⟨by omega⟩
    have hdvd : Module.finrank k (FiniteField.Extension k p d) ∣ Module.finrank k E := by
      rw [FiniteField.finrank_extension, hn]; exact hd
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
    have hFd : Module.finrank k f.fieldRange = d := by
      rw [← (AlgHom.equivFieldRange f).toLinearEquiv.finrank_eq, FiniteField.finrank_extension]
    have hmul := Module.finrank_mul_finrank k f.fieldRange E
    rw [hFd, hn] at hmul
    apply OMA.Aux121018.backward_of_field f.fieldRange (by omega)
    by_contra hlt
    push Not at hlt
    interval_cases h : Module.finrank f.fieldRange E <;> omega

