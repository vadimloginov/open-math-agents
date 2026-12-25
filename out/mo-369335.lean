import OMAStatements.S_mo_369335
import Mathlib
-- ID: mo-369335
-- UTC: 2026-12-25T15:53:09Z
-- SHA: 4d635927d0ee7a57c7fdfa1f51a7064272ab8422
-- Model: GPT-6

open OMA.S_mo_369335
open MvPolynomial
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_369335.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P H _ _ _ f hf ho
    have hr : IsIrreducible (Set.range f) := by
      simpa using (IrreducibleSpace.isIrreducible_univ P).image f hf.continuousOn
    have aux (Z : Set H) (hZ : IsIrreducible Z) (h : (Z ∩ Set.range f).Nonempty) :
        Z ⊆ closure (Set.range f) :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2 ho h).trans
        (closure_mono Set.inter_subset_right)
    constructor
    · refine ⟨hr.closure, fun Z hZ h => aux Z hZ ?_⟩
      obtain ⟨x,hx⟩ := hr.1
      exact ⟨x,h (subset_closure hx),hx⟩
    · intro Z hZ h
      have hs := aux Z hZ.1 h
      exact Set.Subset.antisymm hs (hZ.2 hr.closure hs)
  · intro E B _ _ _ p hp hs hf
    apply (irreducibleSpace_def E).mpr
    have ht := (IrreducibleSpace.isIrreducible_univ B).preimage_of_isPreirreducible_fiber
      p hp (fun b => (hf b).2) (by rw [hs.range_eq]; simp)
    simpa using ht
  · intro A R _ _ _ _ _
    have hc := PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A R)
      (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral A R))
      _ (Algebra.isOpen_etaleLocus (R := A) (A := R)).isClosed_compl
    convert hc.isOpen_compl using 1
    ext x
    simp [Set.mem_image]
    exact forall_congr' fun _ => not_imp_not.symm
  · suffices h : ∀ (k : Type) [Field k] (n d : ℕ) (a : Fin n → Fin d → k), Function.Injective a →
        Module.finrank k (Tangent (pointsIdeal a)) = n * d from
      ⟨h, fun k _ a ha => h k 8 4 a ha⟩
    intro k _ n d a ha
    classical
    let S := MvPolynomial (Fin d) k
    let I := pointsIdeal a
    let Q := S ⧸ I
    let q := Ideal.Quotient.mk I
    have mem (f : S) : f ∈ I ↔ ∀ i, eval (a i) f = 0 := by
      unfold I pointsIdeal
      rw [Submodule.mem_iInf]
      exact Iff.rfl
    let e (i : Fin n) : Q →ₐ[k] k :=
      Ideal.Quotient.liftₐ I (aeval (a i)) (fun f hf => by
        rw [aeval_eq_eval]; exact (mem f).mp hf i)
    have eq (i : Fin n) (f : S) : e i (q f) = eval (a i) f := by
      change aeval (a i) f = _
      rw [aeval_eq_eval]
    have sep (i : Fin n) : ∃ b : S, eval (a i) b = 1 ∧ ∀ l, l ≠ i → eval (a l) b = 0 := by
      have aux (t : Finset (Fin n)) (ht : i ∉ t) :
          ∃ b : S, eval (a i) b = 1 ∧ ∀ l ∈ t, eval (a l) b = 0 := by
        induction t using Finset.induction_on with
        | empty => exact ⟨1, map_one _, by simp⟩
        | @insert l t _ ih =>
          simp only [Finset.mem_insert, not_or] at ht
          obtain ⟨b,hb,hb'⟩ := ih ht.2
          obtain ⟨j,hj⟩ := Function.ne_iff.mp (ha.ne ht.1)
          refine ⟨b * ((X j - C (a l j)) * C (a i j - a l j)⁻¹), ?_, ?_⟩
          · simp [hb, sub_ne_zero.mpr hj]
          · intro r hr
            rcases Finset.mem_insert.mp hr with rfl|hr
            · simp
            · rw [map_mul, hb' r hr, zero_mul]
      obtain ⟨b,hb,hb'⟩ := aux (Finset.univ.erase i) (by simp)
      exact ⟨b,hb,fun l hl => hb' l (by simp [hl])⟩
    choose b hb hb' using sep
    let w (i : Fin n) (f : S) : I := ⟨b i * (f - C (eval (a i) f)), by
      apply (mem _).mpr
      intro l
      by_cases h : l = i
      · subst l; simp
      · rw [map_mul, hb' i l h, zero_mul]⟩
    let L : Tangent I →ₗ[k] (Fin n × Fin d → k) :=
      { toFun := fun u ij => e ij.1 (u (w ij.1 (X ij.2)))
        map_add' := by intros; funext ij; simp
        map_smul' := by intros; funext ij; simp }
    have sm (i : Fin n) (r : S) (z : Q) : e i (r • z) = eval (a i) r * e i z := by
      change e i (q r * z) = _
      rw [map_mul, eq]

    have inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hw (i : Fin n) (f : S) : e i (u (w i f)) = 0 := by
        induction f using MvPolynomial.induction_on with
        | C c =>
          have h : w i (C c) = 0 := by
            apply Subtype.ext
            change b i * (C c - C (eval (a i) (C c))) = 0
            simp
          rw [h, map_zero, map_zero]
        | add f g hf hg =>
          have h : w i (f + g) = w i f + w i g := by
            apply Subtype.ext
            change b i * (_ - _) = b i * (_ - _) + b i * (_ - _)
            rw [map_add, map_add]
            ring
          rw [h, map_add, map_add, hf, hg, zero_add]
        | mul_X f j hf =>
          have hj : e i (u (w i (X j))) = 0 := congrFun hu (i,j)
          have h : w i (f * X j) = (X j : S) • w i f + (C (eval (a i) f) : S) • w i (X j) := by
            apply Subtype.ext
            change b i * (_ - _) = X j * (b i * (_ - _)) + C _ * (b i * (_ - _))
            rw [map_mul, map_mul]
            ring
          rw [h, map_add, map_smul, map_smul, map_add, sm, sm, hf, hj, mul_zero, mul_zero, zero_add]
      apply LinearMap.ext
      intro f
      change u f = 0
      obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (u f)
      rw [← hg, Ideal.Quotient.eq_zero_iff_mem, mem]
      intro i
      rw [← eq, show q g = u f from hg]
      have h : w i f.val = b i • f := by
        apply Subtype.ext
        change b i * (f.val - C (eval (a i) f.val)) = b i * f.val
        rw [(mem _).mp f.property i, map_zero, sub_zero]
      have ht := hw i f.val
      rwa [h, map_smul, sm, hb, one_mul] at ht
    have sur : Function.Surjective L := by
      intro v
      let g (j : Fin d) : S := ∑ i : Fin n, C (v (i,j)) * b i
      have hg (i : Fin n) (j : Fin d) : eval (a i) (g j) = v (i,j) := by
        unfold g
        rw [map_sum, Finset.sum_eq_single i]
        · simp [hb]
        · intro l _ hl
          rw [map_mul, hb' l i (Ne.symm hl), mul_zero]
        · simp
      let D (j : Fin d) : Tangent I :=
        { toFun := fun f => q (g j * pderiv j f.val)
          map_add' := by
            intro f h
            simp only [Submodule.coe_add, map_add, mul_add]
          map_smul' := by
            intro r f
            change q (g j * pderiv j (r * f.val)) = q r * q (g j * pderiv j f.val)
            have hz : q f.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr f.property
            rw [pderiv_mul, map_mul, map_add, map_mul, hz, mul_zero, zero_add, map_mul, map_mul]
            ring }
      refine ⟨∑ j, D j, ?_⟩
      funext ij
      obtain ⟨i,l⟩ := ij
      change e i ((∑ j, D j) (w i (X l))) = v (i,l)
      rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single l]
      · change e i (q (g l * pderiv l (b i * (X l - C (eval (a i) (X l)))))) = _
        rw [eq, pderiv_mul, map_sub]
        simp [hg, hb, pderiv_X]
      · intro j _ hj
        change e i (q (g j * pderiv j (b i * (X l - C (eval (a i) (X l)))))) = _
        rw [eq, pderiv_mul, map_sub]
        simp [pderiv_X_of_ne (Ne.symm hj)]
      · simp
    simpa [Module.finrank_pi] using (LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq

