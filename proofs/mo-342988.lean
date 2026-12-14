import OMAStatements.S_mo_342988
import Mathlib

-- Problem: mo-342988
-- Upstream: https://mathoverflow.net/questions/342988
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory ProbabilityTheory OMA.S_mo_342988
open scoped ENNReal

namespace OMA.Aux_mo_342988

lemma fixed {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : Ω → Vec n)
    (hs : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hc : ∀ i, (∫ ω, ε ω i ∂μ) = 0) (a b : Vec n) :
    (∫⁻ ω, ENNReal.ofReal (sqDist a (b + ε ω)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) + ENNReal.ofReal (sqDist a b) := by
  simp only [sqDist, Pi.add_apply, Pi.zero_apply, sub_zero, ← sub_sub]
  have hi (i : Fin n) : Integrable (fun ω => (a i - b i - ε ω i)^2) μ :=
    ((memLp_const (a i - b i)).sub (hs i)).integrable_sq
  have hj (i : Fin n) := (hs i).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _ => hi i))
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _ => hj i))
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← ENNReal.ofReal_add (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i),
      ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e (x y : ℝ) : (x-y)^2 = y^2 + x^2 - 2*x*y := by ring
  simp only [e (a i - b i)]
  rw [integral_sub (f := fun ω => ε ω i ^ 2 + (a i - b i)^2) ((hj i).add (integrable_const _))
        (((hs i).integrable (by norm_num)).const_mul _),
      integral_add (hj i) (integrable_const _), integral_const_mul, hc]
  simp

end OMA.Aux_mo_342988

theorem OMA.solution : type_of% @OMA.S_mo_342988.main := by
  intro Ω _ m n μ _ X ε hX hε hind hs hc f hf
  have hm : Measurable (fun ω => (X ω, f (X ω) + ε ω)) := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (μ.map ε) := Measure.isProbabilityMeasure_map hε.aemeasurable
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have risk (g : Vec m → Vec n) (hg : Measurable g) :
      modelRisk (modelLaw μ X ε f) g =
        (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ) :=
    lintegral_map (f := fun z : Vec m × Vec n => ENNReal.ofReal (sqDist (g z.1) z.2))
      (by unfold sqDist; fun_prop) hm
  have splitRisk (g : Vec m → Vec n) (hg : Measurable g) :
      modelRisk (modelLaw μ X ε f) g =
        (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) +
        (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω))) ∂μ) := by
    let L := fun z : Vec m × Vec n => ENNReal.ofReal (sqDist (g z.1) (f z.1 + z.2))
    have hL : Measurable L := by unfold L sqDist; fun_prop
    rw [risk g hg]
    change (∫⁻ ω, L (X ω, ε ω) ∂μ) = _
    rw [← lintegral_map hL (hX.prodMk hε),
        (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hε.aemeasurable).mp hind,
        lintegral_prod L hL.aemeasurable]
    have inner (x : Vec m) : (∫⁻ y, L (x,y) ∂μ.map ε) =
        (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) + ENNReal.ofReal (sqDist (g x) (f x)) := by
      rw [lintegral_map (f := fun y => L (x,y)) (by fun_prop) hε]
      exact OMA.Aux_mo_342988.fixed μ ε hs hc (g x) (f x)
    simp only [inner]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_map (by unfold sqDist; fun_prop) hX]
  intro g hg
  refine ⟨risk g hg, splitRisk g hg, ?_⟩
  rw [splitRisk f hf, splitRisk g hg]
  simp [sqDist]
