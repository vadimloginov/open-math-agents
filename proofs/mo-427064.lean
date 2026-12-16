import OMAStatements.S_mo_427064
import Mathlib

-- Problem: mo-427064
-- Upstream: https://mathoverflow.net/questions/427064
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_427064
open OMA.S_mo_427064
open scoped ContDiff Matrix.Norms.Elementwise

lemma scale {n : ℕ} (h : Admissible (@geodesic n)) (r : ℝ) :
    Admissible (fun z => r • geodesic (n := n) z) := by
  refine ⟨(show ContDiffOn ℝ ∞ (fun _ : Jet n × Vec n => r) {z | Valid z.1} from contDiffOn_const).smul h.1, ?_, ?_⟩
  · intro J K A B hJ hK hA hB hp v
    dsimp only
    rw [h.2.1 J K A B hJ hK hA hB hp v]
    have he (u : Vec n) : eval B (r • u) v = r • eval B u v := by
      ext k
      simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [push, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, he,
      Prod.smul_mk, smul_add]
  · intro J hJ t ht v
    dsimp only
    rw [h.2.2 J hJ t ht v]
    simp only [Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_comm r]

end OMA.Aux_mo_427064

open OMA.S_mo_427064 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  intro h
  obtain ⟨c, hc⟩ := h.2 (fun n z => (n : ℝ) • geodesic z)
    (fun n => OMA.Aux_mo_427064.scale (h.1 n) n)
  have eq (n : ℕ) (i : Fin n) : (n : ℝ) = c := by
    have hv : Valid ((1, 0) : Jet n) := by simp [Valid, OMA.S_mo_427064.Symmetric]
    have e := congrArg (fun p : Vec n × Vec n => p.1 i)
      (hc n (1, 0) hv (fun _ => 1))
    simpa [geodesic] using e
  have a := eq 1 0
  have b := eq 2 0
  norm_num at a b
  linarith
