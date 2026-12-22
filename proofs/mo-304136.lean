import OMAStatements.S_mo_304136
import Mathlib

-- ID: mo-304136
-- UTC: 2026-12-22T15:42:31Z
-- SHA: e179035ced2b53da19804ebb7a0ef75f8d52cabe
-- Model: GPT-6

open OMA.S_mo_304136 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨?_, ?_, by simp⟩
  · intro s
    unfold landscape
    have hp (i : Fin n) := hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ)
    have term (c : ℝ) (i j : Fin n) :
        HasFDerivAt (fun x : Fin n → ℝ => c * x i * x j) (0 : (Fin n → ℝ) →L[ℝ] ℝ) 0 := by
      simpa using! ((hp i).const_mul c).mul (hp j)
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        term (if i = j then (if s i then 1 else -1) else a s i j) i j))
  · apply Set.ncard_le_one_iff_subsingleton.mpr
    have uniq (s : Fin n → Bool) (hs : IsLocalMin (landscape (a s) s) 0) :
        s = fun _ => true := by
      funext i
      by_contra h
      have hf : s i = false := Bool.eq_false_iff.mpr h
      let f : ℝ → Fin n → ℝ := fun t j => if j = i then t else 0
      have hc : Continuous f := continuous_pi fun j => by
        by_cases hj : j = i <;> simp [f, hj] <;> fun_prop
      have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
        simpa [f] using! (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      obtain ⟨t, hpos, hle⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually hs)).exists
      change 0 < t at hpos
      change landscape (a s) s 0 ≤ landscape (a s) s (f t) at hle
      simp [landscape, f, hf, mul_ite, ite_mul] at hle
      nlinarith
    exact fun s hs t ht => (uniq s hs).trans (uniq t ht).symm
