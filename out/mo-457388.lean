import OMAStatements.S_mo_457388
-- mo-457388
-- 2026-12-21T04:48:33Z
-- 1f940a5b33be6dd8bee1a574ea86a3c477920318
-- Model: GPT-6
open OMA.S_mo_457388
open MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_457388.main := by
  intro d s D Dt h p hp
  have mem (a : Coord d) : MemSobolev s 2 (readH s a) := by
    unfold readH
    rw [memSobolev_besselPotential_iff, neg_add_cancel, memSobolev_zero_iff]
    exact ⟨a,rfl⟩
  have eq (φ : Test d) : readH s p.1 (Dt φ).val = readH s p.2 φ.val := by
    have hc (ψ : Test d) : Continuous (fun a : Coord d => readH s a ψ.val) := by
      unfold readH
      fun_prop
    apply closure_minimal (s := core s D)
      (t := {q : Coord d × Coord d | readH s q.1 (Dt φ).val = readH s q.2 φ.val})
      _ (isClosed_eq ((hc (Dt φ)).comp continuous_fst) ((hc φ).comp continuous_snd)) hp
    rintro q ⟨u,hu,hD⟩
    change readH s q.1 (Dt φ).val = readH s q.2 φ.val
    rw [hu,hD,h]
  refine ⟨mem _,mem _,eq,?_⟩
  rintro ⟨Q,R,e,hQ,hR⟩ hv
  obtain ⟨g,hg,eg⟩ := hQ _ hv
  obtain ⟨f,hf,ef⟩ := hR (readH s p.1)
  refine ⟨fun x => g x + f x,hg.add hf,?_⟩
  intro φ
  have integ (k : Space d → ℂ) (hk : Continuous k) :
      Integrable (fun x => φ.val x * k x) :=
    (φ.val.continuous.mul hk).integrable_of_hasCompactSupport (φ.property.mul_right)
  simp only [mul_add]
  rw [integral_add (integ g hg.continuous) (integ f hf.continuous), ← eg φ, ← ef φ]
  dsimp only
  rw [
    ← eq (Q φ), ← map_add, e φ]
