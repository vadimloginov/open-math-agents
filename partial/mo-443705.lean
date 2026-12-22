import OMAStatements.S_mo_443705
import Mathlib
-- ID: mo-443705
-- UTC: 2026-12-22T15:31:54Z
-- SHA: e29217e28bd16c23bc6bea72da010b84897f3eb9
-- Model: unknown

open Filter Topology OMA.S_mo_443705

-- A small extension forces commuting iterated limits. To disprove main one
-- still needs an extension and two sequences violating this for every candidate π.
theorem OMA.partial_1 {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    {A : NonUnitalSubalgebra ℂ B} (hs : SmallExtension A)
    (f : StrongDual ℂ A) (hf : IsWAPOn A f)
    (g : StrongDual ℂ B) (he : ∀ x : A, g x = f x)
    (hn : ∀ c : ℝ, 0 ≤ c → (∀ x : A, ‖f x‖ ≤ c * ‖(x : B)‖) → ‖g‖ ≤ c)
    (a b : ℕ → B) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1)
    (u v : ℕ → ℂ) (r s : ℂ)
    (hu : ∀ i, Tendsto (fun j => g (a i * b j)) atTop (𝓝 (u i)))
    (hv : ∀ j, Tendsto (fun i => g (a i * b j)) atTop (𝓝 (v j)))
    (hr : Tendsto u atTop (𝓝 r)) (ht : Tendsto v atTop (𝓝 s)) : r = s := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let F := fun i => toWeakSpace ℂ (StrongDual ℂ B) (leftTranslate (a i) g)
  have hc := hs f hf g he hn
  unfold IsWAP at hc
  obtain ⟨p, -, hp⟩ := hc.ultrafilter_le_nhds (U.map F)
    (le_principal_iff.mpr (show ∀ᶠ i in (U : Filter ℕ), F i ∈ _ from
      Eventually.of_forall fun i => subset_closure ⟨_, ⟨a i, ha i, rfl⟩, rfl⟩))
  let J := NormedSpace.inclusionInDoubleDual ℂ B
  let G := fun j => StrongDual.toWeakDual (J (b j))
  have hk := WeakDual.isCompact_closedBall (0 : StrongDual ℂ (StrongDual ℂ B)) 1
  obtain ⟨q, -, hq⟩ := hk.ultrafilter_le_nhds (U.map G)
    (le_principal_iff.mpr (show ∀ᶠ j in (U : Filter ℕ), G j ∈ _ from
      Eventually.of_forall fun j => by
        change J (b j) ∈ Metric.closedBall 0 1
        apply Metric.mem_closedBall.mpr
        refine le_trans (le_of_eq (dist_zero_right (J (b j)))) ?_
        exact ((NormedSpace.inclusionInDoubleDualLi ℂ (E := B)).norm_map (b j)).le.trans (hb j)))
  have P (z : StrongDual ℂ (StrongDual ℂ B)) :
      Tendsto (fun i => z (leftTranslate (a i) g)) (U : Filter ℕ)
        (𝓝 (z ((toWeakSpace ℂ (StrongDual ℂ B)).symm p))) :=
    (WeakBilin.eval_continuous (topDualPairing ℂ (StrongDual ℂ B)).flip z).continuousAt.tendsto.comp
      (show Tendsto F (U : Filter ℕ) (𝓝 p) from hp)
  have Q (z : StrongDual ℂ B) :
      Tendsto (fun j => z (b j)) (U : Filter ℕ) (𝓝 (q z)) :=
    (WeakDual.eval_continuous z).continuousAt.tendsto.comp
      (show Tendsto G (U : Filter ℕ) (𝓝 q) from hq)
  have eu : u = fun i => q (leftTranslate (a i) g) := funext fun i =>
    tendsto_nhds_unique ((hu i).mono_left hU) (Q (leftTranslate (a i) g))
  have ev : v = fun j => ((toWeakSpace ℂ (StrongDual ℂ B)).symm p) (b j) := funext fun j =>
    tendsto_nhds_unique ((hv j).mono_left hU) (P (J (b j)))
  rw [eu] at hr
  rw [ev] at ht
  exact (tendsto_nhds_unique (hr.mono_left hU) (P q.toStrongDual)).trans
    (tendsto_nhds_unique (ht.mono_left hU) (Q _)).symm

#print axioms OMA.partial_1
