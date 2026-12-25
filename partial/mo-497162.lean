import OMAStatements.S_mo_497162

-- ID: mo-497162
-- UTC: 2026-12-25T21:14:24Z
-- SHA: 25b533fde5709c32f491cc126d2c74a38b1aef12
-- Model: GPT-6
-- At crossings the normalized projective lift has a split injective
-- ambient differential. On one branch the splitting holds tangentially.
-- Still needed: glue local potentials near the central fiber and
-- restrict the resulting closed positive form to a nearby fiber.
open OMA.S_mo_497162 Filter Topology

theorem OMA.partial_1 {n : ℕ} {X : Type} [TopologicalSpace X]
    {A : Atlas (n + 1) X} {π : X → ℂ}
    (hs : Semistable A π) (hp : ProjectiveCentralFiber A π) :
    ∃ (N : ℕ) (F : X → Coordinate (N + 1)), ∀ x, π x = 0 →
      ∃ (j : Fin (N + 1)) (U : Set X)
        (h : Coordinate (n + 1) → Coordinate (N + 1))
        (L : Coordinate (N + 1) →L[ℂ] Coordinate (n + 1)),
        IsOpen U ∧ x ∈ U ∧ U ⊆ (A x).source ∧
        DifferentiableOn ℂ h (A x '' U) ∧
        (∀ y ∈ U, π y = 0 → F y j ≠ 0 ∧ h (A x y) = (F y j)⁻¹ • F y) ∧
        ∀ I : Finset (Fin (n + 1)), (∀ y ∈ U, π y = ∏ i ∈ I, A x y i) →
          ∀ v : Coordinate (n + 1), (I.Nontrivial ∨ ∃ i ∈ I, v i = 0) →
            L (fderiv ℂ h 0 v) = v := by
  obtain ⟨N, F, _, hF⟩ := hp
  refine ⟨N, F, ?_⟩
  intro x hx
  obtain ⟨j, U, V, h, g, ho, hu, sub, vo, dh, dg, eq⟩ := hF x hx
  have az := (hs.2.2.2 x).1
  have nh : A x '' U ∈ 𝓝 (0 : Coordinate (n + 1)) :=
    az ▸ (A x).image_mem_nhds (sub hu) (ho.mem_nhds hu)
  have hv := (eq x hu hx).2.2.1
  rw [az] at hv
  let L := fderiv ℂ g (h 0)
  refine ⟨j, U, h, L, ho, hu, sub, dh, fun y hy hz =>
    ⟨(eq y hy hz).1, (eq y hy hz).2.1⟩, ?_⟩
  intro I hI
  have branch (v : Coordinate (n + 1)) (i) (hi : i ∈ I) (hvi : v i = 0) :
      L (fderiv ℂ h 0 v) = v := by
    have line : HasDerivAt (fun z : ℂ => z • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
    have dhv := (dh.differentiableAt nh).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℂ) line (by simp)
    have dgv := (dg.differentiableAt (vo.mem_nhds hv)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℂ) dhv (by simp)
    apply HasDerivAt.unique _ line
    apply dgv.congr_of_eventuallyEq
    have ev : ∀ᶠ z : ℂ in 𝓝 0, z • v ∈ A x '' U :=
      line.continuousAt.eventually (show ∀ᶠ w in 𝓝 ((0 : ℂ) • v), w ∈ A x '' U by
        rw [zero_smul]; exact nh)
    filter_upwards [ev] with z hz
    obtain ⟨y, hy, he⟩ := hz
    have py : π y = 0 := by
      rw [hI y hy]
      exact Finset.prod_eq_zero hi (by rw [he]; simp [hvi])
    simp only [Function.comp_apply, ← he]
    exact (eq y hy py).2.2.2.symm
  rintro v (⟨a, ha, b, hb, hab⟩ | ⟨i, hi, hvi⟩)
  · let w : Coordinate (n + 1) := fun i => if i = a then v i else 0
    have hw := branch w b hb (by simp [w, Ne.symm hab])
    have hd := branch (v - w) a ha (by simp [w])
    rw [map_sub, map_sub, hw] at hd
    exact sub_left_inj.mp hd
  · exact branch v i hi hvi
