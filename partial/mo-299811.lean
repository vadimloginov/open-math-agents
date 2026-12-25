import OMAStatements.S_mo_299811
import Mathlib
-- ID: mo-299811
-- UTC: 2026-12-25T21:49:10Z
-- SHA: 7a60272231810cf68064f7898e6a09c0cc1e38ef
-- Model: GPT-6

open OMA.S_mo_299811

-- ContactCut gives a normalized Reeb vector and a symplectic contact
-- distribution at every boundary point. The global construction with
-- spherical triviality and non-exact filling remains open here.
set_option maxHeartbeats 800000 in
theorem OMA.partial_1 {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {A : LocalForms n M 2} {h : M → ℝ} (ha : Symplectic A) (hc : ContactCut A h) :
    ∃ U : Set M, IsOpen U ∧ {x | h x = 0} ⊆ U ∧
      ∃ B : LocalForms n M 1, PrimitiveOn A B U ∧
        ∀ x, h x = 0 →
          let c := chartAt (E n) x
          let d := fderiv ℝ (fun y => h (c.symm y)) (c x)
          let α := fun w => B x (c x) ![w]
          let ω := fun u w => A x (c x) ![u,w]
          (∃ r, d r = 0 ∧ α r = 1 ∧ ∀ w, d w = 0 → ω r w = 0) ∧
          (∀ u, d u = 0 → α u = 0 →
            (∀ w, d w = 0 → α w = 0 → ω u w = 0) → u = 0) := by
  obtain ⟨_, _, _, U, hU, hsub, B, hb, hv⟩ := hc
  refine ⟨U, hU, hsub, B, hb, ?_⟩
  intro x hx c d α ω
  obtain ⟨v, hα, hp⟩ := hv x hx
  change 0 < d v at hp
  let a := (A x (c x)).toAlternatingMap
  let L : E n →ₗ[ℝ] Module.Dual ℝ (E n) :=
    { toFun := fun u =>
        { toFun := fun w => a ![u,w]
          map_add' := fun p q => (a.curryLeft u).map_vecCons_add ![] p q
          map_smul' := fun t p => (a.curryLeft u).map_vecCons_smul ![] t p }
      map_add' := fun p q => LinearMap.ext fun w => a.map_vecCons_add ![w] p q
      map_smul' := fun t p => LinearMap.ext fun w => a.map_vecCons_smul ![w] t p }
  have skew (u w) : L u w = - L w u := by
    have e : ![w,u] ∘ Equiv.swap (0 : Fin 2) 1 = ![u,w] := by
      funext i; fin_cases i <;> simp
    change a ![u,w] = - a ![w,u]
    rw [← e, a.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
  have nd (u) (hu : ∀ w, L u w = 0) : u = 0 :=
    (ha.2 x _ (c.map_source (mem_chart_source _ _))).2 u hu
  have inj : Function.Injective L := by
    intro p q eq
    apply sub_eq_zero.mp
    apply nd
    intro w
    rw [map_sub, eq, sub_self]; rfl
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨r, hr⟩ := sur ((-(d v)⁻¹) • d.toLinearMap)
  have he (w) : L r w = -(d v)⁻¹ * d w := by rw [hr]; rfl
  have dr : d r = 0 := by
    have t : L r r = 0 := by linarith [skew r r]
    rw [he] at t
    exact (mul_eq_zero.mp t).resolve_left (neg_ne_zero.mpr (inv_ne_zero hp.ne'))
  have av (w) : L v w = α w := hα w
  have ar : L v r = 1 := by rw [skew, he]; field_simp
  constructor
  · refine ⟨r, dr, (av r).symm.trans ar, ?_⟩
    intro w hw
    exact (he w).trans (by rw [hw, mul_zero])
  intro u du au hu
  have uv : L u v = 0 := by rw [skew, av, au, neg_zero]
  have ur : L u r = 0 := by rw [skew, he, du, mul_zero, neg_zero]
  apply nd
  intro w
  let z := w - (d w / d v) • v
  have dz : d z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self]
  have hzero : L u (z - L v z • r) = 0 := by
    apply hu
    · simp [dz, dr]
    · rw [← av, map_sub, map_smul, ar]; simp
  simpa [z, uv, ur] using hzero
