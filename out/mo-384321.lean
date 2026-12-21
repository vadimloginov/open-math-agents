import OMAStatements.S_mo_384321
import Mathlib
-- mo-384321 2026-12-21T05:19:44.778Z 2427c2fc02fa6569d7c5f4d713f66166003eb1f7
-- Model: unknown
open OMA.S_mo_384321 Filter Set Topology MeasureTheory
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_384321.main := by
  classical
  intro p _ E _ _ k l f hf hd near rays
  let D := fun x : I => fderiv ℝ (fun z => f z x) 0
  have pos (x : I) (v : E) (hv : v ∈ corner l) : 0 ≤ D x v := by
    have m : IsLocalMinOn (fun z => f z x) (corner l) 0 := by
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h
      simpa [hf] using (hz h).1 x |>.1
    apply m.hasFDerivWithinAt_nonneg (hd x).hasFDerivAt.hasFDerivWithinAt
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro j
    simpa using mul_nonneg (le_of_lt (show 0 < t from ht)) (hv j)
  let u := fun a x : I => (x.val - a.val)^2
  have ok (a : I) : u a ∈ maps p := by
    constructor
    · intro x
      have ha := a.property
      have hx := x.property
      change (x.val-a.val)^2 ∈ Icc (0:ℝ) 1
      refine ⟨sq_nonneg _,?_⟩
      have b : -1 ≤ x.val-a.val := by linarith [hx.1,ha.2]
      have c : x.val-a.val ≤ 1 := by linarith [hx.2,ha.1]
      nlinarith
    · let g := fun t : ℝ => 2 * (t-a.val)
      have mono : MonotoneOn g (Icc 0 1) := by
        intro x _ y _ h; unfold g; linarith
      refine ⟨g,mono.memLp_isCompact isCompact_Icc,?_⟩
      intro x
      have d (t : ℝ) : HasDerivAt (fun s : ℝ => (s-a.val)^2) (g t) t := by
        simpa [g,Pi.pow_def] using ((hasDerivAt_id' t).sub_const a.val).pow 2
      have cont : Continuous g := by unfold g; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
        (cont.intervalIntegrable _ _)]
      simp [u]
  have lift (a : I) : ∃ v ∈ corner l, ∀ x : I, D x v = u a x := by
    obtain ⟨c,v,h0,hc,he⟩ := rays _ (ok a)
    refine ⟨v,?_,?_⟩
    · intro j
      have m : IsLocalMinOn ((l j) ∘ c) (Ici 0) 0 := by
        filter_upwards [he] with s h
        simpa [h0] using h.1 j
      have d := (l j).hasFDerivAt.comp_hasDerivWithinAt 0 hc
      have t : (1:ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
        apply mem_posTangentConeAt_of_frequently_mem
        apply Eventually.frequently
        filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using le_of_lt (show 0 < s from hs)
      simpa using m.hasFDerivWithinAt_nonneg d.hasFDerivWithinAt t
    · intro x
      have d := (hd x).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hc h0.symm
      have d' : HasDerivWithinAt (fun s : ℝ => s * u a x) (D x v) (Ici 0) 0 := by
        apply d.congr_of_eventuallyEq
        · filter_upwards [he] with s h using (h.2 x).symm
        · simp [h0,hf]
      have e : HasDerivAt (fun s : ℝ => s * u a x) (u a x) 0 := by
        simpa using (hasDerivAt_id' (0:ℝ)).mul_const (u a x)
      exact UniqueDiffWithinAt.eq_deriv (Ici (0:ℝ)) (uniqueDiffWithinAt_Ici 0) d' e.hasDerivWithinAt
  choose v hv ev using lift
  haveI : Infinite I := Set.Icc_infinite zero_lt_one |>.to_subtype
  obtain ⟨a,b,ab,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun a : I => fun j : Fin k => l j (v a) = 0)
  obtain ⟨t,ht⟩ := (Set.finite_range (fun j => l j (v b) / l j (v a))).bddAbove
  have h : t • v a - v b ∈ corner l := by
    intro j
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    rcases (hv a j).eq_or_lt with z|z
    · have e : l j (v b) = 0 := (congrFun eq j).mp z.symm
      rw [← z,e,mul_zero]
    · exact (div_le_iff₀ z).mp (ht ⟨j,rfl⟩)
  have w := pos a _ h
  rw [map_sub,map_smul,smul_eq_mul,ev,ev] at w
  have ne : a.val ≠ b.val := fun e => ab (Subtype.ext e)
  simp [u] at w
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

