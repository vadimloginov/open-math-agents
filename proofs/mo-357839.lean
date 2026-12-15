import OMAStatements.S_mo_357839
import Mathlib

-- Problem: mo-357839
-- Upstream: https://mathoverflow.net/questions/357839
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_357839
open OMA.S_mo_357839
open scoped ContDiff NNReal

abbrev D : Set (Coord 0) := Set.univ
abbrev pt : D := ⟨0, Set.mem_univ _⟩

lemma smooth (f : D → ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (extendByZero f) D := by
  have he : extendByZero f = fun _ => f pt := by
    funext x
    simp [extendByZero, D, Subsingleton.elim (⟨x, Set.mem_univ x⟩ : D) pt]
  rw [he]
  exact contDiffOn_const

lemma hold (k : ℕ) (f : D → ℝ) (C : ℝ≥0) : HolderWith C 1 (derivative k f) := by
  intro x y
  rw [Subsingleton.elim x y, edist_self]
  exact bot_le

noncomputable def space (k : ℕ) : HolderSpace D k 1 where
  carrier := ℝ
  values := { toFun := fun r _ => r
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
  values_injective := by
    intro a b h
    exact congrFun h pt
  values_range := by
    intro f
    exact iff_of_true ⟨f pt, funext fun x => congrArg f (Subsingleton.elim pt x)⟩
      ⟨smooth f k, 0, hold k f 0⟩
  norm_le_iff := by
    intro u C
    change ‖u‖ ≤ (C : ℝ) ↔ (∀ j ≤ k, ∀ x : D, ‖derivative j (fun _ => u) x‖ ≤ (C : ℝ)) ∧ _
    have hz (x : D) : ‖derivative 0 (fun _ => u) x‖ = ‖u‖ := by
      simp [derivative, norm_iteratedFDerivWithin_zero, extendByZero, D]
    constructor
    · intro h
      refine ⟨?_, hold k _ C⟩
      rintro (_|j) _ x
      · rwa [hz]
      · apply ContinuousMultilinearMap.opNorm_le_bound C.coe_nonneg
        intro m
        rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (j+1)) (show m 0 = 0 from Subsingleton.elim _ _), norm_zero]
        positivity
    · intro h
      simpa only [hz] using h.1 0 (Nat.zero_le k) pt

noncomputable def root (x : ℝ) := (max x 0) ^ ((3 : ℝ)⁻¹) - (max (-x) 0) ^ ((3 : ℝ)⁻¹)

lemma cubeRoot (x : ℝ) : root x ^ 3 = x := by
  have aux (y : ℝ) (h : 0 ≤ y) : (y ^ ((3 : ℝ)⁻¹)) ^ 3 = y := by
    simpa using Real.rpow_inv_natCast_pow h (show (3 : ℕ) ≠ 0 by decide)
  rcases le_total 0 x with h|h
  · simp [root, max_eq_left h, max_eq_right (neg_nonpos.mpr h), Real.zero_rpow, aux x h]
  · simp [root, max_eq_right h, max_eq_left (neg_nonneg.mpr h), Real.zero_rpow,
      (show Odd 3 from ⟨1, rfl⟩).neg_pow, aux (-x) (neg_nonneg.mpr h)]

lemma rootCube (x : ℝ) : root (x ^ 3) = x :=
  (show Odd 3 from ⟨1, rfl⟩).strictMono_pow.injective (cubeRoot _)

noncomputable def constFun (r : ℝ) : SmoothFunctions D :=
  ⟨fun _ => r, smooth _ ∞⟩

noncomputable def inc (k : ℕ) (u : SmoothFunctions D) : (space k).carrier := u.val pt
noncomputable def P (u : SmoothFunctions D) := constFun (u.val pt ^ 3)
noncomputable def Q (u : SmoothFunctions D) := constFun (root (u.val pt))

lemma recover (u : SmoothFunctions D) : constFun (u.val pt) = u :=
  Subtype.ext (funext fun x => congrArg u.val (Subsingleton.elim pt x))

lemma order : HasOrderAtMost 0 P := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Coord 0) ℝ 0
  let M : Jets 0 0 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Coord 0) ℝ :=
    ContinuousLinearMap.proj (0 : Fin 1)
  refine ⟨fun p => L (M p.2) ^ 3, ((L.contDiff.comp (M.contDiff.comp contDiff_snd)).pow 3).contDiffOn, ?_⟩
  intro u x
  change u.val pt ^ 3 = (iteratedFDerivWithin ℝ 0 (extendByZero u.val) D x.val 0) ^ 3
  rw [iteratedFDerivWithin_zero_apply, Subsingleton.elim x pt]
  simp [extendByZero, D, pt]

lemma cont : Continuous root := by
  unfold root
  have h := Real.continuous_rpow_const (q := (3 : ℝ)⁻¹) (by positivity)
  exact (h.comp (continuous_id.max continuous_const)).sub
    (h.comp (continuous_id.neg.max continuous_const))

lemma bad (h : ContDiff ℝ ∞ root) : False := by
  have hd := (h.differentiable (by simp) (0 ^ 3 : ℝ)).hasDerivAt.comp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).pow 3)
  rw [show root ∘ ((fun x : ℝ => x) ^ 3) = id from funext rootCube] at hd
  simpa using hd.unique (hasDerivAt_id (0 : ℝ))

end OMA.Aux_mo_357839

open OMA.S_mo_357839 OMA.Aux_mo_357839
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357839.main) := by
  intro h
  apply bad
  refine h 0 D (Set.finite_univ.isCompact) Set.univ_nonempty uniqueDiffOn_univ
    0 0 1 zero_lt_one le_rfl space inc ?_ P Q order ?_ ?_ ?_ ?_ ?_ 0 root ?_ cont
  · intro k u
    exact funext fun x => congrArg u.val (Subsingleton.elim pt x)
  · intro j hj
    omega
  · intro u
    change constFun (root (u.val pt ^ 3)) = u
    rw [rootCube, recover]
  · intro u
    change constFun (root (u.val pt) ^ 3) = u
    rw [cubeRoot, recover]
  · intro k _
    exact ⟨fun x : ℝ => x ^ 3, fun _ => rfl, (show ContDiff ℝ ∞ (fun x : ℝ => x ^ 3) from contDiff_id.pow 3)⟩
  · intro k
    refine ⟨root, ⟨fun _ => rfl, cont⟩, ?_⟩
    intro g hg
    funext x
    exact hg.1 (constFun x)
  · exact fun _ => rfl
