import OMAStatements.S_mo_445234
import Mathlib

-- Problem: mo-445234
-- Upstream: https://mathoverflow.net/questions/445234
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set CategoryTheory OMA.S_mo_445234

theorem OMA.solution : type_of% @OMA.S_mo_445234.main := by
  classical
  intro V _ _ P G hP hd hs hmove ht
  let D := Differences P
  have : Finite D := hd
  let L (g : G) : V →ₗ[ℝ] V := g.val.linearIsometryEquiv.toLinearEquiv.toLinearMap
  have diff (g : G) (x y : V) : L g (x - y) = g.val x - g.val y :=
    g.val.map_vsub x y
  have stable (g : G) (d : D) : L g d ∈ D := by
    obtain ⟨d, K, hK, x, hx, y, hy, rfl⟩ := d
    obtain ⟨M, hM, hm⟩ := hmove g K hK
    exact ⟨M, hM, _, hm x hx, _, hm y hy, (diff g x y).symm⟩
  let act (g : G) (d : D) : D := ⟨_, stable g d⟩
  have : Finite G := by
    apply Finite.of_injective act
    intro g h e
    have eq : L g = L h := LinearMap.ext_on hs fun x hx =>
      congrArg Subtype.val (congrFun e ⟨x, hx⟩)
    apply mul_inv_eq_one.mp
    apply ht
    refine ⟨g.val 0 - h.val 0, fun x => ?_⟩
    let y := h.val.symm x
    have hy : h.val y = x := h.val.apply_symm_apply x
    change g.val y = _
    have a := diff g y 0
    rw [eq, diff, hy] at a
    exact sub_eq_iff_eq_add.mp a.symm |>.trans (by abel)
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) := by infer_instance
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro _ A _ u hn ho hm Φ
  let p (x : P) := Φ (u (𝟙 x))
  let S := {x : P | p x ≠ 0}
  have li : LinearIndependent ℂ (fun x : S => p x) := by
    apply linearIndependent_iff'.mpr
    intro s c hc i hi
    have e := congrArg (fun a => a * p i) hc
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi, smul_mul_assoc, zero_mul] at e
    · have idem : p i * p i = p i := by
        unfold p
        rw [← map_mul, hm, Category.id_comp]
      rw [idem] at e
      exact (smul_eq_zero.mp e).resolve_right i.property
    · intro j _ hji
      unfold p
      rw [smul_mul_assoc, ← map_mul, ho _ _ (fun h => hji (Subtype.ext h)), map_zero, smul_zero]
  have finiteS : S.Finite := li.finite
  refine ⟨?_, S, finiteS, ?_⟩
  · intro inj
    have : Infinite P := hP.to_subtype
    exact Set.infinite_univ (α := P) (finiteS.subset fun x _ h =>
      hn x (inj (h.trans (map_zero Φ).symm)))
  · intro x y f
    have left (a b : P) (k : a ⟶ b) : Φ (u k) ≠ 0 ↔ a ∈ S := by
      change _ ↔ Φ (u (𝟙 a)) ≠ 0
      constructor
      · intro hk ha
        apply hk
        have e := congrArg Φ (hm a a b (𝟙 a) k)
        rw [map_mul, ha, zero_mul, Category.id_comp] at e
        exact e.symm
      · intro ha hk
        apply ha
        have e := congrArg Φ (hm a b a k (Groupoid.inv k))
        rw [map_mul, hk, zero_mul, Groupoid.comp_inv] at e
        exact e.symm
    have step (a b : P) (k : a ⟶ b) (ha : a ∈ S) : b ∈ S := by
      intro hb
      apply (left a b k).mpr ha
      change Φ (u (𝟙 b)) = 0 at hb
      have e := congrArg Φ (hm a b b k (𝟙 b))
      rw [map_mul, hb, mul_zero, Category.comp_id] at e
      exact e.symm
    exact ⟨⟨step x y f, step y x (Groupoid.inv f)⟩, left x y f⟩
