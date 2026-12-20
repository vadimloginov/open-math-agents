import OMAStatements.S_mo_339935
import Mathlib

-- Problem: mo-339935
-- Upstream: https://mathoverflow.net/questions/339935
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_339935
open OMA.S_mo_339935
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : Cross V)

lemma anti (x y : V) : c.m x y = -c.m y x := by
  have h := c.alt (x+y)
  simp only [map_add, LinearMap.add_apply, c.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

lemma perp (x y : V) : ⟪x,c.m x y⟫ = 0 := by
  rw [← c.cyc, c.alt, inner_zero_left]

lemma skew (a u v : V) : ⟪u,c.m a v⟫ = -⟪c.m a u,v⟫ := by
  rw [← c.cyc, anti c u a, inner_neg_left]

lemma polar (a u v : V) :
    ⟪c.m a u,c.m a v⟫ = ⟪a,a⟫ * ⟪u,v⟫ - ⟪a,u⟫ * ⟪a,v⟫ := by
  have h := c.gram a (u+v)
  simp only [map_add, inner_add_left, inner_add_right, c.gram,
    real_inner_comm u v, real_inner_comm (c.m a u) (c.m a v)] at h
  linarith

lemma twice (a u : V) : c.m a (c.m a u) = ⟪a,u⟫ • a - ⟪a,a⟫ • u := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_comm, skew, polar, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm v u]
  ring

lemma mixed (a u v : V) (hv : ⟪a,v⟫ = 0) (hu : ⟪a,u⟫ = 0) :
    c.m (c.m a u) v = -c.m a (c.m u v) - ⟪u,v⟫ • a := by
  have h := twice c (a+v) u
  simp only [map_add, LinearMap.add_apply, twice, inner_add_left, inner_add_right,
    hv, hu, real_inner_comm a v, real_inner_comm u v] at h
  rw [anti c v (c.m a u), anti c v u, map_neg] at h
  linear_combination (norm := module) -h

noncomputable def rot (a : V) : V →ₗ[ℝ] V :=
  (2⁻¹ : ℝ) • (c.m a - LinearMap.id + (innerₗ V a).smulRight a)

lemma ra (a u : V) : rot c a u = (2⁻¹ : ℝ) • (c.m a u - u + ⟪a,u⟫ • a) := by
  rfl

lemma iso (a : V) (ha : ⟪a,a⟫ = 3) (u v : V) :
    ⟪rot c a u,rot c a v⟫ = ⟪u,v⟫ := by
  simp only [ra, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, polar, ha, perp,
    real_inner_comm a (c.m a u), real_inner_comm u a, skew c a u v]
  ring


lemma extendMul (L : V →ₗ[ℝ] V) (a : V) (ha : ⟪a,a⟫ ≠ 0)
    (axis : ∀ u, L (c.m a u) = c.m (L a) (L u))
    (plane : ∀ u v, ⟪a,u⟫ = 0 → ⟪a,v⟫ = 0 → L (c.m u v) = c.m (L u) (L v))
    (u v : V) : L (c.m u v) = c.m (L u) (L v) := by
  have dec (w : V) : ∃ p : V, ∃ t : ℝ, ⟪a,p⟫ = 0 ∧ w = p + t • a := by
    refine ⟨w - (⟪a,w⟫ / ⟪a,a⟫) • a, _, ?_, (sub_add_cancel _ _).symm⟩
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ ha, sub_self]
  have rev (w : V) : L (c.m w a) = c.m (L w) (L a) := by
    rw [anti, map_neg, axis, anti c (L w)]
  obtain ⟨p,t,hp,rfl⟩ := dec u
  obtain ⟨q,s,hq,rfl⟩ := dec v
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    plane p q hp hq, axis, rev p]

lemma rotMul (a : V) (ha : ⟪a,a⟫ = 3) (x y : V) :
    rot c a (c.m x y) = c.m (rot c a x) (rot c a y) := by
  apply extendMul c _ a (by rw [ha]; norm_num)
  · intro u
    have fix : rot c a a = a := by rw [ra, c.alt, ha]; module
    rw [fix, ra, ra, perp, map_smul, map_add, map_sub, map_smul, c.alt]
    module
  intro u v hu hv
  have right : c.m u (c.m a v) = -c.m a (c.m u v) + ⟪u,v⟫ • a := by
    rw [anti, mixed c a v u hu hv, anti c v u, map_neg, real_inner_comm u v]
    module
  have both : c.m (c.m a u) (c.m a v) =
      (2 * ⟪a,c.m u v⟫) • a - (3 : ℝ) • c.m u v := by
    rw [mixed c a u _ (perp c a v) hu, right, map_add, map_neg, twice, ha,
      map_smul, c.alt, skew, c.cyc]
    module
  rw [ra, ra, ra, hu, hv, zero_smul, add_zero, add_zero]
  simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    both, right, mixed c a u v hv hu]
  module


def Reach (x y : V) := ∃ F : V ≃ₗᵢ[ℝ] V, Gtwo c F ∧ F x = y

lemma join {x y z : V} (h : Reach c x y) (k : Reach c y z) : Reach c x z := by
  obtain ⟨F,hF,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := k
  exact ⟨F.trans G, fun u v => by simp only [LinearIsometryEquiv.trans_apply,hF u v,hG (F u) (F v)], rfl⟩

variable [FiniteDimensional ℝ V]

lemma step (x y : V) (hx : ⟪x,x⟫ = 1) (hy : ⟪y,y⟫ = 1)
    (h : ⟪x,y⟫ = -(1/2)) : Reach c x y := by
  let a := (2 : ℝ) • c.m x y
  have ha : ⟪a,a⟫ = 3 := by
    unfold a
    rw [real_inner_smul_left, real_inner_smul_right, c.gram, hx, hy, h]
    norm_num
  refine ⟨((rot c a).isometryOfInner (iso c a ha)).toLinearIsometryEquiv rfl,
    rotMul c a ha, ?_⟩
  change rot c a x = y
  rw [ra, anti c a x, real_inner_comm x a]
  unfold a
  rw [map_smul, twice, hx, h, real_inner_smul_right, perp]
  module

lemma orthStep (x y : V) (hx : ⟪x,x⟫ = 1) (hy : ⟪y,y⟫ = 1)
    (h : ⟪x,y⟫ = 0) : Reach c x y := by
  let z := (-(1/2) : ℝ) • (x+y) + Real.sqrt (1/2) • c.m x y
  have py : ⟪c.m x y,y⟫ = 0 := by rw [c.cyc,c.alt,inner_zero_right]
  have px : ⟪c.m x y,x⟫ = 0 := by rw [real_inner_comm,perp]
  have hz : ⟪z,z⟫ = 1 := by
    unfold z
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      c.gram, hx, hy, h, real_inner_comm x y, px, py, perp, real_inner_comm (c.m x y) y]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)]
  apply join c (step c x z hx hz _) (step c z y hz hy _)
  · unfold z
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_right,
      hx, h, perp]
    ring
  · unfold z
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      hy, h, py]
    ring

lemma common (dim : Module.finrank ℝ V = 7) (x y : V) :
    ∃ z, ⟪z,z⟫ = 1 ∧ ⟪x,z⟫ = 0 ∧ ⟪z,y⟫ = 0 := by
  classical
  let K := Submodule.span ℝ ({x,y} : Set V)
  have hk : Module.finrank ℝ K ≤ 2 := by
    apply (finrank_span_le_card ({x,y} : Set V)).trans
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hn : Kᗮ ≠ ⊥ := by
    intro he
    have hh := K.finrank_add_finrank_orthogonal
    rw [he, finrank_bot, dim] at hh
    omega
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have p := (K.mem_orthogonal v).mp hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne), one_pow]
  · rw [real_inner_smul_right, p x (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_comm, real_inner_smul_right, p y (Submodule.subset_span (by simp)), mul_zero]


omit [FiniteDimensional ℝ V] in
lemma stab (x : V) (hx : ⟪x,x⟫ = 1) (F : V ≃ₗᵢ[ℝ] V) (fix : F x = x) :
    Gtwo c F ↔ PlaneStructure c x F := by
  constructor
  · intro h
    exact ⟨fun v _ => by rw [h x v, fix], fun u v w _ _ _ => by
      rw [← h u v, F.inner_map_map]⟩
  rintro ⟨j,t⟩
  have orth (w : V) : ⟪x,w - ⟪x,w⟫ • x⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hx, mul_one, sub_self]
  apply extendMul c F.toLinearEquiv.toLinearMap x (by rw [hx]; norm_num)
  · intro u
    change F (c.m x u) = c.m (F x) (F u)
    have h := j _ (orth u)
    simp only [map_sub, map_smul, c.alt, smul_zero, sub_zero, fix] at h
    rw [fix,h]
  intro u v hu hv
  change F (c.m u v) = c.m (F u) (F v)
  have tx : ⟪c.m (F u) (F v),F x⟫ = ⟪c.m u v,x⟫ := by
    rw [real_inner_comm, real_inner_comm x (c.m u v), ← c.cyc, ← c.cyc x u v,
      fix, ← j u hu, F.inner_map_map]
  apply ext_inner_right ℝ
  intro z
  obtain ⟨w,rfl⟩ := F.surjective z
  rw [F.inner_map_map]
  have h := t u v _ hu hv (orth w)
  rw [map_sub, map_smul, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, tx] at h
  exact (sub_left_inj.mp h).symm

end OMA.Aux_mo_339935

open OMA.Aux_mo_339935

theorem OMA.solution : type_of% @OMA.S_mo_339935.main := by
  intro E _ _ _ dim c x hx
  have xx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  refine ⟨?_, ?_, stab c x xx, ?_⟩
  · intro y hy
    have yy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    obtain ⟨z,zz,xz,zy⟩ := common dim x y
    exact join c (orthStep c x z xx zz xz) (orthStep c z y zz yy zy)
  · intro y h
    exact ⟨perp c x y, by rw [twice, h, xx, zero_smul, one_smul, zero_sub]⟩
  intro F G hF hG
  constructor
  · intro h
    let H := F.trans G.symm
    have comp (u : E) : G (H u) = F u := G.apply_symm_apply _
    have fix : H x = x := G.injective ((comp x).trans h)
    refine ⟨H, fix, (stab c x xx H fix).mp ?_, ?_⟩
    · intro u v
      apply G.injective
      rw [comp, hF u v, hG (H u) (H v), comp, comp]
    · ext u
      exact comp u
  · rintro ⟨H,fix,_,rfl⟩
    rw [LinearIsometryEquiv.trans_apply, fix]

