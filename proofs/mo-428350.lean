import OMAStatements.S_mo_428350
import Mathlib

-- Problem: mo-428350
-- Upstream: https://mathoverflow.net/questions/428350
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_428350
open OMA.S_mo_428350 Finsupp
variable {F E G : Type} [Field F] [Field E] [Algebra F E] [Group G]
  (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)

lemma leftAdd (x y z : G →₀ E) :
    crossedMul τ c (x+y) z = crossedMul τ c x z + crossedMul τ c y z := by
  apply sum_add_index'
  · simp
  · intros
    simp only [add_mul, single_add, sum_add]

lemma rightAdd (x y z : G →₀ E) :
    crossedMul τ c x (y+z) = crossedMul τ c x y + crossedMul τ c x z := by
  unfold crossedMul
  rw [← sum_add]
  apply sum_congr
  intros
  apply sum_add_index'
  · simp
  · intros
    simp only [map_add, mul_add, add_mul, single_add]

lemma basis (g h : G) (a b : E) :
    crossedMul τ c (single g a) (single h b) =
      single (g*h) (a * τ g b * (c g h : E)) := by
  unfold crossedMul
  rw [sum_single_index (by simp), sum_single_index (by simp)]

lemma zl (x : G →₀ E) : crossedMul τ c 0 x = 0 := by simp [crossedMul]
lemma zr (x : G →₀ E) : crossedMul τ c x 0 = 0 := by simp [crossedMul]

lemma assoc (hc : IsTwoCocycle τ c) (x y z : G →₀ E) :
    crossedMul τ c (crossedMul τ c x y) z = crossedMul τ c x (crossedMul τ c y z) := by
  induction x using induction_linear with
  | zero => simp [zl]
  | add _ _ p q => rw [leftAdd, leftAdd, leftAdd, p, q]
  | single g a =>
    induction y using induction_linear with
    | zero => simp [zl, zr]
    | add _ _ p q => simp only [leftAdd, rightAdd, p, q]
    | single h b =>
      induction z using induction_linear with
      | zero => simp [zr]
      | add _ _ p q => simp only [rightAdd, p, q]
      | single k d =>
        simp only [basis, map_mul, AlgEquiv.mul_apply, mul_assoc]
        rw [hc g h k]
        congr 1
        ring

noncomputable def scale (α : G → Eˣ) (x : G →₀ E) : G →₀ E where
  support := x.support
  toFun g := x g * α g
  mem_support_toFun := by simp

omit [Group G] in
lemma scaleAdd (α : G → Eˣ) (x y : G →₀ E) :
    scale α (x+y) = scale α x + scale α y := by
  ext
  simp [scale, add_mul]

omit [Group G] in
lemma scaleSingle (α : G → Eˣ) (g : G) (a : E) :
    scale α (single g a) = single g (a * α g) := by
  classical
  ext h
  by_cases e : g = h <;> simp [scale, single_apply, e]


noncomputable abbrev productRing (hc : IsTwoCocycle τ c) : Ring (G →₀ E) where
  __ := (inferInstance : AddCommGroup (G →₀ E))
  mul := crossedMul τ c
  one := crossedOne c
  zero_mul := zl τ c
  mul_zero := zr τ c
  left_distrib := rightAdd τ c
  right_distrib := leftAdd τ c
  mul_assoc := assoc τ c hc
  one_mul := by
    change ∀ x, crossedMul τ c (crossedOne c) x = x
    intro x
    induction x using induction_linear with
    | zero => exact zr _ _ _
    | add _ _ p q => rw [rightAdd, p, q]
    | single g a =>
      have h := hc 1 1 g
      simp only [map_one, AlgEquiv.one_apply, one_mul] at h
      have e := mul_right_cancel₀ (c 1 g).ne_zero (h.trans (mul_comm _ _))
      rw [crossedOne, basis, one_mul, map_one, AlgEquiv.one_apply, e, mul_comm _ a,
        mul_assoc, Units.inv_mul, mul_one]
  mul_one := by
    change ∀ x, crossedMul τ c x (crossedOne c) = x
    intro x
    induction x using induction_linear with
    | zero => exact zl _ _ _
    | add _ _ p q => rw [leftAdd, p, q]
    | single g a =>
      have h := hc g 1 1
      simp only [mul_one] at h
      have e := mul_right_cancel₀ (c g 1).ne_zero h
      rw [crossedOne, basis, mul_one, ← e, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

lemma scalarL (t : F) (x y : G →₀ E) :
    crossedMul τ c (t • x) y = t • crossedMul τ c x y := by
  induction x using induction_linear with
  | zero => simp [zl]
  | add _ _ p q => simp only [smul_add, leftAdd, p, q]
  | single g a =>
    induction y using induction_linear with
    | zero => simp [zr]
    | add _ _ p q => simp only [smul_add, rightAdd, p, q]
    | single h b => rw [smul_single, basis, basis, smul_single, smul_mul_assoc, smul_mul_assoc]

lemma scalarR (t : F) (x y : G →₀ E) :
    crossedMul τ c x (t • y) = t • crossedMul τ c x y := by
  induction x using induction_linear with
  | zero => simp [zl]
  | add _ _ p q => simp only [smul_add, leftAdd, p, q]
  | single g a =>
    induction y using induction_linear with
    | zero => simp [zr]
    | add _ _ p q => simp only [smul_add, rightAdd, p, q]
    | single h b =>
      rw [smul_single, basis, basis, smul_single, map_smul, mul_smul_comm, smul_mul_assoc]


lemma twisted (d : G → G → Eˣ) (α : G → Eˣ)
    (hd : ∀ g h : G, (d g h : E) =
      (α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E))
    (x y : G →₀ E) :
    scale α (crossedMul τ d x y) = crossedMul τ c (scale α x) (scale α y) := by
  have z : scale α 0 = 0 := by ext; simp [scale]
  induction x using induction_linear with
  | zero => simp [zl, z]
  | add _ _ p q => simp only [scaleAdd, leftAdd, p, q]
  | single g a =>
    induction y using induction_linear with
    | zero => simp [zr, z]
    | add _ _ p q => simp only [scaleAdd, rightAdd, p, q]
    | single h b =>
      rw [basis, scaleSingle, scaleSingle, scaleSingle, basis, hd, map_mul]
      congr 1
      have u := Units.inv_mul (α (g*h))
      calc
        _ = a * (α g : E) * (τ g b * τ g (α h : E)) * (c g h : E) *
            (((α (g*h))⁻¹ : Eˣ) : E) * (α (g*h) : E) := by ring
        _ = _ := by rw [mul_assoc, u, mul_one]

noncomputable def liftEquiv {A B : Type} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (e : A ≃ B) (ha : ∀ x y, e (x+y) = e x + e y)
    (hm : ∀ x y, e (x*y) = e x * e y)
    (h : ∀ (t : F) (x : A), e (t • x) = t • e x) : A ≃ₐ[F] B :=
  let f : A ≃+* B := { e with map_add' := ha, map_mul' := hm }
  AlgEquiv.ofRingEquiv (f := f) (by
    intro t
    have H : f (t • (1 : A)) = t • f 1 := h t 1
    simpa only [Algebra.smul_def, map_one, mul_one] using H)

end OMA.Aux_mo_428350

open OMA.Aux_mo_428350 OMA.S_mo_428350

theorem OMA.solution : type_of% @OMA.S_mo_428350.main := by
  intro F E G _ _ _ _ τ c hc
  let r := productRing τ c hc
  let a : @Algebra F (G →₀ E) _ r.toSemiring :=
    @Algebra.ofModule F (G →₀ E) _ r.toSemiring inferInstance (scalarL τ c) (scalarR τ c)
  have hs : ∀ (t : F) (x : G →₀ E), a.smul t x = (algebraMap F E t) • x := by
    intro t x
    change t • x = (algebraMap F E t) • x
    ext
    simp [Algebra.smul_def]
  refine ⟨r, a, ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, hs⟩, ?_⟩
  intro d α hd s b hb
  obtain ⟨ha, _, hm, _, ht⟩ := hb
  let e : (G →₀ E) ≃ (G →₀ E) :=
    { toFun := scale α
      invFun := scale (fun g => (α g)⁻¹)
      left_inv := by
        intro x
        ext
        simp [scale]
      right_inv := by
        intro x
        ext
        simp [scale] }
  refine ⟨@liftEquiv F _ _ _ s r b a e ?_ ?_ ?_, scaleSingle α⟩
  · intro x y
    change scale α (s.add x y) = scale α x + scale α y
    rw [ha, scaleAdd]
  · intro x y
    change scale α (s.mul x y) = crossedMul τ c (scale α x) (scale α y)
    rw [hm, twisted τ c d α hd]
  intro t x
  change scale α (b.smul t x) = a.smul t (scale α x)
  rw [ht, hs]
  ext
  simp [scale]

