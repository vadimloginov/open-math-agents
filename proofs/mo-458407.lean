import OMAStatements.S_mo_458407
import Mathlib

-- Problem: mo-458407
-- Upstream: https://mathoverflow.net/questions/458407
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_458407
open OMA.S_mo_458407 CliffordAlgebra
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev Q := euclideanForm 3
abbrev C := CliffordAlgebra Q
abbrev G := (spinGroup Q).units
abbrev X := ι Q ![1,0,0]
abbrev Y := ι Q ![0,1,0]
abbrev Z := ι Q ![0,0,1]

lemma form (v : V) : Q v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  simp [Q, euclideanForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ, add_assoc]

lemma vec (v : V) : ι Q v = v 0 • X + v 1 • Y + v 2 • Z := by
  unfold X Y Z
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp
lemma third (a b c : ℝ) : ![a,b,c] 2 = c := rfl
lemma XX : X * X = 1 := by
  unfold X
  rw [ι_sq_scalar]
  norm_num [form, third]
lemma XXw (w : C) : X * (X * w) = w := by
  rw [← mul_assoc, XX, one_mul]
lemma YX : Y * X = -(X * Y) := by
  unfold Y X
  apply ι_mul_ι_comm_of_isOrtho
  norm_num [QuadraticMap.IsOrtho, form, third]
lemma YXw (w : C) : Y * (X * w) = -(X * (Y * w)) := by
  rw [← mul_assoc, YX, neg_mul, mul_assoc]
lemma YY : Y * Y = 1 := by
  unfold Y
  rw [ι_sq_scalar]
  norm_num [form, third]
lemma YYw (w : C) : Y * (Y * w) = w := by
  rw [← mul_assoc, YY, one_mul]
lemma ZX : Z * X = -(X * Z) := by
  unfold Z X
  apply ι_mul_ι_comm_of_isOrtho
  norm_num [QuadraticMap.IsOrtho, form, third]
lemma ZXw (w : C) : Z * (X * w) = -(X * (Z * w)) := by
  rw [← mul_assoc, ZX, neg_mul, mul_assoc]
lemma ZY : Z * Y = -(Y * Z) := by
  unfold Z Y
  apply ι_mul_ι_comm_of_isOrtho
  norm_num [QuadraticMap.IsOrtho, form, third]
lemma ZYw (w : C) : Z * (Y * w) = -(Y * (Z * w)) := by
  rw [← mul_assoc, ZY, neg_mul, mul_assoc]
lemma ZZ : Z * Z = 1 := by
  unfold Z
  rw [ι_sq_scalar]
  norm_num [form, third]
lemma ZZw (w : C) : Z * (Z * w) = w := by
  rw [← mul_assoc, ZZ, one_mul]

def E (a b c d : ℝ) : C := a • (1 : C) + b • (X*Y) + c • (X*Z) + d • (Y*Z)
def O (a b c d : ℝ) : C := a • X + b • Y + c • Z + d • (X*(Y*Z))

lemma ve (v : V) (a b c d : ℝ) :
    ι Q v * E a b c d = O (v 0*a-v 1*b-v 2*c) (v 1*a+v 0*b-v 2*d)
      (v 2*a+v 0*c+v 1*d) (v 0*d-v 1*c+v 2*b) := by
  rw [vec]
  simp only [E, O, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    XXw, YXw, YYw, ZXw, ZYw, YY, ZY, ZZ, mul_neg, neg_neg]
  module

lemma vo (v : V) (a b c d : ℝ) :
    ι Q v * O a b c d = E (v 0*a+v 1*b+v 2*c) (v 0*b-v 1*a+v 2*d)
      (v 0*c-v 2*a-v 1*d) (v 1*c-v 2*b+v 0*d) := by
  rw [vec]
  simp only [E, O, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    XXw, YXw, YYw, ZXw, ZYw, XX, YX, YY, ZX, ZY, ZZ, mul_neg, neg_neg]
  module

lemma coords (x : C) (hx : x ∈ evenOdd Q 0) : ∃ a b c d, x = E a b c d := by
  induction x, hx using even_induction Q with
  | algebraMap r => exact ⟨r,0,0,0, by simp [E, Algebra.algebraMap_eq_smul_one]⟩
  | add x y _ _ h k =>
    obtain ⟨a,b,c,d,rfl⟩ := h
    obtain ⟨e,f,g,i,rfl⟩ := k
    exact ⟨a+e,b+f,c+g,d+i, by unfold E; module⟩
  | ι_mul_ι_mul u v x _ h =>
    obtain ⟨a,b,c,d,rfl⟩ := h
    rw [mul_assoc, ve, vo]
    exact ⟨_,_,_,_,rfl⟩

lemma conjE (a b c d : ℝ) : star (E a b c d) = E a (-b) (-c) (-d) := by
  simp only [E, star_add, CliffordAlgebra.star_smul, star_one, star_mul,
    show star X = -X from star_ι _, show star Y = -Y from star_ι _,
    show star Z = -Z from star_ι _, neg_mul_neg, YX, ZX, ZY, smul_neg, neg_smul]

lemma normE (a b c d : ℝ) : E a b c d * star (E a b c d) =
    algebraMap ℝ C (a^2+b^2+c^2+d^2) := by
  rw [conjE, Algebra.algebraMap_eq_smul_one]
  simp only [E, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, XXw, YXw, YYw, ZXw, ZYw, XX, YX, YY, ZY, ZZ, mul_neg, neg_neg]
  module

lemma normE' (a b c d : ℝ) : star (E a b c d) * E a b c d =
    algebraMap ℝ C (a^2+b^2+c^2+d^2) := by
  simpa only [← conjE, star_star, neg_sq] using normE a (-b) (-c) (-d)

lemma nilE (x : C) (hx : x ∈ evenOdd Q 0) (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨a,b,c,d,rfl⟩ := coords x hx
  have hc : Commute (E a b c d) (star (E a b c d)) := (normE a b c d).trans (normE' a b c d).symm
  obtain ⟨n,h⟩ := hc.isNilpotent_mul_right hn
  rw [normE, ← map_pow, ← map_zero (algebraMap ℝ C)] at h
  have hz := eq_zero_of_pow_eq_zero ((algebraMap ℝ C).injective h)
  have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
  have hc' : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  simp [ha,hb,hc',hd,E]

lemma factorVec (a b c d : ℝ) :
    ∃ v : V, Q v ≠ 0 ∧ ι Q v * E a b c d ∈ Set.range (ι Q) := by
  have h : ∃ v : V, Q v ≠ 0 ∧ v 0*d-v 1*c+v 2*b = 0 := by
    by_cases hd : d = 0
    · exact ⟨![1,0,0], by norm_num [form, third], by simp [hd,third]⟩
    · refine ⟨![c,d,0], ?_, ?_⟩
      · simp [form, third]
        nlinarith [sq_pos_of_ne_zero hd]
      · simp [third, mul_comm]
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,?_⟩
  rw [ve, he]
  generalize v 0*a-v 1*b-v 2*c = r
  generalize v 1*a+v 0*b-v 2*d = s
  generalize v 2*a+v 0*c+v 1*d = t
  exact ⟨![r,s,t], by rw [vec]; simp [O,third]⟩

lemma lip (u : Cˣ) (a b c d : ℝ) (hu : u.val = E a b c d) : u ∈ lipschitzGroup Q := by
  obtain ⟨v,hv,h⟩ := factorVec a b c d
  have hwunit : IsUnit (ι Q v) := by
    refine ⟨⟨ι Q v, (Q v)⁻¹ • ι Q v, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ hv]
    · rw [smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ hv]
  obtain ⟨w,hw⟩ := hwunit
  have hw' : w ∈ lipschitzGroup Q := Subgroup.subset_closure (show w.val ∈ Set.range (ι Q) from ⟨v,hw.symm⟩)
  have hw'' : w*u ∈ lipschitzGroup Q := by
    apply Subgroup.subset_closure
    change w.val * u.val ∈ Set.range (ι Q)
    rwa [hw,hu]
  simpa using (lipschitzGroup Q).mul_mem ((lipschitzGroup Q).inv_mem hw') hw''

lemma evenE (a b c d : ℝ) : E a b c d ∈ even Q := by
  have pair (v w : V) : ι Q v * ι Q w ∈ even Q := ι_mul_ι_mem_evenOdd_zero Q v w
  exact (even Q).add_mem ((even Q).add_mem ((even Q).add_mem
    ((even Q).smul_mem (even Q).one_mem a) ((even Q).smul_mem (pair _ _) b))
    ((even Q).smul_mem (pair _ _) c)) ((even Q).smul_mem (pair _ _) d)

lemma realize (a b c d : ℝ) (h : a^2+b^2+c^2+d^2 = 1) :
    ∃ x : G, x.val.val = E a b c d := by
  have h₁ := normE a b c d
  have h₂ := normE' a b c d
  rw [h,map_one] at h₁ h₂
  let u : Cˣ := ⟨E a b c d, star (E a b c d), h₁, h₂⟩
  have hu : u.val ∈ spinGroup Q :=
    ⟨pinGroup.units_mem_iff.mpr ⟨lip u a b c d rfl, h₂, h₁⟩, evenE a b c d⟩
  exact ⟨⟨u,hu,spinGroup.star_mem hu⟩,rfl⟩

abbrev P := ℝ × ℝ × ℝ × ℝ
def sphere : Set P := {p | p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2 = 1}
def param (p : P) := E p.1 p.2.1 p.2.2.1 p.2.2.2

lemma compactSphere : IsCompact sphere := by
  apply (isCompact_Icc (a := ((-1,-1,-1,-1) : P)) (b := (1,1,1,1))).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  rintro ⟨a,b,c,d⟩ h
  change a^2+b^2+c^2+d^2 = 1 at h
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  constructor <;> refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

local instance topC : TopologicalSpace C := moduleTopology ℝ C
local instance topG : TopologicalSpace G :=
  TopologicalSpace.induced (fun x : G => x.val.val) topC

lemma compactG : CompactSpace G := by
  let : ContinuousAdd C := IsModuleTopology.toContinuousAdd ℝ C
  have hc : Continuous param := by unfold param E; fun_prop
  have hi : Topology.IsInducing (fun x : G => x.val.val) := ⟨rfl⟩
  rw [← isCompact_univ_iff, hi.isCompact_iff]
  convert compactSphere.image hc using 1
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    have hu : u.val.val ∈ spinGroup Q := u.property.1
    obtain ⟨a,b,c,d,he⟩ := coords _ (spinGroup.mem_even hu)
    refine ⟨(a,b,c,d), ?_,he.symm⟩
    change a^2+b^2+c^2+d^2 = 1
    apply (algebraMap ℝ C).injective
    rw [map_one, ← normE, ← he]
    exact spinGroup.mul_star_self_of_mem hu
  · rintro ⟨⟨a,b,c,d⟩,h,rfl⟩
    obtain ⟨u,hu⟩ := realize a b c d h
    exact ⟨u,Set.mem_univ _,hu⟩

lemma closedBot : IsClosed ((⊥ : Subgroup G) : Set G) := by
  have he : ((⊥ : Subgroup G) : Set G) =
      ⋂ f : C →ₗ[ℝ] ℝ, {x : G | f x.val.val = f 1} := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_bot, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl f
      rfl
    · intro h
      apply Subtype.ext
      apply Units.ext
      change x.val.val = 1
      by_contra hn
      obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hn)
      exact hf (by rw [map_sub, h f, sub_self])
  rw [he]
  have hc : Continuous (fun x : G => x.val.val) := continuous_induced_dom
  exact isClosed_iInter fun f =>
    isClosed_eq ((IsModuleTopology.continuous_of_linearMap f).comp hc) continuous_const

lemma maximalBot : Maximal (abelianUnipotent (spinGroup Q)) ⊥ := by
  constructor
  · constructor
    · intro x hx
      rw [Subgroup.mem_bot.mp hx]
      change IsNilpotent ((1 : C) - 1)
      rw [sub_self]
      exact ⟨1, pow_one _⟩
    · intro x hx y _
      rw [Subgroup.mem_bot.mp hx]
      exact Commute.one_left _
  · intro U hU _ x hx
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Units.ext
    have he := spinGroup.mem_even (show x.val.val ∈ spinGroup Q from x.property.1)
    exact sub_eq_zero.mp (nilE _ ((even Q).sub_mem he (even Q).one_mem) (hU.1 x hx))

lemma failure : ¬ orbitClosureProperty (spinGroup Q) := by
  intro h
  have hC : CompactSpace G := compactG
  have hd : DiscreteTopology (⊥ : Subgroup G) := inferInstance
  have hq : CompactSpace (G ⧸ (⊥ : Subgroup G)) := inferInstance
  have he := h ⊥ ⊥ ⊥ hd hq maximalBot closedBot (by
    have hc := closedBot
    rw [Subgroup.coe_bot] at hc ⊢
    simpa only [Set.singleton_mul_singleton, one_mul] using hc.closure_eq)
  obtain ⟨x,hx⟩ := realize (-1) 0 0 0 (by norm_num)
  have hx' : x ∈ (⊥ : Subgroup G) := he.symm ▸ (Subgroup.mem_top x)
  rw [Subgroup.mem_bot.mp hx'] at hx
  change (1 : C) = _ at hx
  have hn : (1 : C) = -1 := by simpa [E] using hx
  have hr : (1 : ℝ) = -1 := (algebraMap ℝ C).injective (by rw [map_neg,map_one]; exact hn)
  norm_num at hr

end
end OMA.Aux_mo_458407

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458407.main) := by
  intro h
  exact OMA.Aux_mo_458407.failure ((h 3).2.2 le_rfl)
