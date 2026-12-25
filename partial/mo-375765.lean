import OMAStatements.S_mo_375765
import Mathlib

-- ID: mo-375765
-- UTC: 2026-12-25T13:38:55Z
-- Source: ca1213f29c07f8dcfcc0d3e1b455c7dad2861bfd
-- Upstream: e04ee2c22aa4a170ee20e05982e89a52cdc11816
-- Model: GPT-6
-- It remains to integrate the infinitesimal coordinate changes to graded automorphisms.

open MvPolynomial OMA.S_mo_375765

variable {m : ℕ} {w : Fin m → ℕ} {d : ℕ}
  {f g : MvPolynomial (Fin m) ℂ}

theorem OMA.partial_1 (hg : g.IsWeightedHomogeneous w d)
    (i : Fin m) (a : MvPolynomial (Fin m) ℂ) :
    weightedHomogeneousComponent w d (a * pderiv i g) =
      weightedHomogeneousComponent w (w i) a * pderiv i g := by
  induction a using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial u c =>
    have hu := isWeightedHomogeneous_monomial w u c rfl
    induction hg using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q hp hq h1 h2 => rw [map_add, mul_add, map_add, h1, h2, mul_add]
    | monomial v b hv =>
      rw [pderiv_monomial]
      by_cases hi : v i = 0
      · simp [hi]
      have hv' := Finsupp.weight_sub_single_add (w := w) hi
      have hm := hu.mul (isWeightedHomogeneous_monomial w
        (v - Finsupp.single i 1) (b * (v i : ℂ)) rfl)
      by_cases he : Finsupp.weight w u = w i
      · have hu' : (monomial u c).IsWeightedHomogeneous w (w i) := he ▸ hu
        rw [hu'.weightedHomogeneousComponent_same]
        have e : Finsupp.weight w u + Finsupp.weight w (v - Finsupp.single i 1) = d := by omega
        rw [e] at hm
        exact hm.weightedHomogeneousComponent_same
      · rw [hu.weightedHomogeneousComponent_ne _ (Ne.symm he), zero_mul]
        exact hm.weightedHomogeneousComponent_ne _ (by omega)

theorem OMA.partial_2 (hf : f.IsWeightedHomogeneous w d)
    (hg : g.IsWeightedHomogeneous w d) (h : f ∈ jacobianIdeal g) :
    ∃ a : Fin m → MvPolynomial (Fin m) ℂ,
      (∀ i, (a i).IsWeightedHomogeneous w (w i)) ∧ ∑ i, a i * pderiv i g = f := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  refine ⟨fun i => weightedHomogeneousComponent w (w i) (c i),
    fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  simp_rw [← OMA.partial_1 hg]
  rw [← map_sum, hc, hf.weightedHomogeneousComponent_same]

theorem OMA.partial_3 (hd : 0 < d) (hf : f.IsWeightedHomogeneous w d) :
    f ∈ jacobianIdeal f := by
  have h : d • f ∈ jacobianIdeal f := by
    rw [← hf.sum_weight_X_mul_pderiv]
    exact Ideal.sum_mem _ fun i _ => (jacobianIdeal f).smul_of_tower_mem (w i)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h
  have h' := (jacobianIdeal f).smul_of_tower_mem (d : ℂ)⁻¹ h
  rwa [inv_smul_smul₀ (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)] at h'

theorem OMA.partial_4 (hd : 0 < d) (hf : f.IsWeightedHomogeneous w d)
    (hg : g.IsWeightedHomogeneous w d) (hj : jacobianIdeal f = jacobianIdeal g) :
    ∃ a : Fin m → MvPolynomial (Fin m) ℂ,
      (∀ i, (a i).IsWeightedHomogeneous w (w i)) ∧ ∑ i, a i * pderiv i g = f - g :=
  OMA.partial_2 (hf.sub hg) hg ((jacobianIdeal g).sub_mem
    (hj ▸ OMA.partial_3 hd hf) (OMA.partial_3 hd hg))

theorem OMA.partial_5 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] (A B : V →ₗ[ℂ] W) (h : B.range ≤ A.range) :
    {z : ℂ | (A + z • B).range ≠ A.range}.Finite := by
  have hs : A.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict hs
  let T := S.comp (B.codRestrict A.range fun x => h ⟨x, rfl⟩)
  have ht (x : V) : A (T x) = B x := by
    exact congrArg Subtype.val (LinearMap.congr_fun hS
      (⟨B x, h ⟨x, rfl⟩⟩ : A.range))
  refine ((Module.End.finite_hasEigenvalue T).preimage
    (f := fun z : ℂ => -z⁻¹) (by intro a _ b _ hab; simpa using hab)).subset ?_
  intro z hz
  change (A + z • B).range ≠ A.range at hz
  have hz0 : z ≠ 0 := by intro e; simp [e] at hz
  by_contra hn
  apply hz
  have hi : Function.Injective ⇑(LinearMap.id + z • T : V →ₗ[ℂ] V) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    change x + z • T x = 0 at hx
    change x = 0
    by_contra hne
    apply hn
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
    rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hx, inv_smul_smul₀ hz0]
  have e : A + z • B = A.comp (LinearMap.id + z • T) := by
    ext x
    simp [ht]
  rw [e, LinearMap.range_comp, LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp hi), Submodule.map_top]

open scoped Topology
open Filter

local notation "R" => MvPolynomial (Fin m) ℂ

theorem OMA.partial_6 (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hj : jacobianIdeal f = jacobianIdeal g) :
    ∃ T : R → ((i : Fin m) → ↥(weightedHomogeneousSubmodule ℂ w (w i))) →ₗ[ℂ] R,
      (∀ p a, T p a = ∑ i, (a i : R) * pderiv i p) ∧
      (T f).range = (T g).range ∧ g - f ∈ (T f).range ∧
      {z : ℂ | (T (f + z • (g - f))).range ≠ (T f).range}.Finite := by
  let (i : Fin m) : Module.Finite ℂ ↥(weightedHomogeneousSubmodule ℂ w (w i)) :=
    Module.Finite.of_fg (weightedHomogeneousSubmodule_fg ℂ w (fun j => (hw j).ne') _)
  let T (p : R) : ((i : Fin m) → ↥(weightedHomogeneousSubmodule ℂ w (w i))) →ₗ[ℂ] R :=
    { toFun := fun a => ∑ i, (a i : R) * pderiv i p
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have incl (p q : R) (hp : p.IsWeightedHomogeneous w d)
      (hq : q.IsWeightedHomogeneous w d) (he : jacobianIdeal p = jacobianIdeal q) :
      (T p).range ≤ (T q).range := by
    rintro _ ⟨a, rfl⟩
    have H : (T p a).IsWeightedHomogeneous w d := by
      have e : weightedHomogeneousComponent w d (T p a) = T p a := by
        change weightedHomogeneousComponent w d (∑ i, (a i : R) * pderiv i p) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have ha : (a i : R).IsWeightedHomogeneous w (w i) := (a i).property
        rw [OMA.partial_1 hp, ha.weightedHomogeneousComponent_same]
      exact e ▸ weightedHomogeneousComponent_isWeightedHomogeneous (w := w) d (T p a)
    have J : T p a ∈ jacobianIdeal q := by
      rw [← he]
      change (∑ i, (a i : R) * pderiv i p) ∈ jacobianIdeal p
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨b, hb, e⟩ := OMA.partial_2 H hq J
    exact ⟨fun i => ⟨b i, hb i⟩, e⟩
  have he := le_antisymm (incl f g hf hg hj) (incl g f hg hf hj.symm)
  obtain ⟨b, hb, e⟩ := OMA.partial_4 hd hg hf hj.symm
  refine ⟨T, fun _ _ => rfl, he, ⟨fun i => ⟨b i, hb i⟩, e⟩, ?_⟩
  have hB : (T g - T f).range ≤ (T f).range := by
    rintro _ ⟨a, rfl⟩
    exact (T f).range.sub_mem (he.ge ⟨a, rfl⟩) ⟨a, rfl⟩
  have eq (z : ℂ) : T (f + z • (g - f)) = T f + z • (T g - T f) := by
    apply LinearMap.ext
    intro a
    simp [T, mul_add, mul_sub, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.smul_sum]
  simp_rw [eq]
  exact OMA.partial_5 _ _ hB


theorem OMA.partial_7 {a : Fin m → R}
    (ha : ∀ i, (a i).IsWeightedHomogeneous w (w i))
    (hf : f.IsWeightedHomogeneous w d) : (aeval a f).IsWeightedHomogeneous w d := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial v c hv =>
    rw [aeval_monomial, algebraMap_eq, ← hv, Finsupp.weight_apply]
    apply IsWeightedHomogeneous.C_mul
    exact IsWeightedHomogeneous.prod v.support (fun i => a i ^ v i)
      (fun i => v i • w i) (fun i _ => (ha i).pow _)

theorem OMA.partial_8 (hw : ∀ i, 0 < w i) (a : Fin m → R)
    (ha : ∀ i, (a i).IsWeightedHomogeneous w (w i))
    (hi : ∀ i, Set.InjOn (aeval a) (weightedHomogeneousSubmodule ℂ w (w i) : Set R)) :
    ∃ φ : R ≃ₐ[ℂ] R, (∀ u, φ u = aeval a u) ∧
      ∀ (n : ℕ) (u : R), u.IsWeightedHomogeneous w n →
        (φ u).IsWeightedHomogeneous w n ∧ (φ.symm u).IsWeightedHomogeneous w n := by
  have inv (i : Fin m) : ∃ b : R, b.IsWeightedHomogeneous w (w i) ∧ aeval a b = X i := by
    let W := weightedHomogeneousSubmodule ℂ w (w i)
    let _ : Module.Finite ℂ W := Module.Finite.of_fg
      (weightedHomogeneousSubmodule_fg ℂ w (fun j => (hw j).ne') _)
    let A : W →ₗ[ℂ] W := ((aeval a).toLinearMap.comp W.subtype).codRestrict W
      (fun x => OMA.partial_7 ha x.property)
    have hA : Function.Injective A := by
      intro x y he
      exact Subtype.ext (hi i x.property y.property (congrArg Subtype.val he))
    obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.mp hA
      ⟨X i, isWeightedHomogeneous_X ℂ w i⟩
    exact ⟨b, b.property, congrArg Subtype.val hb⟩
  choose b hb hba using inv
  have hab (u : R) : aeval a (aeval b u) = u := by
    have e : (aeval a).comp (aeval b) = AlgHom.id ℂ R := by
      ext i : 1
      simp only [AlgHom.comp_apply, aeval_X, hba, AlgHom.id_apply]
    exact AlgHom.congr_fun e u
  have hback : (aeval b).comp (aeval a) = AlgHom.id ℂ R := by
    ext i : 1
    change aeval b (aeval a (X i)) = X i
    apply hi i (OMA.partial_7 hb (OMA.partial_7 ha (isWeightedHomogeneous_X ℂ w i)))
      (isWeightedHomogeneous_X ℂ w i)
    exact hab _
  let φ := AlgEquiv.ofAlgHom (aeval a) (aeval b)
    (by ext i : 1; simp only [AlgHom.comp_apply, aeval_X, hba, AlgHom.id_apply]) hback
  exact ⟨φ, fun _ => rfl, fun _ _ h => ⟨OMA.partial_7 ha h, OMA.partial_7 hb h⟩⟩

-- Local integration is the remaining hypothesis. For the pencil p + z q the
-- tangent map factors as T_p (1 + z D), where T_q = T_p D.
theorem OMA.partial_9 (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hj : jacobianIdeal f = jacobianIdeal g)
    (flow : ∀ (p q : R), p.IsWeightedHomogeneous w d → q.IsWeightedHomogeneous w d →
      ∀ T : R → ((i : Fin m) → ↥(weightedHomogeneousSubmodule ℂ w (w i))) →ₗ[ℂ] R,
      (∀ u a, T u a = ∑ i, (a i : R) * pderiv i u) →
      q ∈ (T p).range → (T q).range ≤ (T p).range →
      ∀ᶠ z : ℂ in 𝓝 0, ∃ a : Fin m → R, (∀ i, (a i).IsWeightedHomogeneous w (w i)) ∧
        (∀ i, Set.InjOn (aeval a) (weightedHomogeneousSubmodule ℂ w (w i) : Set R)) ∧
        aeval a (p + z • q) = p) :
    ∃ φ : R ≃ₐ[ℂ] R, (∀ i, (φ (X i)).IsWeightedHomogeneous w (w i)) ∧ φ g = f := by
  obtain ⟨T, ht, he, hq, hbad⟩ := OMA.partial_6 hw hd hf hg hj
  let P (x : ℂ) := f + x • (g - f)
  let U := {z : ℂ | (T (P z)).range ≠ (T f).range}ᶜ
  have hc : IsPreconnected U := (hbad.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have h0 : (0 : ℂ) ∈ U := by simp [U, P]
  have h1 : (1 : ℂ) ∈ U := by simp [U, P, he]
  let E (x y : ℂ) := ∃ φ : R ≃ₐ[ℂ] R, φ (P y) = P x ∧
    ∀ (n : ℕ) (u : R), u.IsWeightedHomogeneous w n →
      (φ u).IsWeightedHomogeneous w n ∧ (φ.symm u).IsWeightedHomogeneous w n
  have hE : E 0 1 := by
    refine hc.induction₂ E ?_ ?_ ?_ h0 h1
    · intro x hx
      have hp : (P x).IsWeightedHomogeneous w d :=
        hf.add ((weightedHomogeneousSubmodule ℂ w d).smul_mem x (hg.sub hf))
      have shift (z : ℂ) : P x + z • (g - f) = P (x + z) := by
        simp [P, add_smul, add_assoc]
      have hr : (T (P x)).range = (T f).range := not_not.mp hx
      have hflow := flow (P x) (g - f) hp (hg.sub hf) T ht (hr.symm ▸ hq) (by
        rw [hr]
        rintro _ ⟨a, rfl⟩
        have hsub : T (g - f) a = T g a - T f a := by
          simp only [ht, map_sub, mul_sub, Finset.sum_sub_distrib]
        rw [hsub]
        exact (T f).range.sub_mem (he.ge ⟨a, rfl⟩) ⟨a, rfl⟩)
      have hlim : Tendsto (fun y : ℂ => y - x) (𝓝 x) (𝓝 0) := by
        simpa [Pi.sub_def, id_eq] using (continuous_id.sub (continuous_const (y := x))).tendsto x
      apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [hlim.eventually hflow] with y hy
      rw [shift, add_sub_cancel] at hy
      obtain ⟨a, ha, hi, heq⟩ := hy
      obtain ⟨φ, hφ, hgr⟩ := OMA.partial_8 hw a ha hi
      exact ⟨φ, (hφ _).trans heq, hgr⟩
    · rintro x y z _ _ _ ⟨a, ha, ga⟩ ⟨b, hb, gb⟩
      exact ⟨b.trans a, by simp [hb, ha], fun n u hu =>
        ⟨(ga n _ (gb n u hu).1).1, (gb n _ (ga n u hu).2).2⟩⟩
    · rintro x y _ _ ⟨a, ha, ga⟩
      exact ⟨a.symm, by rw [← ha, a.symm_apply_apply], fun n u hu => (ga n u hu).symm⟩
  obtain ⟨φ, hφ, hgrade⟩ := hE
  exact ⟨φ, fun i => (hgrade _ _ (isWeightedHomogeneous_X _ _ _)).1, by simpa [P] using hφ⟩

theorem OMA.partial_10 {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (A B : (Fin n → ℂ) →ₗ[ℂ] W) (h : B.range ≤ A.range) {q : W} (hq : q ∈ A.range) :
    ∃ b : ℂ → Fin n → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ z : ℂ in 𝓝 0, A (b z) + z • B (b z) = q := by
  let E := Fin n → ℂ
  have hs : A.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict hs
  let D : E →L[ℂ] E := LinearMap.toContinuousLinearMap
    (S.comp (B.codRestrict A.range fun x => h ⟨x, rfl⟩))
  have ht (x : E) : A (D x) = B x := by
    exact congrArg Subtype.val (LinearMap.congr_fun hS
      (⟨B x, h ⟨x, rfl⟩⟩ : A.range))
  obtain ⟨v, rfl⟩ := hq
  let F (z : ℂ) : E →L[ℂ] E := 1 + z • D
  have hF : AnalyticAt ℂ F 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hu : IsUnit (F 0) := by
    have e : F 0 = 1 := by ext v i; simp [F, E]
    rw [e]; exact isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (F 0) := analyticAt_inverse hu.unit
  refine ⟨fun z => Ring.inverse (F z) v, ?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp (hi.comp hF)
  · have H : ∀ᶠ z in 𝓝 (0 : ℂ), IsUnit (F z) :=
      hF.continuousAt.eventually (Units.isOpen.eventually_mem hu)
    filter_upwards [H] with z hz
    have e := congrArg (fun L : E →L[ℂ] E => A (L v)) (Ring.mul_inverse_cancel (F z) hz)
    change A (Ring.inverse (F z) v + z • D (Ring.inverse (F z) v)) = A v at e
    rw [map_add, map_smul, ht] at e
    exact e

-- The only remaining step is local integration of an analytic family of
-- graded vector fields. Here L writes the field in fixed linear coordinates.
theorem OMA.partial_11 (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hj : jacobianIdeal f = jacobianIdeal g)
    (flow : ∀ (p q : R), p.IsWeightedHomogeneous w d → q.IsWeightedHomogeneous w d →
      ∀ (n : ℕ) (L : (Fin n → ℂ) →ₗ[ℂ] ((i : Fin m) → ↥(weightedHomogeneousSubmodule ℂ w (w i))))
        (b : ℂ → Fin n → ℂ), AnalyticAt ℂ b 0 →
      (∀ᶠ z : ℂ in 𝓝 0, ∑ i, (L (b z) i : R) * pderiv i (p + z • q) = q) →
      ∀ᶠ z : ℂ in 𝓝 0, ∃ a : Fin m → R, (∀ i, (a i).IsWeightedHomogeneous w (w i)) ∧
        (∀ i, Set.InjOn (aeval a) (weightedHomogeneousSubmodule ℂ w (w i) : Set R)) ∧
        aeval a (p + z • q) = p) :
    ∃ φ : R ≃ₐ[ℂ] R, (∀ i, (φ (X i)).IsWeightedHomogeneous w (w i)) ∧ φ g = f := by
  apply OMA.partial_9 hw hd hf hg hj
  intro p q hp hq T ht hmem hle
  let (i : Fin m) : Module.Finite ℂ ↥(weightedHomogeneousSubmodule ℂ w (w i)) :=
    Module.Finite.of_fg (weightedHomogeneousSubmodule_fg ℂ w (fun j => (hw j).ne') _)
  let V := (i : Fin m) → ↥(weightedHomogeneousSubmodule ℂ w (w i))
  let L := (Module.finBasis ℂ V).equivFun.symm
  have hr (u : R) : ((T u).comp L.toLinearMap).range = (T u).range := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr L.surjective, Submodule.map_top]
  obtain ⟨b, hb, H⟩ := OMA.partial_10 ((T p).comp L.toLinearMap)
    ((T q).comp L.toLinearMap) (by rw [hr, hr]; exact hle) (q := q) (by rw [hr]; exact hmem)
  apply flow p q hp hq _ L.toLinearMap b hb
  filter_upwards [H] with z hz
  change T p (L (b z)) + z • T q (L (b z)) = q at hz
  rw [ht, ht] at hz
  simpa [mul_add, Finset.sum_add_distrib, Finset.smul_sum] using hz
