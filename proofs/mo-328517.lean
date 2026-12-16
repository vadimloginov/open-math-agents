import OMAStatements.S_mo_328517
import Mathlib

-- Problem: mo-328517
-- Upstream: https://mathoverflow.net/questions/328517
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_328517
open OMA.S_mo_328517 Filter
open scoped InnerProductSpace
noncomputable section

abbrev I := Option (ℕ × Bool)
abbrev E := EuclideanSpace ℂ Bool
abbrev H := lp (fun _ : I => E) 2
abbrev D := E →L[ℂ] E
abbrev R := H →L[ℂ] H
def key (i : I) := i.map Prod.fst
def Acts (A : R) (F : Option ℕ → D) :=
  ∀ (x : H) (i : I), (A x) i = F (key i) (x i)

abbrev ins (i : I) := lp.singleContinuousLinearMap ℂ (fun _ : I => E) 2 i
abbrev ev (i : I) := lp.evalCLM ℂ (fun _ : I => E) 2 i

lemma on_single {A : R} {F} (h : Acts A F) (i : I) (y : E) :
    A (ins i y) = ins i (F (key i) y) := by
  apply lp.ext
  funext j
  rw [h]
  change F (key j) (lp.single (E := fun _ : I => E) 2 i y j) =
    lp.single (E := fun _ : I => E) 2 i (F (key i) y) j
  by_cases e : j = i
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ e, lp.single_apply_ne _ _ _ e, map_zero]

def alg (l : Filter ℕ) : StarSubalgebra ℂ R where
  carrier := {A | ∃ F, Acts A F ∧ ∀ᶠ n in l, F (some n) = F none}
  algebraMap_mem' c := ⟨fun _ => c • (1 : D), fun _ _ => rfl, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro A B ⟨F,h,f⟩ ⟨G,k,g⟩
    refine ⟨fun i => F i + G i, ?_, ?_⟩
    · intro x i
      exact congrArg₂ (· + ·) (h x i) (k x i)
    filter_upwards [f,g] with n a b using congrArg₂ (· + ·) a b
  mul_mem' := by
    rintro A B ⟨F,h,f⟩ ⟨G,k,g⟩
    refine ⟨fun i => F i * G i, ?_, ?_⟩
    · intro x i
      change (A (B x)) i = F (key i) (G (key i) (x i))
      rw [h,k]
    filter_upwards [f,g] with n a b using congrArg₂ (· * ·) a b
  star_mem' := by
    rintro A ⟨F,h,f⟩
    refine ⟨fun i => star (F i), ?_, f.mono fun _ e => congrArg star e⟩
    intro x i
    apply ext_inner_left ℂ
    intro y
    rw [← lp.inner_single_left i y (star A x), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (A (ins i y)) x = inner ℂ y (star (F (key i)) (x i))
    rw [on_single h, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact lp.inner_single_left _ _ _

def rep (j : Option ℕ) : I := j.map fun n => (n,false)

lemma von : IsVonNeumannAlgebra (alg ⊥) := by
  intro T ht
  refine ⟨fun j => (ev (rep j)).comp (T.comp (ins (rep j))), ?_, by simp⟩
  intro x i
  let j := rep (key i)
  have e : key j = key i := by cases i <;> rfl
  have hc := ht ((ins j).comp (ev i)) (by
    rintro A ⟨F,h,_⟩
    apply ContinuousLinearMap.ext
    intro z
    change A (ins j (z i)) = ins j ((A z) i)
    rw [on_single h,e,h])
  have eq := DFunLike.congr_fun hc x
  change T (ins j (x i)) = ins j ((T x) i) at eq
  change (T x) i = (T (ins j (x i))) j
  rw [eq]
  exact (lp.single_apply_self (E := fun _ : I => E) 2 j _).symm

lemma sep : HasSeparatingVector (alg atTop) := by
  classical
  let := Encodable.ofCountable I
  obtain ⟨w, hw, c, hs, _⟩ := posSumOfEncodable zero_lt_one I
  let b := EuclideanSpace.basisFun Bool ℂ
  let v : I → E := fun i => (w i : ℂ) • b ((i.getD (0,false)).2)
  have hv : Memℓp v 1 := by
    apply memℓp_gen
    simpa [v, norm_smul, b.norm_eq_one, abs_of_pos (hw _)] using hs.summable
  refine ⟨⟨v,hv.of_exponent_ge (by norm_num)⟩, ?_⟩
  rintro A ⟨F,h,f⟩ ha
  have hf (n : ℕ) : F (some n) = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro k
    have eq := h ⟨v,hv.of_exponent_ge (by norm_num)⟩ (some (n,k))
    rw [ha] at eq
    change (0 : E) = F (some n) ((w (some (n,k)) : ℂ) • b k) at eq
    rw [map_smul] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast (hw _).ne')
  obtain ⟨n,hn⟩ := f.exists
  have hz (j : Option ℕ) : F j = 0 := by
    cases j with
    | none => exact hn.symm.trans (hf n)
    | some m => exact hf m
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [h,hz]
  rfl

lemma kill (x : E) : ∃ T : D, T x = 0 ∧ T ≠ 0 := by
  let b := EuclideanSpace.basisFun Bool ℂ
  let p := innerSL ℂ (b true)
  have ep : p (b true) = 1 := by simp [p, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
  have ez : p (b false) = 0 := b.orthonormal.2 (by decide)
  by_cases e : p x = 0
  · refine ⟨p.smulRight (b true), by simp [e], fun h => ?_⟩
    have eq := DFunLike.congr_fun h (b true)
    simp [ep, b.orthonormal.ne_zero] at eq
  refine ⟨p x • (1 : D) - p.smulRight x, by simp, fun h => ?_⟩
  have eq := DFunLike.congr_fun h (b false)
  simp [ez,e,b.orthonormal.ne_zero] at eq

lemma nosep : ¬ HasSeparatingVector (alg ⊥) := by
  rintro ⟨v,hv⟩
  obtain ⟨T,ht,hn⟩ := kill (v none)
  let A : R := (ins none).comp (T.comp (ev none))
  have ha : A ∈ alg ⊥ := by
    refine ⟨fun j => if j = none then T else 0, ?_, by simp⟩
    intro x i
    change lp.single (E := fun _ : I => E) 2 none (T (x none)) i = _
    cases i with
    | none => rw [lp.single_apply_self]; rfl
    | some a => rw [lp.single_apply_ne _ _ _ (by simp)]; rfl
  have eq := hv A ha (by change ins none (T (v none)) = 0; rw [ht,map_zero])
  apply hn
  apply ContinuousLinearMap.ext
  intro y
  have e := DFunLike.congr_fun eq (ins none y)
  change ins none (T (lp.single (E := fun _ : I => E) 2 none y none)) = 0 at e
  rw [lp.single_apply_self] at e
  have g := congrArg (ev none) e
  change lp.single (E := fun _ : I => E) 2 none (T y) none = 0 at g
  rw [lp.single_apply_self] at g
  exact g

lemma dense : IsSOTDenseIn (alg atTop) (alg ⊥) := by
  classical
  rintro A ⟨F,h,_⟩ s ε he
  let C : R := lp.mapCLM (E := fun _ : I => E) (F := fun _ : I => E) 2
    (fun _ => F none) (norm_nonneg (F none)) (fun _ => le_rfl)
  let y (x : H) := (C - A) x
  let trunc (x : H) (t : Finset I) : H := ∑ i ∈ t, ins i (y x i)
  have hevent : ∀ᶠ t in atTop, ∀ x ∈ s, ‖y x - trunc x t‖ < ε := by
    rw [eventually_all_finset]
    intro x _
    have ht : Tendsto (trunc x) atTop (nhds (y x)) := lp.hasSum_single (by simp) (y x)
    filter_upwards [Metric.tendsto_nhds.mp ht ε he] with t ht'
    rwa [← dist_eq_norm, dist_comm]
  obtain ⟨t,ht⟩ := hevent.exists
  let u := insert none (t.image key)
  let G (j : Option ℕ) : D := if j ∈ u then 0 else 1
  let P : R := lp.mapCLM (E := fun _ : I => E) (F := fun _ : I => E) 2
    (fun i => G (key i)) zero_le_one (by intro i; unfold G; split <;> simp)
  have hp : Acts P G := fun _ _ => rfl
  refine ⟨A + P * (C - A), ⟨fun j => F j + G j * (F none - F j), ?_, ?_⟩, ?_⟩
  · intro x i
    change (A x) i + (P (y x)) i = F (key i) (x i) +
      G (key i) (F none (x i) - F (key i) (x i))
    rw [hp,h]
    change _ + G _ (F none (x i) - (A x) i) = _
    rw [h]
  · have hf : {n : ℕ | some n ∈ u}.Finite :=
      u.finite_toSet.preimage (fun _ _ _ _ e => Option.some.inj e)
    filter_upwards [hf.eventually_cofinite_notMem.filter_mono atTop_le_cofinite] with n hn
    have e : some n ∉ u := hn
    simp [G,e]
  intro x hx
  rw [add_sub_cancel_left]
  change ‖P (y x)‖ < ε
  refine lt_of_le_of_lt (lp.norm_mono (by norm_num) ?_) (ht x hx)
  intro i
  rw [hp]
  by_cases e : key i ∈ u
  · simp [G,e]
  have hi : i ∉ t := fun a => e (Finset.mem_insert_of_mem (Finset.mem_image_of_mem key a))
  have hz : trunc x t i = 0 := by
    change ev i (∑ j ∈ t, ins j (y x j)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    exact lp.single_apply_ne (E := fun _ : I => E) 2 j _ (fun hij => hi (hij ▸ hj))
  change ‖G (key i) (y x i)‖ ≤ ‖y x i - trunc x t i‖
  simp [G,e,hz]

end
end OMA.Aux_mo_328517

open OMA.Aux_mo_328517 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328517.main) := by
  intro h
  apply nosep
  apply h H (alg ⊥) (alg Filter.atTop) von _ dense sep
  rintro A ⟨F,hF,_⟩
  exact ⟨F,hF,by simp⟩
