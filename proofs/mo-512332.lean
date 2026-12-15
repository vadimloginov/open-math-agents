import OMAStatements.S_mo_512332
import Mathlib

-- Problem: mo-512332
-- Upstream: https://mathoverflow.net/questions/512332
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Module Set Filter Topology
open scoped Manifold ContDiff
namespace OMA.Aux_mo_512332
open OMA.S_mo_512332

variable {n : ℕ}

lemma nearby {X : Type*} [TopologicalSpace X] (D : X → EndSpace n)
    (h : Continuous D) (x : X) :
    ∀ᶠ y in 𝓝 x, finrank ℝ (Hzero (D y)) ≤ finrank ℝ (Hzero (D x)) := by
  let R := LinearMap.range (D x).toLinearMap
  let b := finBasis ℝ R
  choose v hv using fun i => (b i).property
  have hi : LinearIndependent ℝ (fun i => D x (v i)) := by
    have e : (fun i => D x (v i)) = R.subtype ∘ b := funext hv
    rw [e]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr R.subtype_injective)
  have hc : Continuous (fun y i => D y (v i)) :=
    continuous_pi fun i => h.clm_apply continuous_const
  filter_upwards [hc.continuousAt.eventually hi.eventually] with y hy
  have hl : LinearIndependent ℝ (fun i => (D y).toLinearMap.rangeRestrict (v i)) :=
    LinearIndependent.of_comp (LinearMap.range (D y).toLinearMap).subtype hy
  have le := hl.fintype_card_le_finrank
  rw [Fintype.card_fin] at le
  unfold R at le
  unfold Hzero
  have ex := (D x).toLinearMap.finrank_range_add_finrank_ker
  have ey := (D y).toLinearMap.finrank_range_add_finrank_ker
  omega

noncomputable def diag : (Fin n → ℝ) →L[ℝ] EndSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i
    map_add' := by intro a b; ext v i; exact add_mul (a i) (b i) (v i)
    map_smul' := by intro c a; ext v i; exact mul_assoc c (a i) (v i) }

lemma dim (a : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (ha : ∀ i : Fin n, a i ≠ 0 ↔ k ≤ i.val) :
    finrank ℝ (Hzero (diag a)) = k := by
  let T : Hzero (diag a) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v i => v.val (i.castLE hk)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz (v : Hzero (diag a)) (i : Fin n) (hi : k ≤ i.val) : v.val i = 0 := by
    have e : diag a v.val = 0 := v.property
    have he : a i * v.val i = 0 := congrFun e i
    exact (mul_eq_zero.mp he).resolve_left ((ha i).mpr hi)
  have hb : Function.Bijective T := by
    constructor
    · intro v w e
      apply Subtype.ext
      funext i
      by_cases hi : i.val < k
      · exact congrFun e ⟨i.val, hi⟩
      · rw [hz v i (le_of_not_gt hi), hz w i (le_of_not_gt hi)]
    · intro w
      let v : Fin n → ℝ := fun i => if h : i.val < k then w ⟨i.val,h⟩ else 0
      have hv : v ∈ Hzero (diag a) := by
        change diag a v = 0
        funext i
        change a i * v i = 0
        by_cases hi : i.val < k
        · exact mul_eq_zero_of_left (by_contra fun h => (Nat.not_le.mpr hi) ((ha i).mp h)) _
        · simp [v, hi]
      refine ⟨⟨v,hv⟩, ?_⟩
      funext i
      change v (i.castLE hk) = w i
      simp [v, i.isLt]
  rw [(LinearEquiv.ofBijective T hb).finrank_eq, finrank_pi, Fintype.card_fin]

end OMA.Aux_mo_512332

open OMA.S_mo_512332 OMA.Aux_mo_512332

theorem OMA.solution : type_of% @OMA.S_mo_512332.main := by
  intro E H M _ _ _ _ I _ _ _ _ _
  have classify (n : ℕ) (k : M → ℕ) :
      (∃ D : M → EndSpace n, ContMDiff I 𝓘(ℝ, EndSpace n) ∞ D ∧
        ∀ x, finrank ℝ (Hzero (D x)) = k x) ↔
      (∀ x, k x ≤ n) ∧ UpperSemicontinuous k := by
    constructor
    · rintro ⟨D, hd, he⟩
      constructor
      · intro x
        rw [← he]
        simpa using (Hzero (D x)).finrank_le
      · intro x m hm
        filter_upwards [nearby D hd.continuous x] with y hy
        rw [he, he] at hy
        exact lt_of_le_of_lt hy hm
    · rintro ⟨hk, hu⟩
      choose f hf hs hp using fun i : Fin n =>
        (hu.isOpen_preimage (i.val + 1)).exists_contMDiff_support_eq (n := ⊤) I
      refine ⟨fun x => diag (fun i => f i x), ?_, fun x => dim _ _ (hk x) ?_⟩
      · exact diag.contMDiff.comp (contMDiff_pi_space.mpr hs)
      · intro i
        rw [← Function.mem_support, hf]
        exact Nat.lt_succ_iff
  refine ⟨classify, ?_⟩
  intro C hc hn
  classical
  let k : M → ℕ := fun x => if x ∈ C then 1 else 0
  have hu : UpperSemicontinuous k := by
    intro x m hm
    by_cases hx : x ∈ C
    · simp [k, hx] at hm
      exact Eventually.of_forall fun y => by simp [k]; split <;> omega
    · filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
      simpa [k, hx, show y ∉ C from hy] using hm
  obtain ⟨D, hd, he⟩ := (classify 1 k).mpr ⟨fun x => by unfold k; split <;> simp, hu⟩
  refine ⟨D, hd, fun x hx => by simp [he, k, hx], fun x hx => by simp [he, k, hx], ?_⟩
  intro h
  apply hn
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [h x] with y hy
  have eq := hy.some.finrank_eq
  simpa [he, k, hx] using eq
