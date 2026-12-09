import OMAStatements.S_arxiv_2312_06076
import Mathlib

-- Problem: arxiv-2312.06076
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux231206076

open Finset in
theorem quad {m : ℕ} (K : Fin m → Fin m → ℝ) (hK : ∀ i j, K j i = -K i j) :
    ∑ i, ∑ l, (∑ j, K i j * K j l) ^ 2 ≤ (∑ i, ∑ j, K i j ^ 2) ^ 2 / 2 := by
  have perm1 : ∀ f : Fin m → Fin m → Fin m → Fin m → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
    fun f => sum_congr rfl fun i _ => sum_comm
  have perm2 : ∀ f : Fin m → Fin m → Fin m → Fin m → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l := by
    intro f
    have h1 : ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
    rw [h1]
    exact sum_congr rfl fun i _ => sum_comm
  have ht : ∑ i, ∑ l, (∑ j, K i j * K j l) ^ 2
      = ∑ i, ∑ l, ∑ j, ∑ k, (K i j * K j l) * (K i k * K k l) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [sq, sum_mul_sum]
  have hA : ∑ i, ∑ j, ∑ k, ∑ l, (K i j * K k l) ^ 2 = (∑ i, ∑ j, K i j ^ 2) ^ 2 := by
    symm
    rw [sq (∑ i, ∑ j, K i j ^ 2), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have hB : ∑ i, ∑ j, ∑ k, ∑ l, (K i k * K j l) ^ 2 = (∑ i, ∑ j, K i j ^ 2) ^ 2 :=
    (perm1 (fun i j k l => (K i k * K j l) ^ 2)).trans hA
  have hC : ∑ i, ∑ j, ∑ k, ∑ l, (K i l * K j k) ^ 2 = (∑ i, ∑ j, K i j ^ 2) ^ 2 :=
    (perm2 (fun i j k l => (K i l * K j k) ^ 2)).trans hA
  have hD : ∑ i, ∑ j, ∑ k, ∑ l, (K i j * K k l) * (K i k * K j l)
      = ∑ i, ∑ l, (∑ j, K i j * K j l) ^ 2 := by
    rw [ht]
    refine (perm2 (fun i j k l => (K i j * K k l) * (K i k * K j l))).trans ?_
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => by ring
  have hE : ∑ i, ∑ j, ∑ k, ∑ l, -((K i j * K k l) * (K i l * K j k))
      = ∑ i, ∑ l, (∑ j, K i j * K j l) ^ 2 := by
    rw [ht]
    refine (perm1 (fun i j k l => -((K i j * K k l) * (K i l * K j k)))).trans ?_
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun l _ => by rw [hK l k]; ring
  have hF : ∑ i, ∑ j, ∑ k, ∑ l, (K i k * K j l) * (K i l * K j k)
      = ∑ i, ∑ l, (∑ j, K i j * K j l) ^ 2 := by
    rw [ht]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by rw [hK k j, hK l j]; ring
  have hsum : ∑ i, ∑ j, ∑ k, ∑ l, (K i j * K k l - K i k * K j l + K i l * K j k) ^ 2
      = ∑ i, ∑ j, ∑ k, ∑ l, (K i j * K k l) ^ 2 + ∑ i, ∑ j, ∑ k, ∑ l, (K i k * K j l) ^ 2
        + ∑ i, ∑ j, ∑ k, ∑ l, (K i l * K j k) ^ 2
        - 2 * ∑ i, ∑ j, ∑ k, ∑ l, (K i j * K k l) * (K i k * K j l)
        - 2 * ∑ i, ∑ j, ∑ k, ∑ l, -((K i j * K k l) * (K i l * K j k))
        - 2 * ∑ i, ∑ j, ∑ k, ∑ l, (K i k * K j l) * (K i l * K j k) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  have h0 : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, (K i j * K k l - K i k * K j l + K i l * K j k) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ =>
      sq_nonneg _
  rw [hsum, hA, hB, hC, hD, hE, hF] at h0
  linarith

theorem hsq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : ∀ i j, K j i = -K i j) :
    ∑ i, ∑ j, ((K ^ 2 + 1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2
      = ∑ i, ∑ l, (∑ j, K i j * K j l) ^ 2 - 2 * ∑ i, ∑ j, K i j ^ 2 + m := by
  have e : ∀ i j, ((K ^ 2 + 1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2 = (∑ x, K i x * K x j) ^ 2 +
      if i = j then 2 * (∑ x, K i x * K x j) + 1 else 0 := by
    intro i j
    simp only [sq, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    split_ifs <;> ring
  have g : ∀ i, ∑ x, K i x * K x i = -∑ j, K i j ^ 2 := by
    intro i
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hK i x]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, g,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

end OMA.Aux231206076

open OMA.S_arxiv_2312_06076 OMA.Aux231206076 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06076.main := by
  intro m k hk c hskew hspan
  let A : Matrix (Fin m × Fin m) (Fin k) ℝ := Matrix.of fun p a => c p.2 p.1 a
  have hAinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hz : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hall : ∀ v ∈ Submodule.span ℝ (Set.range fun p : Fin m × Fin m => c p.1 p.2),
        v ⬝ᵥ (x - y) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨p, rfl⟩ := hv
        have := congrFun hz (p.2, p.1)
        simpa [A, Matrix.mulVec] using this
      | zero => simp
      | add f g _ _ hf hg => rw [add_dotProduct, hf, hg, add_zero]
      | smul a f _ hf => rw [smul_dotProduct, hf, smul_zero]
    have h1 := hall (x - y) (by rw [hspan]; trivial)
    have h2 : x - y = 0 := dotProduct_self_eq_zero.mp h1
    exact sub_eq_zero.mp h2
  have hQ : ((1 / 2 : ℝ) • (Aᴴ * A)).PosDef :=
    (Matrix.PosDef.conjTranspose_mul_self A hAinj).smul (by norm_num)
  have hbdd : BddBelow (deviationAt c '' {Q : Matrix (Fin k) (Fin k) ℝ | Q.PosDef}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q', -, rfl⟩
    unfold deviationAt
    exact mul_nonneg (by positivity)
      (Real.sSup_nonneg (by rintro _ ⟨μ, -, rfl⟩; exact Real.sqrt_nonneg _))
  refine (csInf_le hbdd ⟨_, hQ, rfl⟩).trans ?_
  unfold deviationAt
  have hS : sSup ((fun μ => hsNorm (kaplan c μ ^ 2 + 1)) ''
      {μ : Fin k → ℝ | μ ⬝ᵥ (((1 / 2 : ℝ) • (Aᴴ * A)) *ᵥ μ) = 1}) ≤ Real.sqrt ((m : ℝ) - 2) := by
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro _ ⟨μ, hμ, rfl⟩
    replace hμ : μ ⬝ᵥ (((1 / 2 : ℝ) • (Aᴴ * A)) *ᵥ μ) = 1 := hμ
    apply Real.sqrt_le_sqrt
    have hK : ∀ i j, kaplan c μ j i = -kaplan c μ i j := by
      intro i j
      simp only [kaplan, Matrix.of_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hskew j i]
      simp
    have hAμ : A *ᵥ μ = fun p => kaplan c μ p.1 p.2 := by
      funext p
      simp [A, kaplan, Matrix.mulVec, dotProduct, mul_comm]
    have key : μ ⬝ᵥ (((1 / 2 : ℝ) • (Aᴴ * A)) *ᵥ μ)
        = (1 / 2) * ∑ i, ∑ j, kaplan c μ i j ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose]
      simp only [star_trivial, hAμ]
      simp [dotProduct, Fintype.sum_prod_type, sq]
    rw [key] at hμ
    have hq := quad (fun i j => kaplan c μ i j) hK
    rw [hsq _ hK]
    have hs : ∑ i, ∑ j, kaplan c μ i j ^ 2 = 2 := by linarith
    rw [hs] at hq ⊢
    norm_num at hq
    linarith
  have hrw : Real.sqrt (((m : ℝ) - 2) / m) = 1 / Real.sqrt m * Real.sqrt ((m : ℝ) - 2) := by
    rw [Real.sqrt_div' _ (Nat.cast_nonneg m)]
    ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_left hS (by positivity)
