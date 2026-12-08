import OMAStatements.S_mo_341995
import Mathlib

-- Problem: mo-341995
-- Upstream: https://mathoverflow.net/questions/341995
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux341995
open OMA.S_mo_341995 Finset Function

variable {K : Type} [Field K] {n : ℕ}

lemma alt_comp_perm (x : Fin n → K) (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    alt x (c ∘ σ) = (Equiv.Perm.sign σ : ℤ) * alt x c := by
  unfold alt
  rw [← Matrix.det_permute']
  rfl

lemma alt_not_inj (x : Fin n → K) (c : Fin n → ℕ) (h : ¬ Injective c) : alt x c = 0 := by
  unfold alt
  simp only [Injective] at h; push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  apply Matrix.det_zero_of_column_eq hne
  intro k; simp [hij]

lemma alt_x_not_inj (x : Fin n → K) (c : Fin n → ℕ) (h : ¬ Injective x) : alt x c = 0 := by
  unfold alt
  simp only [Injective] at h; push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  apply Matrix.det_zero_of_row_eq hne
  ext k; simp [hij]

lemma alt_stair_zero (x : Fin n → K) (h : alt x (stair n) = 0) : ¬ Injective x := by
  have h1 : alt x (stair n) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) * (Matrix.vandermonde x).det := by
    unfold alt; rw [← Matrix.det_permute']; congr 1; ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, stair,
      Fin.revPerm_apply, Fin.val_rev, id]
    congr 1; omega
  rw [h1] at h
  have h2 : (Matrix.vandermonde x).det = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h3 | h3 <;>
      simpa [h3] using h
  obtain ⟨i, j, heq, hne⟩ := Matrix.det_vandermonde_eq_zero_iff.mp h2
  exact fun hinj => hne (hinj heq)

lemma strictAnti_gap (c : Fin n → ℕ) (hc : StrictAnti c) :
    ∀ (d : ℕ) (i j : Fin n), (j : ℕ) = i + d → c j + d ≤ c i := by
  intro d
  induction d with
  | zero => intro i j h; have : j = i := Fin.ext (by omega); subst this; simp
  | succ d ih =>
    intro i j h
    have hk : (i : ℕ) + d < n := by omega
    have h1 := ih i ⟨i + d, hk⟩ rfl
    have h2 : c j < c ⟨i + d, hk⟩ := hc (by rw [Fin.lt_def]; simp; omega)
    omega

lemma stair_le (c : Fin n → ℕ) (hc : StrictAnti c) (j : Fin n) : stair n j ≤ c j := by
  have hj := j.isLt
  have hn : n - 1 < n := by omega
  have h : ((⟨n - 1, hn⟩ : Fin n) : ℕ) = j + (n - 1 - j) := by simp only; omega
  have := strictAnti_gap c hc (n - 1 - j) j ⟨n - 1, hn⟩ h
  simp only [stair]; omega

lemma le_bound (c : Fin n → ℕ) (hc : StrictAnti c) (N : ℕ) (hN : ∀ i, c i < N) (j : Fin n) :
    c j + j < N := by
  have hj := j.isLt
  have hn : 0 < n := by omega
  have := strictAnti_gap c hc j ⟨0, hn⟩ j (by simp)
  have := hN ⟨0, hn⟩
  omega

lemma sum_stair : ∑ j : Fin n, stair n j = n * (n - 1) / 2 := by
  unfold stair
  rw [Fin.sum_univ_eq_sum_range (fun j => n - 1 - j) n, Finset.sum_range_reflect (fun j => j) n,
    Finset.sum_range_id]

lemma expand (x y : Fin n → K) (t : K) (N : ℕ) :
    (Matrix.of fun i j : Fin n => ∑ c ∈ Finset.range N, (t * x i * y j) ^ c).det =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Finset.range N),
        t ^ (∑ i, r i) * (∏ i, x i ^ r i) * alt y r := by
  have h0 : (Matrix.of fun i j : Fin n => ∑ c ∈ Finset.range N, (t * x i * y j) ^ c) =
      fun i => ∑ c ∈ Finset.range N, (t ^ c * x i ^ c) • (fun j => y j ^ c) := by
    ext i j
    simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [h0]
  have h1 := (Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum_finset
    (fun (i : Fin n) (c : ℕ) => (t ^ c * x i ^ c) • (fun j => y j ^ c))
    (fun _ : Fin n => Finset.range N)
  change Matrix.detRowAlternating.toMultilinearMap _ = _
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  have h2 : (Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap
      (fun i => fun j => y j ^ r i) = alt y r := by
    unfold alt
    rw [← Matrix.det_transpose]; rfl
  rw [h2, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma sum_inj (N : ℕ) (F : (Fin n → ℕ) → K) (hF : ∀ r, ¬ Injective r → F r = 0) :
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Finset.range N), F r =
      ∑ c ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range N)).filter (fun c => StrictAnti c),
        ∑ σ : Equiv.Perm (Fin n), F (c ∘ σ) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun r => Injective r)
    (fun r _ h => by by_contra h'; exact h (hF r h')), ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨c, σ⟩ h
    simp only [mem_product, mem_filter, Fintype.mem_piFinset, mem_univ, and_true] at h ⊢
    exact ⟨fun i => h.1 _, h.2.injective.comp σ.injective⟩
  · rintro ⟨c, σ⟩ h ⟨c', σ'⟩ h' heq
    simp only [mem_product, mem_filter, Fintype.mem_piFinset, mem_univ, and_true] at h h'
    simp only at heq
    have hr : Set.range c = Set.range c' := by
      have := congrArg Set.range heq
      rwa [Set.range_comp, Set.range_comp, σ.surjective.range_eq, σ'.surjective.range_eq,
        Set.image_univ, Set.image_univ] at this
    have hm : ∀ d : Fin n → ℕ, StrictAnti d → StrictMono (d ∘ Fin.rev) :=
      fun d hd i j hij => hd (Fin.rev_lt_rev.mpr hij)
    have hcc : c ∘ Fin.rev = c' ∘ Fin.rev := by
      apply (StrictMono.range_inj (hm c h.2) (hm c' h'.2)).mp
      rw [Set.range_comp, Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ,
        Set.image_univ, hr]
    have hc : c = c' := by
      funext i
      have := congrFun hcc (Fin.rev i)
      simpa using this
    subst hc
    have hs : σ = σ' := by
      ext i
      have := congrFun heq i
      exact congrArg Fin.val (h.2.injective this)
    rw [hs]
  · intro r hr
    simp only [mem_filter, Fintype.mem_piFinset] at hr
    have hm : StrictMono (r ∘ Tuple.sort r) :=
      (Tuple.monotone_sort r).strictMono_of_injective (hr.2.comp (Tuple.sort r).injective)
    refine ⟨(r ∘ Tuple.sort r ∘ Fin.rev, (Tuple.sort r * Fin.revPerm)⁻¹), ?_, ?_⟩
    · simp only [mem_product, mem_filter, Fintype.mem_piFinset, mem_univ, and_true]
      refine ⟨fun i => hr.1 _, ?_⟩
      intro i j hij
      exact hm (Fin.rev_lt_rev.mpr hij)
    · ext i
      simp [Function.comp]
  · intros; rfl


lemma sum_box (m : ℕ) (H : (Fin n → ℕ) → K) :
    ∑ c ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (n + m))).filter
        (fun c => StrictAnti c), H c =
      ∑ ν ∈ box n m, H (fun j => ν j + stair n j) := by
  classical
  refine Finset.sum_nbij' (fun c j => c j - stair n j) (fun ν j => ν j + stair n j) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hc
    simp only [S_mo_341995.box, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · have := le_bound c hc.2 _ hc.1 j; have := j.isLt; simp only [stair]; omega
    · have h1 := strictAnti_gap c hc.2 (j - i) i j (by rw [Fin.le_def] at hij; omega)
      have h2 := stair_le c hc.2 j; simp only [stair] at h2
      rw [Fin.le_def] at hij
      simp only [stair]; omega
  · intro ν hν
    simp only [S_mo_341995.box, mem_filter, Fintype.mem_piFinset, mem_range] at hν
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · have := hν.1 j; simp only [stair]; omega
    · have := hν.2 hij.le
      rw [Fin.lt_def] at hij
      simp only [stair]; omega
  · intro c hc
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hc
    funext j
    have h2 := stair_le c hc.2 j; simp only [stair] at h2
    simp only [stair]; omega
  · intro ν _; funext j; simp
  · intro c hc
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hc
    congr 1
    funext j
    have h2 := stair_le c hc.2 j; simp only [stair] at h2
    simp only [stair]; omega

lemma key (x y : Fin n → K) (t : K) (m : ℕ) :
    (Matrix.of fun i j : Fin n => ∑ c ∈ Finset.range (n + m), (t * x i * y j) ^ c).det =
      ∑ ν ∈ box n m, t ^ (∑ j, ν j + n * (n - 1) / 2) *
        alt x (fun j => ν j + stair n j) * alt y (fun j => ν j + stair n j) := by
  rw [expand, sum_inj _ _ (fun r hr => by rw [alt_not_inj y r hr, mul_zero])]
  have step : ∀ c ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (n + m))).filter
      (fun c => StrictAnti c),
      ∑ σ : Equiv.Perm (Fin n), t ^ (∑ i, (c ∘ σ) i) * (∏ i, x i ^ (c ∘ σ) i) * alt y (c ∘ σ) =
        t ^ (∑ j, c j) * alt x c * alt y c := by
    intro c hc
    have hx : alt x c = ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, x i ^ c (σ i) := by
      unfold alt
      rw [← Matrix.det_transpose, Matrix.det_apply']
      rfl
    rw [hx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [alt_comp_perm]
    have : ∑ i, (c ∘ σ) i = ∑ i, c i := Equiv.sum_comp σ c
    rw [this]
    simp only [Function.comp]
    ring
  rw [Finset.sum_congr rfl step, sum_box m (fun c => t ^ (∑ j, c j) * alt x c * alt y c)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Finset.sum_add_distrib, sum_stair]

end OMA.Aux341995

theorem OMA.solution : type_of% @OMA.S_mo_341995.main := by
  intro K _ n m x y t
  open OMA.S_mo_341995 OMA.Aux341995 in
  rw [key]
  by_cases hx : alt x (stair n) = 0
  · have := alt_stair_zero x hx
    rw [hx]
    simp only [zero_mul, mul_zero]
    symm
    exact Finset.sum_eq_zero fun ν _ => by rw [alt_x_not_inj x _ this]; ring
  by_cases hy : alt y (stair n) = 0
  · have := alt_stair_zero y hy
    rw [hy]
    simp only [zero_mul, mul_zero]
    symm
    exact Finset.sum_eq_zero fun ν _ => by rw [alt_x_not_inj y _ this]; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold schur
  rw [pow_add]
  field_simp

