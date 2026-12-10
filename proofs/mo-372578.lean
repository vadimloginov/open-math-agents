import OMAStatements.S_mo_372578
import Mathlib

-- Problem: mo-372578
-- Upstream: https://mathoverflow.net/questions/372578
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_372578
open OMA.S_mo_372578
open Matrix LieAlgebra.SpecialLinear

theorem memSl {n : ℕ} {K : Type} [Field K] (M : Matrix (Fin n) (Fin n) K) (h : M.trace = 0) :
    M ∈ sl (Fin n) K :=
  LinearMap.mem_ker.mpr h

theorem pow_eq_zero_of_sq {n : ℕ} {K : Type} [Field K] (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) K) (h : M * M = 0) : M ^ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [pow_add, pow_two, h, mul_zero]

theorem span_top (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Submodule.span K (nilpotentCone n K) = ⊤ := by
  rw [eq_top_iff]
  rintro A -
  let z : Fin n := ⟨0, by omega⟩
  have hoff : ∀ (i j : Fin n) (h : i ≠ j) (r : K),
      LieAlgebra.SpecialLinear.single i j h r ∈ Submodule.span K (nilpotentCone n K) := by
    intro i j h r
    apply Submodule.subset_span
    show (LieAlgebra.SpecialLinear.single i j h r).val ^ n = 0
    rw [val_single]
    apply pow_eq_zero_of_sq hn
    exact Matrix.single_mul_single_of_ne (h := h.symm) ..
  have hdiag : ∀ (i : Fin n) (r : K),
      singleSubSingle i z r ∈ Submodule.span K (nilpotentCone n K) := by
    intro i r
    by_cases hi : i = z
    · subst hi
      have : singleSubSingle z z r = 0 := by
        apply Subtype.ext
        simp
      rw [this]
      exact Submodule.zero_mem _
    · let N : sl (Fin n) K :=
        ⟨Matrix.single i i r - Matrix.single z z r + Matrix.single i z r - Matrix.single z i r,
          memSl _ (by simp [Matrix.trace_single_eq_of_ne _ _ _ hi,
            Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hi)])⟩
      have hN : N ∈ Submodule.span K (nilpotentCone n K) := by
        apply Submodule.subset_span
        show N.val ^ n = 0
        apply pow_eq_zero_of_sq hn
        show (Matrix.single i i r - Matrix.single z z r + Matrix.single i z r -
            Matrix.single z i r) * (Matrix.single i i r - Matrix.single z z r +
            Matrix.single i z r - Matrix.single z i r) = 0
        have hi' : ¬ z = i := Ne.symm hi
        simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne, ne_eq, hi, hi', not_false_eq_true]
        abel
      have heq : singleSubSingle i z r = N - LieAlgebra.SpecialLinear.single i z hi r +
          LieAlgebra.SpecialLinear.single z i (Ne.symm hi) r := by
        apply Subtype.ext
        simp only [N, AddMemClass.coe_add, AddSubgroupClass.coe_sub, val_single,
          val_singleSubSingle]
        abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.sub_mem _ hN (hoff _ _ _ _)) (hoff _ _ _ _)
  have hA : A = ∑ i, ∑ j, (if h : i = j then singleSubSingle i z (A.val i i)
      else LieAlgebra.SpecialLinear.single i j h (A.val i j)) := by
    apply Subtype.ext
    have htr : A.val.trace = 0 := LinearMap.mem_ker.mp A.property
    have hinner : ∀ i, ((∑ j, (if h : i = j then singleSubSingle i z (A.val i i)
        else LieAlgebra.SpecialLinear.single i j h (A.val i j)) : sl (Fin n) K) :
          Matrix (Fin n) (Fin n) K) =
        (∑ j, Matrix.single i j (A.val i j)) - Matrix.single z z (A.val i i) := by
      intro i
      rw [AddSubmonoidClass.coe_finsetSum]
      have : ∀ j, (((if h : i = j then singleSubSingle i z (A.val i i)
          else LieAlgebra.SpecialLinear.single i j h (A.val i j)) : sl (Fin n) K) :
            Matrix (Fin n) (Fin n) K) =
          Matrix.single i j (A.val i j) - (if i = j then Matrix.single z z (A.val i i) else 0) := by
        intro j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hinner]
    rw [Finset.sum_sub_distrib, ← Matrix.matrix_eq_sum_single]
    have : ∑ i, Matrix.single z z (A.val i i) = Matrix.single z z (A.val.trace) := by
      rw [Matrix.trace]
      exact (map_sum (Matrix.singleLinearMap K z z) (fun i => A.val i i) Finset.univ).symm
    rw [this, htr]
    simp
  rw [hA]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  by_cases h : i = j
  · rw [dif_pos h]; exact hdiag _ _
  · rw [dif_neg h]; exact hoff _ _ _ _

theorem bracket_ext (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n)
    (Φ : sl (Fin n) K →ₗ[K] sl (Fin n) K)
    (h : ∀ A ∈ nilpotentCone n K, ∀ B ∈ nilpotentCone n K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆) :
    ∀ A B, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆ := by
  have hsp := span_top K n hn
  intro A B
  have hA : A ∈ Submodule.span K (nilpotentCone n K) := by rw [hsp]; trivial
  have hB : B ∈ Submodule.span K (nilpotentCone n K) := by rw [hsp]; trivial
  induction hA using Submodule.span_induction with
  | mem x hx =>
    induction hB using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y w _ _ h1 h2 => rw [lie_add, map_add, h1, h2, map_add, lie_add]
    | smul a y _ h1 => rw [lie_smul, map_smul, h1, map_smul, lie_smul]
  | zero => simp
  | add x w _ _ h1 h2 => rw [add_lie, map_add, h1, h2, map_add, add_lie]
  | smul a x _ h1 => rw [smul_lie, map_smul, h1, map_smul, smul_lie]

def extZ (K : Type) [Field K] (n k : ℕ) : (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun u j := if h : j.val < k then u ⟨j.val, h⟩ else 0
  map_add' u w := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem extZ_inj (K : Type) [Field K] (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (extZ K n k) := by
  intro u w h
  funext j
  have := congrFun h ⟨j.val, by omega⟩
  simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk, dif_pos j.isLt] at this
  exact this

def stdSub (K : Type) [Field K] (n : ℕ) (k : Fin (n + 1)) : Submodule K (Fin n → K) :=
  LinearMap.range (extZ K n k.val)

theorem stdSub_mono (K : Type) [Field K] (n : ℕ) : Monotone (stdSub K n) := by
  intro k k' hkk' x hx
  obtain ⟨u, rfl⟩ := hx
  refine ⟨fun j => if h : j.val < k.val then u ⟨j.val, h⟩ else 0, ?_⟩
  funext j
  have hkk : k.val ≤ k'.val := hkk'
  simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> first | rfl | omega

theorem stdSub_finrank (K : Type) [Field K] (n : ℕ) (k : Fin (n + 1)) :
    Module.finrank K (stdSub K n k) = k.val := by
  unfold stdSub
  rw [LinearMap.finrank_range_of_inj (extZ_inj K n k.val (by omega)), Module.finrank_fin_fun]

def flagOf (K : Type) [Field K] (n : ℕ) (L : (Fin n → K) →ₗ[K] (Fin n → K))
    (hL : Function.Injective L) : CompleteFlag n K where
  sub k := (stdSub K n k).map L
  mono := fun _ _ h => Submodule.map_mono (stdSub_mono K n h)
  finrank_eq k := by
    rw [← (Submodule.equivMapOfInjective L hL (stdSub K n k)).finrank_eq, stdSub_finrank]

def Lv (K : Type) [Field K] (n : ℕ) (z p : Fin n) (v : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun u := u z • v + (fun i => if i = p then 0 else u (Equiv.swap z p i))
  map_add' u w := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  map_smul' c u := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem Lv_inj (K : Type) [Field K] (n : ℕ) (z p : Fin n) (v : Fin n → K) (hp : v p ≠ 0) :
    Function.Injective (Lv K n z p v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hc : ∀ i, u z * v i + (if i = p then 0 else u (Equiv.swap z p i)) = 0 := by
    intro i
    have := congrFun hu i
    simpa [Lv] using this
  have hz : u z = 0 := by
    have := hc p
    simp at this
    exact this.resolve_right hp
  funext j
  by_cases hj : j = z
  · rw [hj, hz]; rfl
  · have hne : Equiv.swap z p j ≠ p := by
      intro h
      apply hj
      have := congrArg (Equiv.swap z p) h
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact this
    have := hc (Equiv.swap z p j)
    rw [if_neg hne, Equiv.swap_apply_self, hz, zero_mul, zero_add] at this
    exact this

theorem Lv_single (K : Type) [Field K] (n : ℕ) (z p : Fin n) (v : Fin n → K) :
    Lv K n z p v (Pi.single z 1) = v := by
  funext i
  simp only [Lv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, one_mul]
  split_ifs with h
  · simp
  · have : Equiv.swap z p i ≠ z := by
      intro h'
      apply h
      have := congrArg (Equiv.swap z p) h'
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact this
    simp [this]

theorem eigen_of_flags (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ F : CompleteFlag n K, StabilizesFlag A F) (v : Fin n → K) (hv : v ≠ 0) :
    ∃ c : K, A *ᵥ v = c • v := by
  obtain ⟨p, hp'⟩ := Function.ne_iff.mp hv
  have hp : v p ≠ 0 := hp'
  have hn : 1 ≤ n := by have := p.isLt; omega
  let z : Fin n := ⟨0, by omega⟩
  let F := flagOf K n (Lv K n z p v) (Lv_inj K n z p v hp)
  have h1 : ∀ w ∈ F.sub ⟨1, by omega⟩, ∃ c : K, w = c • v := by
    intro w hw
    obtain ⟨y, ⟨u, rfl⟩, rfl⟩ := hw
    refine ⟨u ⟨0, Nat.one_pos⟩, ?_⟩
    have : extZ K n 1 u = u ⟨0, Nat.one_pos⟩ • Pi.single z 1 := by
      funext j
      simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j.val < 1
      · have : j = z := Fin.ext (by simp [z]; omega)
        subst this
        simp only [dif_pos hj, Pi.single_eq_same, mul_one]
        rfl
      · have : j ≠ z := fun h => hj (by rw [h]; simp [z])
        simp [hj, this]
    rw [this, map_smul, Lv_single]
  have hvmem : v ∈ F.sub ⟨1, by omega⟩ := by
    refine ⟨Pi.single z 1, ⟨fun _ => 1, ?_⟩, Lv_single K n z p v⟩
    funext j
    simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : j.val < 1
    · have : j = z := Fin.ext (by simp [z]; omega)
      subst this
      simp [hj]
    · have : j ≠ z := fun h => hj (by rw [h]; simp [z])
      simp [hj, this]
  exact h1 _ (hA F ⟨1, by omega⟩ v hvmem)

theorem scalar_of_flags (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ F : CompleteFlag n K, StabilizesFlag A F) :
    ∃ c : K, A = c • (1 : Matrix (Fin n) (Fin n) K) := by
  have key : ∀ v, ¬ LinearIndependent K ![v, Matrix.toLin' A v] := by
    intro v hli
    by_cases hv : v = 0
    · have := hli.ne_zero 0
      simp [hv] at this
    · obtain ⟨c, hc⟩ := eigen_of_flags K n A hA v hv
      rw [LinearIndependent.pair_iff' hv] at hli
      exact hli c (by simp [hc])
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent key
  refine ⟨a, ?_⟩
  have := congrArg LinearMap.toMatrix' ha
  rw [LinearMap.toMatrix'_toLin', map_smul] at this
  rw [this]
  congr 1
  exact LinearMap.toMatrix'_id

theorem sec_ext {X U : Type} {r : ℕ} {K : Type} [Field K] {E : VectorBundleCocycle X U r K}
    (a b : End0Section E) (h : ∀ i x, a.sec i x = b.sec i x) : a = b := by
  cases a; cases b
  congr 1
  funext i x
  exact h i x

end OMA.Aux_mo_372578

open OMA.S_mo_372578 OMA.Aux_mo_372578 Matrix LieAlgebra.SpecialLinear in
theorem OMA.solution : type_of% @OMA.S_mo_372578.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro K _ n hn
    refine ⟨span_top K n hn, fun Φ hΦ => ?_⟩
    have hb := bracket_ext K n hn Φ.toLinearMap hΦ
    exact ⟨{ Φ with map_lie' := fun {x y} => hb x y }, fun A => rfl⟩
  · intro K _ n A
    constructor
    · exact scalar_of_flags K n A
    · rintro ⟨c, rfl⟩ F k v hv
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Submodule.smul_mem _ _ hv
  · intro K _ n hn A hA
    obtain ⟨c, hc⟩ := scalar_of_flags K n A.val hA
    have htr : A.val.trace = 0 := LinearMap.mem_ker.mp A.property
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hn
    apply Subtype.ext
    rw [hc, hc0, zero_smul]
    rfl
  · refine ⟨⟨1, memSl _ (by rw [Matrix.trace_one, Fintype.card_fin]; decide)⟩, ?_, ?_⟩
    · intro h
      have := congrArg Subtype.val h
      exact one_ne_zero this
    · intro F k v hv
      show (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v ∈ F.sub k
      rw [Matrix.one_mulVec]
      exact hv
  · intro X U K _ r hr E E' Φ hconj hnil
    have hb : ∀ i x A B, Φ i x ⁅A, B⁆ = ⁅Φ i x A, Φ i x B⁆ :=
      fun i x => bracket_ext K r hr (Φ i x).toLinearMap (hnil i x)
    have hcompat : ∀ (s : End0Section E) i j x,
        (Φ i x (s.sec i x)).val = (E'.g i j x).val * (Φ j x (s.sec j x)).val *
          (E'.g i j x)⁻¹.val := by
      intro s i j x
      have h1 : s.sec i x = conjSl (E.g i j x) (s.sec j x) := Subtype.ext (s.compat i j x)
      rw [h1]
      exact hconj i j x _
    have hcompat' : ∀ (t : End0Section E') i j x,
        ((Φ i x).symm (t.sec i x)).val = (E.g i j x).val * ((Φ j x).symm (t.sec j x)).val *
          (E.g i j x)⁻¹.val := by
      intro t i j x
      have h1 : Φ i x (conjSl (E.g i j x) ((Φ j x).symm (t.sec j x))) = t.sec i x := by
        apply Subtype.ext
        rw [hconj i j x, LinearEquiv.apply_symm_apply]
        exact (t.compat i j x).symm
      rw [← h1, LinearEquiv.symm_apply_apply]
      rfl
    let Ψ : End0Section E ≃ₗ⁅K⁆ End0Section E' :=
      { toFun := fun s => ⟨fun i x => Φ i x (s.sec i x), hcompat s⟩
        map_add' := fun s t => sec_ext _ _ fun i x => (Φ i x).map_add _ _
        map_smul' := fun c s => sec_ext _ _ fun i x => (Φ i x).map_smul _ _
        map_lie' := fun {s t} => sec_ext _ _ fun i x => hb i x _ _
        invFun := fun t => ⟨fun i x => (Φ i x).symm (t.sec i x), hcompat' t⟩
        left_inv := fun s => sec_ext _ _ fun i x => (Φ i x).symm_apply_apply _
        right_inv := fun t => sec_ext _ _ fun i x => (Φ i x).apply_symm_apply _ }
    exact ⟨Ψ, fun s i x => rfl⟩
  · intro K _ n g
    have hinv : (g⁻¹).val * g.val = 1 := Units.inv_mul g
    have hinv' : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    have hmul : ∀ X Y : Matrix (Fin n) (Fin n) K,
        (g.val * X * (g⁻¹).val) * (g.val * Y * (g⁻¹).val) = g.val * (X * Y) * (g⁻¹).val := by
      intro X Y
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g⁻¹).val g.val, hinv, Matrix.one_mul]
    let Ad : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
      { toFun := fun A => conjSl g A
        map_add' := fun A B => Subtype.ext (by
          show g.val * (A.val + B.val) * (g⁻¹).val = _
          rw [Matrix.mul_add, Matrix.add_mul]; rfl)
        map_smul' := fun c A => Subtype.ext (by
          show g.val * (c • A.val) * (g⁻¹).val = _
          rw [Matrix.mul_smul, Matrix.smul_mul]; rfl)
        map_lie' := fun {A B} => Subtype.ext (by
          show g.val * (A.val * B.val - B.val * A.val) * (g⁻¹).val =
            (g.val * A.val * (g⁻¹).val) * (g.val * B.val * (g⁻¹).val) -
            (g.val * B.val * (g⁻¹).val) * (g.val * A.val * (g⁻¹).val)
          rw [hmul, hmul, Matrix.mul_sub, Matrix.sub_mul])
        invFun := fun A => conjSl g⁻¹ A
        left_inv := fun A => Subtype.ext (by
          show (g⁻¹).val * (g.val * A.val * (g⁻¹).val) * (g⁻¹)⁻¹.val = A.val
          rw [inv_inv]
          simp only [Matrix.mul_assoc]
          rw [hinv, Matrix.mul_one, ← Matrix.mul_assoc, hinv, Matrix.one_mul])
        right_inv := fun A => Subtype.ext (by
          show g.val * ((g⁻¹).val * A.val * (g⁻¹)⁻¹.val) * (g⁻¹).val = A.val
          rw [inv_inv]
          simp only [Matrix.mul_assoc]
          rw [hinv', Matrix.mul_one, ← Matrix.mul_assoc, hinv', Matrix.one_mul]) }
    refine ⟨Ad, fun A => rfl, fun A hA => ?_⟩
    show (g.val * A.val * (g⁻¹).val) ^ n = 0
    rw [Units.conj_pow g A.val n]
    have : A.val ^ n = 0 := hA
    rw [this, Matrix.mul_zero, Matrix.zero_mul]
  · intro K _ n
    have hmem : ∀ A : sl (Fin n) K, -(A.val)ᵀ ∈ sl (Fin n) K := fun A =>
      memSl _ (by
        have htrA : A.val.trace = 0 := LinearMap.mem_ker.mp A.property
        rw [Matrix.trace_neg, Matrix.trace_transpose, htrA, neg_zero])
    let τ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
      { toFun := fun A => ⟨-(A.val)ᵀ, hmem A⟩
        map_add' := fun A B => Subtype.ext (by
          show -(A.val + B.val)ᵀ = -(A.val)ᵀ + -(B.val)ᵀ
          rw [Matrix.transpose_add, neg_add])
        map_smul' := fun c A => Subtype.ext (by
          show -(c • A.val)ᵀ = c • -(A.val)ᵀ
          rw [Matrix.transpose_smul, smul_neg])
        map_lie' := fun {A B} => Subtype.ext (by
          show -(A.val * B.val - B.val * A.val)ᵀ =
            (-(A.val)ᵀ) * (-(B.val)ᵀ) - (-(B.val)ᵀ) * (-(A.val)ᵀ)
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [neg_mul_neg]
          abel)
        invFun := fun A => ⟨-(A.val)ᵀ, hmem A⟩
        left_inv := fun A => Subtype.ext (by
          show -(-(A.val)ᵀ)ᵀ = A.val
          rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg])
        right_inv := fun A => Subtype.ext (by
          show -(-(A.val)ᵀ)ᵀ = A.val
          rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]) }
    refine ⟨τ, fun A => rfl, fun A hA => ?_, fun A F hA k w hw v hv => ?_⟩
    · show (-(A.val)ᵀ) ^ n = 0
      have : A.val ^ n = 0 := hA
      rw [neg_pow, ← Matrix.transpose_pow, this, Matrix.transpose_zero, mul_zero]
    · show dotProduct ((-(A.val)ᵀ) *ᵥ w) v = 0
      rw [Matrix.neg_mulVec, Matrix.mulVec_transpose, neg_dotProduct, ← Matrix.dotProduct_mulVec,
        hw _ (hA k v hv), neg_zero]
  · rintro ⟨g, hg⟩
    let D : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -2]
    have hD : D ∈ sl (Fin 3) ℚ := memSl _ (by simp [D, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num)
    have h := congrArg Matrix.det (hg ⟨D, hD⟩)
    have hdet : g.val.det * (g⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    have hDd : D.det = -2 := by
      simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.det_neg, Matrix.det_transpose, Matrix.det_mul, Fintype.card_fin] at h
    rw [hDd] at h
    nlinarith [h, hdet]
