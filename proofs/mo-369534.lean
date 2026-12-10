import OMAStatements.S_mo_369534
import Mathlib

-- Problem: mo-369534
-- Upstream: https://mathoverflow.net/questions/369534
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_369534
open OMA.S_mo_369534
open scoped TensorProduct nonZeroDivisors
open Polynomial

section Modules
variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M]

theorem shr_ext {x y : ShriekModule A B M} (h : ∀ b, x.toLinearMap b = y.toLinearMap b) :
    x = y := by
  cases x; cases y
  congr
  exact LinearMap.ext h

noncomputable def shrEquiv : ShriekModule A B M ≃ₗ[A] (B →ₗ[A] M) where
  toFun := ShriekModule.toLinearMap
  invFun := ShriekModule.mk
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl
  map_smul' a x := by
    ext b
    change x.toLinearMap (algebraMap A B a * b) = a • x.toLinearMap b
    rw [← Algebra.smul_def, map_smul]

theorem adj (N : Type) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    Nonempty ((N →ₗ[B] ShriekModule A B M) ≃ₗ[A] (N →ₗ[A] M)) := by
  let f : (N →ₗ[B] ShriekModule A B M) →ₗ[A] (N →ₗ[A] M) :=
    { toFun := fun g =>
        { toFun := fun n => (g n).toLinearMap 1
          map_add' := by intros; rw [map_add]; rfl
          map_smul' := by
            intro a n
            rw [← IsScalarTower.algebraMap_smul B a n, map_smul]
            change (g n).toLinearMap (algebraMap A B a * 1) = a • (g n).toLinearMap 1
            rw [← Algebra.smul_def, map_smul] }
      map_add' := by intros; rfl
      map_smul' := by
        intro a g
        ext n
        change (g n).toLinearMap (algebraMap A B a * 1) = a • (g n).toLinearMap 1
        rw [← Algebra.smul_def, map_smul] }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro g h e
    ext n
    apply shr_ext
    intro b
    have he := DFunLike.congr_fun e (b • n)
    change (g (b • n)).toLinearMap 1 = (h (b • n)).toLinearMap 1 at he
    rw [map_smul, map_smul] at he
    change (g n).toLinearMap (b * 1) = (h n).toLinearMap (b * 1) at he
    simpa only [mul_one] using he
  · intro g
    let h : N →ₗ[B] ShriekModule A B M :=
      { toFun := fun n =>
          ⟨{ toFun := fun b => g (b • n)
             map_add' := by intros; rw [add_smul, map_add]
             map_smul' := by intro a b; rw [smul_assoc, map_smul]; rfl }⟩
        map_add' := by intro x y; apply shr_ext; intro b; change g (b • (x + y)) = _; rw [smul_add, map_add]; rfl
        map_smul' := by
          intro b n
          apply shr_ext
          intro c
          change g (c • (b • n)) = g ((b * c) • n)
          rw [← mul_smul, mul_comm] }
    refine ⟨h, LinearMap.ext fun n => ?_⟩
    change g (1 • n) = g n
    rw [one_smul]

theorem proj [Module.Finite A M] [Module.Projective A M] :
    Function.Bijective (shriekProjMap A B M) := by
  let e := TensorProduct.congr (shrEquiv (A := A) (B := B) (M := A)) (LinearEquiv.refl A M)
  let d := shrEquiv (A := A) (B := B) (M := M)
  have he : d.toLinearMap.comp ((shriekProjMap A B M).restrictScalars A) =
      (dualTensorHom A B M).comp e.toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  have hb := (dualTensorHom_bijective_of_finite_projective_right (R := A) (M := B) (N := M)).comp e.bijective
  have hc : Function.Bijective (d ∘ shriekProjMap A B M) := by
    change Function.Bijective (d.toLinearMap.comp ((shriekProjMap A B M).restrictScalars A))
    rw [he]
    exact hb
  exact ⟨fun x y h => hc.1 (congrArg d h), fun y => by
    obtain ⟨x, hx⟩ := hc.2 (d y)
    exact ⟨x, d.injective hx⟩⟩
end Modules
end OMA.Aux_mo_369534

namespace OMA.Aux_mo_369534
open OMA.S_mo_369534
open scoped nonZeroDivisors
section Trace
variable (A B K L : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A B]
    [Algebra K L] [Algebra A L] [IsFractionRing A K] [IsFractionRing B L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.Free A B] [Module.Finite A B]

theorem traceDuality :
    Nonempty (codifferent A B K L ≃ₗ[B] ShriekModule A B A) ∧
      (codifferent A B K L = Submodule.span B {(1 : L)} →
        Nonempty (ShriekModule A B A ≃ₗ[B] B)) := by
  classical
  have hi := IsFractionRing.injective A K
  let get (x : codifferent A B K L) (b : B) : A :=
    Classical.choose (x.property b)
  have hg (x : codifferent A B K L) (b : B) :
      algebraMap A K (get x b) = Algebra.trace K L ((x : L) * algebraMap B L b) :=
    Classical.choose_spec (x.property b)
  let f : codifferent A B K L →ₗ[B] ShriekModule A B A :=
    { toFun := fun x => ⟨{
        toFun := get x
        map_add' := by
          intro b c
          apply hi
          simp only [(algebraMap A K).map_add, hg, (algebraMap B L).map_add, mul_add, map_add]
        map_smul' := by
          intro a b
          apply hi
          simp only [RingHom.id_apply, smul_eq_mul, (algebraMap A K).map_mul, hg,
            Algebra.smul_def, (algebraMap B L).map_mul]
          rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L]
          rw [← mul_assoc, mul_comm (x : L), mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul] }⟩
      map_add' := by
        intro x y
        apply shr_ext
        intro b
        change get (x + y) b = get x b + get y b
        apply hi
        rw [map_add, hg, hg, hg]
        change Algebra.trace K L (((x : L) + (y : L)) * algebraMap B L b) = _
        rw [add_mul, map_add]
      map_smul' := by
        intro b x
        apply shr_ext
        intro c
        change get (b • x) c = get x (b * c)
        apply hi
        simp only [hg, (algebraMap B L).map_mul]
        change Algebra.trace K L ((b • (x : L)) * algebraMap B L c) = _
        rw [Algebra.smul_def, mul_comm (algebraMap B L b), mul_assoc] }
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr (by
    intro x y h
    apply hi
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply A K L,
        IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A B L, h])
  let b := Module.Free.chooseBasis A B
  let c := b.localizationLocalization K (A⁰) L
  have hc (i) : c i = algebraMap B L (b i) := Module.Basis.localizationLocalization_apply _ _ _ _ _
  have ht (x : L) (i) :
      c.traceDual.repr x i = Algebra.trace K L (x * algebraMap B L (b i)) := by
    rw [Module.Basis.traceDual_repr_apply, hc]
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply c.traceDual.repr.injective
      ext i
      rw [ht, ht, ← hg, ← hg]
      exact congrArg (fun z : ShriekModule A B A => algebraMap A K (z.toLinearMap (b i))) h
    · intro y
      let x : L := ∑ i, (algebraMap A K (y.toLinearMap (b i))) • c.traceDual i
      have hx (i) : Algebra.trace K L (x * algebraMap B L (b i)) = algebraMap A K (y.toLinearMap (b i)) := by
        rw [← ht, show x = ∑ j, (algebraMap A K (y.toLinearMap (b j))) • c.traceDual j from rfl]
        exact congrFun (c.traceDual.repr_sum_self (fun j => algebraMap A K (y.toLinearMap (b j)))) i
      have hall (z : B) : Algebra.trace K L (x * algebraMap B L z) = algebraMap A K (y.toLinearMap z) := by
        let t : B →ₗ[A] K :=
          ((Algebra.trace K L).restrictScalars A).comp
            (((LinearMap.mul K L x).restrictScalars A).comp (IsScalarTower.toAlgHom A B L).toLinearMap)
        have he : t = (Algebra.linearMap A K).comp y.toLinearMap := by
          apply b.ext
          exact hx
        exact DFunLike.congr_fun he z
      let w : codifferent A B K L := ⟨x, fun z => ⟨y.toLinearMap z, (hall z).symm⟩⟩
      refine ⟨w, shr_ext fun z => hi ?_⟩
      change algebraMap A K (get w z) = _
      rw [hg]
      exact hall z
  let e := LinearEquiv.ofBijective f hf
  refine ⟨⟨e⟩, fun h => ?_⟩
  let j : B →ₗ[B] codifferent A B K L :=
    { toFun := fun b => ⟨algebraMap B L b, by
        rw [h]
        exact Submodule.mem_span_singleton.mpr ⟨b, by simp [Algebra.smul_def]⟩⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; simp [Algebra.smul_def] }
  have hj : Function.Bijective j := by
    constructor
    · intro x y e
      exact IsFractionRing.injective B L (congrArg Subtype.val e)
    · intro x
      have hx : (x : L) ∈ Submodule.span B {(1 : L)} := h ▸ x.property
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx
      refine ⟨b, ?_⟩
      apply Subtype.ext
      change algebraMap B L b = (x : L)
      simpa [Algebra.smul_def] using hb
  exact ⟨e.symm.trans (LinearEquiv.ofBijective j hj).symm⟩
end Trace
end OMA.Aux_mo_369534

namespace OMA.Aux_mo_369534
open OMA.S_mo_369534 Polynomial
section Polys
variable {k : Type} [Field k] {n : ℕ}

theorem slice_coeff (i : Fin n) (p : Polynomial k) (m : ℕ) :
    (polySlice k n i p).coeff m = p.coeff (m * n + i.val) := by
  change (∑ q ∈ Finset.range (p.natDegree + 1), C (p.coeff (q * n + i.val)) * X ^ q).coeff m = _
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro q _ hq
      simp [Polynomial.coeff_X_pow, Ne.symm hq]
    · intro h
      exact (h (Finset.mem_range.mpr hm)).elim
  · rw [Finset.sum_eq_zero]
    · symm
      apply coeff_eq_zero_of_natDegree_lt
      have h := Nat.le_mul_of_pos_right m (Fin.pos i)
      omega
    · intro q hq
      have h : m ≠ q := by have := Finset.mem_range.mp hq; omega
      simp [Polynomial.coeff_X_pow, h]

theorem rem_index (i : Fin n) (m : ℕ) : (m * n + i.val) % n = i.val := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

theorem slice_expand (i j : Fin n) (a : Polynomial k) :
    polySlice k n i (expand k n a * X ^ j.val) = if i = j then a else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    ext m
    rw [slice_coeff, coeff_mul_X_pow, coeff_expand_mul (Fin.pos i)]
  · rw [if_neg h]
    ext m
    rw [slice_coeff, coeff_mul_X_pow', coeff_zero]
    split_ifs with hle <;> try rfl
    rw [coeff_expand (Fin.pos i), if_neg]
    intro hd
    have he : m * n + i.val - j.val + j.val = m * n + i.val := Nat.sub_add_cancel hle
    obtain ⟨q, hq⟩ := hd
    rw [hq] at he
    have e := congrArg (fun x : ℕ => x % n) he
    rw [Nat.mul_comm n q, rem_index j q, rem_index i m] at e
    exact h (Fin.ext e.symm)

theorem decomp (hn : 0 < n) (p : Polynomial k) :
    p = ∑ i : Fin n, expand k n (polySlice k n i p) * X ^ i.val := by
  classical
  ext m
  rw [finsetSum_coeff]
  let j : Fin n := ⟨m % n, Nat.mod_lt _ hn⟩
  have hj : m = m / n * n + j.val := by
    dsimp [j]
    rw [Nat.mul_comm (m / n)]
    exact (Nat.div_add_mod m n).symm
  rw [Finset.sum_eq_single j]
  · conv_rhs => rw [hj, coeff_mul_X_pow, coeff_expand_mul hn, slice_coeff, ← hj]
  · intro i _ hi
    rw [coeff_mul_X_pow']
    split_ifs with hle <;> try rfl
    rw [coeff_expand hn, if_neg]
    intro hd
    obtain ⟨q, hq⟩ := hd
    have he : q * n + i.val = m := by
      rw [Nat.mul_comm, ← hq, Nat.sub_add_cancel hle]
    apply hi
    apply Fin.ext
    have e := congrArg (fun x : ℕ => x % n) he
    rwa [rem_index i q] at e
  · simp

theorem slice_sum (i : Fin n) (a : Fin n → Polynomial k) :
    polySlice k n i (∑ j : Fin n, expand k n (a j) * X ^ j.val) = a i := by
  classical
  rw [map_sum]
  simp [slice_expand]

theorem slice_linear (i : Fin n) (a p : Polynomial k) :
    polySlice k n i (expand k n a * p) = a * polySlice k n i p := by
  conv_lhs => rw [decomp (Fin.pos i) p]
  rw [Finset.mul_sum, map_sum]
  simp_rw [← mul_assoc, ← map_mul, slice_expand]
  classical
  simp

theorem shift_slice (i : Fin n) (p : Polynomial k) :
    polySlice k n i (p * X ^ i.val) = polySlice k n ⟨0, Fin.pos i⟩ p := by
  ext m
  simp only [slice_coeff, coeff_mul_X_pow, add_zero]

theorem last_shift (hn : 0 < n) (i : Fin n) (p : Polynomial k) :
    polySlice k n ⟨n-1, by omega⟩ (p * X ^ (n-1-i.val)) = polySlice k n i p := by
  ext m
  simp only [slice_coeff]
  have he : m * n + (n - 1) = (m * n + i.val) + (n - 1 - i.val) := by
    have := i.isLt
    omega
  rw [he, coeff_mul_X_pow]
end Polys
end OMA.Aux_mo_369534

namespace OMA.Aux_mo_369534
open OMA.S_mo_369534 Polynomial
section Polys
variable {k : Type} [Field k] {n : ℕ}

theorem power_trace (hn : 0 < n) (p : Polynomial k) :
    powerTrace k n p = (n : k) • polySlice k n ⟨0, hn⟩ p := by
  unfold powerTrace
  simp_rw [shift_slice]
  change (∑ _ : Fin n, polySlice k n ⟨0, hn⟩ p) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul k n _).symm

theorem trace_shift (hn : 0 < n) (p : Polynomial k) :
    polySlice k n ⟨0, hn⟩ (X * p) = X * polySlice k n ⟨n-1, by omega⟩ p := by
  ext m
  cases m with
  | zero => simp [slice_coeff]
  | succ m =>
    simp only [slice_coeff, coeff_X_mul, add_zero]
    have he : (m + 1) * n = (m * n + (n-1)) + 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [he, coeff_X_mul]

theorem last_shift' (hn : 0 < n) (i : Fin n) (p : Polynomial k) :
    polySlice k n ⟨n-1, by omega⟩ (p * X ^ i.val) =
      polySlice k n ⟨n-1-i.val, by have := i.isLt; omega⟩ p := by
  let j : Fin n := ⟨n-1-i.val, by have := i.isLt; omega⟩
  have he : n-1-j.val = i.val := by dsimp [j]; have := i.isLt; omega
  simpa only [he] using last_shift hn j p

theorem gen_shriek (hn : 0 < n) (φ : Polynomial k →ₗ[k] Polynomial k)
    (hφ : ∀ a p : Polynomial k, φ (expand k n a * p) = a * φ p) :
    ∃! g : Polynomial k, ∀ p : Polynomial k,
       φ p = polySlice k n ⟨n-1, by omega⟩ (g * p) := by
  classical
  let a (i : Fin n) := φ (X ^ (n-1-i.val))
  let g := ∑ i : Fin n, expand k n (a i) * X ^ i.val
  have hg (i : Fin n) : polySlice k n i g = a i := slice_sum i a
  have hb (i : Fin n) : φ (X ^ i.val) =
      polySlice k n ⟨n-1, by omega⟩ (g * X ^ i.val) := by
    rw [last_shift' hn, hg]
    dsimp [a]
    congr 2
    have := i.isLt
    omega
  refine ⟨g, ?_, ?_⟩
  · intro p
    conv_lhs => rw [decomp hn p]
    conv_rhs => rw [decomp hn p]
    rw [Finset.mul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hφ, hb]
    have he : g * (expand k n (polySlice k n i p) * X ^ i.val) =
        expand k n (polySlice k n i p) * (g * X ^ i.val) := by ring
    rw [he, slice_linear]
  · intro g' hg'
    have hs (i : Fin n) : polySlice k n i g' = a i := by
      rw [← last_shift hn i]
      exact (hg' (X ^ (n-1-i.val))).symm
    calc
      g' = ∑ i : Fin n, expand k n (polySlice k n i g') * X ^ i.val := decomp hn g'
      _ = g := by simp only [hs, g]

theorem divisor (hn : 0 < n) (d : ℕ) (g : Polynomial k) :
    (∀ p : Polynomial k, X ^ d ∣ polySlice k n ⟨n-1, by omega⟩ (g * p)) ↔
      X ^ (n*d) ∣ g := by
  constructor
  · intro h
    rw [X_pow_dvd_iff]
    intro m hm
    let i : Fin n := ⟨m % n, Nat.mod_lt _ hn⟩
    have hs := h (X ^ (n-1-i.val))
    rw [last_shift hn i, X_pow_dvd_iff] at hs
    have hq : m / n < d := (Nat.div_lt_iff_lt_mul hn).2 (by simpa only [Nat.mul_comm d n] using hm)
    specialize hs (m/n) hq
    rw [slice_coeff] at hs
    have he : m / n * n + i.val = m := by
      dsimp [i]
      rw [Nat.mul_comm (m/n)]
      exact Nat.div_add_mod _ _
    rwa [he] at hs
  · intro h p
    obtain ⟨q, rfl⟩ := h
    rw [X_pow_dvd_iff]
    intro m hm
    rw [slice_coeff, mul_assoc, coeff_X_pow_mul', if_neg]
    intro he
    have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hm)
    have hh : (m+1)*n = m*n+n := by rw [Nat.add_mul, one_mul]
    rw [hh, Nat.mul_comm d n] at hle
    exact (by omega : False)

theorem one_slice (hn : 0 < n) (he : n = 1) (p : Polynomial k) :
    polySlice k n ⟨n-1, by omega⟩ p = p := by
  subst n
  ext m
  simp [slice_coeff]

theorem ram_slice (hn : 0 < n) (h : 2 ≤ n) :
    polySlice k n ⟨n-1, by omega⟩ (1 : Polynomial k) = 0 ∧
    polySlice k n ⟨n-1, by omega⟩ ((X : Polynomial k) ^ (n-1)) = 1 := by
  constructor
  · ext m
    rw [slice_coeff, coeff_one, coeff_zero, if_neg]
    change m * n + (n-1) ≠ 0
    omega
  · ext m
    rw [slice_coeff, coeff_X_pow, coeff_one]
    by_cases hm : m = 0
    · simp [hm]
    · have hp : 0 < m*n := Nat.mul_pos (Nat.pos_of_ne_zero hm) hn
      rw [if_neg (by change m*n+(n-1) ≠ n-1; omega), if_neg hm]

end Polys
end OMA.Aux_mo_369534

open OMA.Aux_mo_369534 OMA.S_mo_369534 in
theorem OMA.solution : type_of% @OMA.S_mo_369534.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact adj _
  · intros
    exact proj
  · intros
    exact traceDuality _ _ _ _
  · intro k _ n hn _
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact decomp hn
    · exact slice_linear
    · intro p
      exact ⟨power_trace hn p, (power_trace hn _).trans (congrArg _ (trace_shift hn p))⟩
    · exact gen_shriek hn
    · exact divisor hn
    · intro h p
      exact one_slice hn h p
    · exact ram_slice hn
