import OMAStatements.S_mo_417953
import Mathlib
-- ID: mo-417953
-- UTC: 2026-12-25T11:11:39Z
-- SHA: facbe56ae02ec930ed5d8d69bca31876a8567c16
-- Model: GPT-6

open OMA.S_mo_417953 Module
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_417953.main := by
  classical
  intro m n Y P p distinct lim
  let X : ℕ → (Fin m → (Matrix (Fin n) (Fin n) ℂ)) := fun k i => (P k : (Matrix (Fin n) (Fin n) ℂ)) * Matrix.diagonal (p k i) * (↑(P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ))
  -- Lift a basis of the limiting image, then use openness of independence.
  have semicont (E F : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (g : ℕ → E →ₗ[ℂ] F) (f : E →ₗ[ℂ] F)
      (h : ∀ x, Filter.Tendsto (fun k => g k x) Filter.atTop (nhds (f x))) :
      ∃ k, finrank ℂ (LinearMap.ker (g k)) ≤ finrank ℂ (LinearMap.ker f) := by
    let B := finBasis ℂ (LinearMap.range f)
    have he (i) : ∃ v, f v = (B i).val := (B i).property
    choose v hv using he
    have hi : LinearIndependent ℂ (fun i => f (v i)) := by
      simp_rw [hv]
      exact B.linearIndependent.map' _ (Submodule.ker_subtype _)
    have ht : Filter.Tendsto (fun k i => g k (v i)) Filter.atTop
        (nhds (fun i => f (v i))) := tendsto_pi_nhds.mpr fun i => h (v i)
    obtain ⟨k,hk⟩ := (ht.eventually hi.eventually).exists
    have hh : LinearIndependent ℂ (fun i => (g k).rangeRestrict (v i)) :=
      LinearIndependent.of_comp (LinearMap.range (g k)).subtype hk
    have hr := hh.fintype_card_le_finrank
    rw [Fintype.card_fin] at hr
    have hy := f.finrank_range_add_finrank_ker
    have hx := (g k).finrank_range_add_finrank_ker
    exact ⟨k, by omega⟩
  have ht (v : (Fin m → (Matrix (Fin n) (Fin n) ℂ))) : Filter.Tendsto (fun k => lin (X k) v) Filter.atTop
      (nhds (lin Y v)) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have hc (i : Fin m) : Filter.Tendsto (fun _ : ℕ => v i) Filter.atTop (nhds (v i)) :=
      tendsto_const_nhds
    exact (((hc a).mul (lim b)).sub ((lim b).mul (hc a))).add
      (((lim a).mul (hc b)).sub ((hc b).mul (lim a)))
  obtain ⟨k,hk⟩ := semicont (Fin m → (Matrix (Fin n) (Fin n) ℂ)) (Fin m → (Fin m → (Matrix (Fin n) (Fin n) ℂ))) (fun k => lin (X k)) (lin Y) ht
  refine le_trans ?_ hk
  let C : (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun A => (P k : (Matrix (Fin n) (Fin n) ℂ)) * A * (↑(P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ))
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have cm (A B : (Matrix (Fin n) (Fin n) ℂ)) : C A * C B = C (A * B) := by
    simp only [C, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, Units.inv_mul_cancel_left]
  have ci : Function.Injective C := by
    intro A B h
    have hh := congrArg (fun Z : (Matrix (Fin n) (Fin n) ℂ) => (↑(P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)) * Z * (P k : (Matrix (Fin n) (Fin n) ℂ))) h
    simpa only [C, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using hh
  -- Vary the eigenvalues and the conjugating matrix simultaneously.
  let D := fun i => Matrix.diagonal (p k i)
  let T : ((Fin m → Fin n → ℂ) × (Matrix (Fin n) (Fin n) ℂ)) →ₗ[ℂ] (Fin m → (Matrix (Fin n) (Fin n) ℂ)) :=
    { toFun := fun w i => C (Matrix.diagonal (w.1 i) + (w.2 * D i - D i * w.2))
      map_add' := by
        intro a b
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_def, ← Matrix.diagonal_add,
          add_mul, mul_add, map_add, map_sub]
        abel
      map_smul' := by
        intro c a
        funext i
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.diagonal_smul,
          Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add, map_smul, RingHom.id_apply] }
  have tk (w : ((Fin m → Fin n → ℂ) × (Matrix (Fin n) (Fin n) ℂ))) : T w ∈ LinearMap.ker (lin (X k)) := by
    rw [LinearMap.mem_ker]
    funext i j
    let A := fun i => Matrix.diagonal (w.1 i) + (w.2 * D i - D i * w.2)
    change C (A i) * C (D j) - C (D j) * C (A i) +
      (C (D i) * C (A j) - C (A j) * C (D i)) = 0
    rw [cm, cm, cm, cm, ← map_sub, ← map_sub, ← map_add, map_eq_zero_iff C ci]
    ext a b
    simp only [A, D, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hab : a = b
    · subst b; simp; ring
    · simp [hab]; ring
  -- Recording the diagonal of the infinitesimal conjugator removes its ambiguity.
  let L : ((Fin m → Fin n → ℂ) × (Matrix (Fin n) (Fin n) ℂ)) →ₗ[ℂ] (LinearMap.ker (lin (X k))) × (Fin n → ℂ) :=
    (T.codRestrict _ tk).prod
      { toFun := fun w => w.2.diag
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w h
    have hz : T w = 0 := congrArg (fun z => z.1.val) h
    have hd : w.2.diag = 0 := congrArg Prod.snd h
    have e (i : Fin m) (a b : Fin n) :
        (if a = b then w.1 i a else 0) + (w.2 a b * p k i b - p k i a * w.2 a b) = 0 := by
      have u : C (Matrix.diagonal (w.1 i) + (w.2 * D i - D i * w.2)) = 0 := congrFun hz i
      rw [map_eq_zero_iff C ci] at u
      simpa only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] using
        congrArg (fun A : (Matrix (Fin n) (Fin n) ℂ) => A a b) u
    apply Prod.ext
    · funext i a
      simpa [mul_comm] using e i a a
    · ext a b
      by_cases hab : a = b
      · subst b; exact congrFun hd a
      obtain ⟨i,hi'⟩ := distinct k a b hab
      apply (mul_eq_zero.mp (show w.2 a b * (p k i b - p k i a) = 0 by
        rw [mul_sub, mul_comm (w.2 a b) (p k i a)]
        simpa [hab] using e i a b)).resolve_right (sub_ne_zero.mpr hi'.symm)
  have bound := LinearMap.finrank_le_finrank_of_injective (f := L) inj
  simp [finrank_prod, finrank_pi_fintype, finrank_matrix] at bound
  have hn : n ≤ n * n := Nat.le_mul_self n
  omega
