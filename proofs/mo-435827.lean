import OMAStatements.S_mo_435827
import Mathlib

-- Problem: mo-435827
-- Upstream: https://mathoverflow.net/questions/435827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_435827.main := by
  constructor
  · intro ℓ A _ h n z
    have hp : ∀ k : ℕ, ∀ a : A, ∃ b : A, (ℓ ^ k) • b = a := by
      intro k
      induction k with
      | zero => intro a; exact ⟨a, by simp⟩
      | succ k ih =>
        intro a
        obtain ⟨c, rfl⟩ := ih a
        obtain ⟨b, rfl⟩ := h c
        exact ⟨b, by rw [pow_succ, mul_smul]⟩
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, zero_add]
    | tmul a t =>
      obtain ⟨b, rfl⟩ := hp n a
      rw [TensorProduct.smul_tmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        TensorProduct.tmul_zero]
  · intro ℓ M _
    let S := Submonoid.powers (ℓ : ℤ)
    constructor
    · intro x n hx
      refine Eq.trans (LocalizedModule.mk_eq.mpr ?_) (LocalizedModule.zero_mk (1 : S))
      refine ⟨⟨(ℓ : ℤ) ^ n, ⟨n, rfl⟩⟩, ?_⟩
      rw [one_smul, smul_zero, smul_zero]
      change (ℓ : ℤ) ^ n • x = 0
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact hx
    · intro N _ f hf
      have hu : ∀ s : S, IsUnit (algebraMap ℤ (Module.End ℤ N) s.val) := by
        rintro ⟨s, n, rfl⟩
        change IsUnit (algebraMap ℤ (Module.End ℤ N) ((ℓ : ℤ) ^ n))
        rw [map_pow]
        apply IsUnit.pow
        exact (Module.End.isUnit_iff _).mpr hf
      refine ⟨(LocalizedModule.lift S f.toIntLinearMap hu).toAddMonoidHom, ?_, ?_⟩
      · intro x
        exact LocalizedModule.lift_mk_one S f.toIntLinearMap hu x
      · intro g hg
        let : Module ℤ (LocalizedModule S M) := OreLocalization.instModuleOfIsScalarTower
        let l : LocalizedModule S M →ₗ[ℤ] N :=
          { g with
            map_smul' := fun r x => by
              have h := map_intCast_smul (M := LocalizedModule S M) g ℤ ℤ r x
              rw [Int.cast_id] at h
              exact h }
        have he := LocalizedModule.lift_unique S f.toIntLinearMap hu l (LinearMap.ext hg)
        exact congrArg LinearMap.toAddMonoidHom he.symm
