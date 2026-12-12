import OMAStatements.S_mo_205998
import Mathlib

-- Problem: mo-205998
-- Upstream: https://mathoverflow.net/questions/205998
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_205998
open OMA.S_mo_205998

theorem brickOne (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module K M] [Module A M] [IsScalarTower K A M]
    (h : Module.finrank K M = 1) : IsBrick K A M := by
  obtain ⟨v, hv, gen⟩ := finrank_eq_one_iff'.mp h
  refine ⟨⟨v, 0, hv⟩, fun f => ?_⟩
  obtain ⟨c, hc⟩ := gen (f v)
  refine ⟨c, fun x => ?_⟩
  obtain ⟨d, rfl⟩ := gen x
  rw [f.map_smul_of_tower, ← hc, smul_comm]

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M]
  [Module K M] [Module A M] [IsScalarTower K A M]

theorem acts (m : Ideal A) (hn : ∃ r : ℕ, m ^ r = ⊥)
    (b : IsBrick K A M) (a : A) (c : K) (ha : a - algebraMap K A c ∈ m)
    (x : M) : a • x = c • x := by
  let t := a - algebraMap K A c
  obtain ⟨d, hd⟩ := b.2 (t • LinearMap.id)
  change ∀ y : M, t • y = d • y at hd
  have hp (n : ℕ) : t ^ n • x = d ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hd, ih, pow_succ', mul_smul]
  obtain ⟨r, hr⟩ := hn
  have ht : t ^ r = 0 := by
    have h := Ideal.pow_mem_pow ha r
    rw [hr] at h
    exact h
  have h := hp r
  rw [ht, zero_smul, eq_comm, smul_eq_zero] at h
  rw [← IsScalarTower.algebraMap_smul A c x, ← sub_eq_zero, ← sub_smul]
  change t • x = 0
  rw [hd]
  rcases h with h | h
  · rw [IsNilpotent.eq_zero (show IsNilpotent d from ⟨r, h⟩), zero_smul]
  · rw [h, smul_zero]

theorem localCase (K A : Type) [Field K] [CommRing A] [Algebra K A] (m : Ideal A)
    (hm : m ≠ ⊤) (hs : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m)
    (hn : ∃ r : ℕ, m ^ r = ⊥) :
    IsBrick K A (A ⧸ m) ∧
      ∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M]
        [IsScalarTower K A M] [Module.Finite K M],
        (IsBrick K A M ↔ Module.finrank K M = 1) ∧
        (IsBrick K A M → Nonempty (M ≃ₗ[A] A ⧸ m)) := by
  have : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm
  have hq : Module.finrank K (A ⧸ m) = 1 := by
    refine finrank_eq_one_iff'.mpr ⟨1, one_ne_zero, fun y => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hs a
    refine ⟨c, ?_⟩
    rw [(Ideal.Quotient.mk_eq_mk_iff_sub_mem a _).mpr hc, Algebra.smul_def, mul_one]
    rfl
  have bq := brickOne K A _ hq
  refine ⟨bq, ?_⟩
  intro N _ _ _ _ _
  have dim (b : IsBrick K A N) : Module.finrank K N = 1 := by
    have := b.1
    obtain ⟨v, hv⟩ := exists_ne (0 : N)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv
    refine finrank_eq_one_iff'.mpr ⟨v, hv, fun w => ?_⟩
    let f : N →ₗ[A] N :=
      { toFun := fun x => φ x • w
        map_add' := by intros; simp [add_smul]
        map_smul' := by
          intro a x
          obtain ⟨c, hc⟩ := hs a
          simp only [RingHom.id_apply, acts m hn b a c hc, map_smul, smul_assoc] }
    obtain ⟨c, hc⟩ := b.2 f
    exact ⟨c, by simpa [f, hφ] using (hc v).symm⟩
  refine ⟨⟨dim, brickOne K A N⟩, fun b => ?_⟩
  have : Module.Finite K (A ⧸ m) := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K (A ⧸ m))
  let e := LinearEquiv.ofFinrankEq N (A ⧸ m) ((dim b).trans hq.symm)
  exact ⟨{ e.toAddEquiv with
           map_smul' := by
             intro a x
             obtain ⟨c, hc⟩ := hs a
             change e (a • x) = a • e x
             rw [acts m hn b a c hc, acts m hn bq a c hc, map_smul] }⟩

abbrev R (k : Type) := TrivSqZeroExt k (k × k)
def V {k : Type} (_ : k) := k × k

variable (μ : K)
instance : AddCommGroup (V μ) := inferInstanceAs (AddCommGroup (K × K))
instance : Module K (V μ) := inferInstanceAs (Module K (K × K))

def act (a : R K) (x : K × K) : K × K :=
  (a.fst * x.1, a.fst * x.2 + (a.snd.1 + μ * a.snd.2) * x.1)

instance : Module (R K) (V μ) :=
  letI : SMul (R K) (V μ) := ⟨act μ⟩
  Module.ofMinimalAxioms
    (by
      intro a x y
      change K × K at x y
      change act μ a (x + y : K × K) = act μ a x + act μ a y
      ext <;> simp [act] <;> ring)
    (by
      intro a b x
      change act μ (a + b) x = act μ a x + act μ b x
      ext <;> simp [act] <;> ring)
    (by
      intro a b x
      change act μ (a * b) x = act μ a (act μ b x)
      ext <;> simp [act, TrivSqZeroExt.snd_mul] <;> ring)
    (by
      intro x
      change K × K at x
      change act μ 1 x = x
      simp [act])

theorem tower : IsScalarTower K (R K) (V μ) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change K × K at x
  change act μ (TrivSqZeroExt.inl c) x = c • (x : K × K)
  ext <;> simp [act]

theorem shared (U : Submodule (R K) (V μ)) (h : U ≠ ⊥) :
    ((0, 1) : K × K) ∈ U := by
  obtain ⟨x, hx, hn⟩ := U.ne_bot_iff.mp h
  rcases x with ⟨p, q⟩
  by_cases hp : p = 0
  · subst p
    have hq : q ≠ 0 := fun e => hn (by subst q; rfl)
    have he : act μ (TrivSqZeroExt.inl q⁻¹) (0, q) = (0, 1) := by simp [act, hq]
    rw [← he]
    exact U.smul_mem (TrivSqZeroExt.inl q⁻¹) hx
  · have he : act μ (TrivSqZeroExt.inr (p⁻¹, 0)) (p, q) = (0, 1) := by simp [act, hp]
    rw [← he]
    exact U.smul_mem (TrivSqZeroExt.inr (p⁻¹, 0)) hx

theorem distinct (ν : K) (h : μ ≠ ν) : ¬ Nonempty (V μ ≃ₗ[R K] V ν) := by
  rintro ⟨e⟩
  let a : R K := TrivSqZeroExt.inr (-μ, 1)
  have hz (x : V μ) : a • x = 0 := by
    change act μ a x = (0, 0)
    simp [act, a]
  obtain ⟨x, hx⟩ := e.surjective (show V ν from (1, 0))
  have he := e.map_smul a x
  rw [hz, map_zero, hx] at he
  change ((0, 0) : K × K) = act ν a (1, 0) at he
  have hh := congrArg Prod.snd he
  simp [act, a] at hh
  exact h (by linear_combination hh)

end OMA.Aux_mo_205998

open OMA.Aux_mo_205998 in
theorem OMA.solution : type_of% @OMA.S_mo_205998.main := by
  refine ⟨?_, brickOne, localCase, ?_⟩
  · intro K A M _ _ _ _ _ b
    refine ⟨b.1, fun U W h => ?_⟩
    obtain ⟨c, hc⟩ := b.2 (U.projection W h)
    by_cases hz : c = 0
    · left
      apply U.eq_bot_iff.mpr
      intro x hx
      exact (Submodule.projection_apply_left h (⟨x, hx⟩ : U)).symm.trans
        ((hc x).trans (by rw [hz, zero_smul]))
    · right
      apply W.eq_bot_iff.mpr
      intro x hx
      exact (smul_eq_zero.mp ((hc x).symm.trans
        (Submodule.projection_apply_right h (⟨x, hx⟩ : W)))).resolve_left hz
  · intro K _
    refine ⟨?_, ?_, V, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => inferInstance, tower, ?_, ?_, distinct⟩
    · let e : R K ≃ₗ[K] K × K × K :=
        { toFun := fun x => (x.fst, x.snd)
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq]
      simp [Module.finrank_prod]
    · let f := TrivSqZeroExt.fstHom K K (K × K)
      refine ⟨RingHom.ker f, ?_, ?_, ?_⟩
      · intro h
        have h1 : (1 : R K) ∈ RingHom.ker f := by rw [h]; trivial
        exact one_ne_zero ((map_one f).symm.trans (RingHom.mem_ker.mp h1))
      · rw [pow_two]
        apply le_bot_iff.mp
        apply Ideal.mul_le.mpr
        intro a ha b hb
        change a.fst = 0 at ha
        change b.fst = 0 at hb
        change a * b = 0
        apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, ha, hb]
      · intro a
        refine ⟨f a, RingHom.mem_ker.mpr ?_⟩
        rw [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
    · intro μ
      change Module.finrank K (K × K) = 2
      simp [Module.finrank_prod]
    · intro μ
      refine ⟨inferInstanceAs (Nontrivial (K × K)), fun U W h => ?_⟩
      by_contra! hn
      have he := Submodule.disjoint_def.mp h.disjoint _ (shared μ U hn.1) (shared μ W hn.2)
      exact one_ne_zero (show (1 : K) = 0 from congrArg Prod.snd he)
