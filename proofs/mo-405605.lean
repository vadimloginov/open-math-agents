import OMAStatements.S_mo_405605
import Mathlib

-- Problem: mo-405605
-- Upstream: https://mathoverflow.net/questions/405605
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_405605

namespace OMA.Aux_mo_405605

theorem loc (p : ℕ) (A : Type*) [AddCommGroup A] (h : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    IsLocalizedModule (Submonoid.powers (p : ℤ)) (tate p A).subtype := by
  constructor
  · rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap ℤ (Module.End ℤ (cover p A)) ((p : ℤ) ^ n))
    rw [map_pow]
    apply IsUnit.pow
    rw [Module.End.isUnit_iff]
    have e (x : cover p A) (i : ℕ) :
        (algebraMap ℤ (Module.End ℤ (cover p A)) (p : ℤ) x).val i = p • x.val i := by
      rw [Module.algebraMap_end_apply]
      change (p : ℤ) • x.val i = _
      simp
    constructor
    · intro x y he
      apply Subtype.ext
      funext i
      rw [← x.property i, ← y.property i, ← e, ← e, he]
    · intro x
      refine ⟨⟨fun i => x.val (i + 1), fun i => x.property (i + 1)⟩, ?_⟩
      apply Subtype.ext
      funext i
      rw [e]
      exact x.property i
  · intro y
    obtain ⟨n, hn⟩ := h (y.val 0)
    let s : Submonoid.powers (p : ℤ) := ⟨(p : ℤ) ^ n, n, rfl⟩
    refine ⟨(⟨s • y, ?_⟩, s), rfl⟩
    change (p : ℤ) ^ n • y.val 0 = 0
    rw [← Nat.cast_pow, natCast_zsmul]
    exact hn
  · intro x y he
    exact ⟨1, congrArg (fun z => (1 : Submonoid.powers (p : ℤ)) • z) (Subtype.ext he)⟩

end OMA.Aux_mo_405605

theorem OMA.solution : type_of% @OMA.S_mo_405605.main := by
  intro p _ G h R
  have kill (S : CommRingCat) (hs : IsNilpotent (p : S)) (x : G.obj S) :
      ∃ k : ℕ, p ^ k • x = 0 := by
    obtain ⟨L, _, ht, hall⟩ := h S hs
    obtain ⟨k, hk⟩ := hall x
    exact ⟨k, ht k x hk⟩
  constructor
  · intro _ x n
    let I := Ideal.span {(p : R)} ^ n
    have hn : IsNilpotent (p : R ⧸ I) := by
      refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n
    obtain ⟨k, hk⟩ := kill (CommRingCat.of (R ⧸ I)) hn (reduction p G R n x)
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [map_nsmul, add_comm k, pow_add, mul_smul, hk, smul_zero]
  · intro hr
    exact OMA.Aux_mo_405605.loc p _ (kill R hr)
