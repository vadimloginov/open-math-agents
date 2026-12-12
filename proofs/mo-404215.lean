import OMAStatements.S_mo_404215
import Mathlib

-- Problem: mo-404215
-- Upstream: https://mathoverflow.net/questions/404215
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_404215 in
theorem OMA.solution : type_of% @OMA.S_mo_404215.main := by
  intro G _ N _ h
  have hn : (innSubgroup N).Normal := by
    constructor
    rintro _ ⟨x, rfl⟩ f
    refine ⟨f x, ?_⟩
    ext y : 1
    change f x * y * (f x)⁻¹ = f (x * f.symm y * x⁻¹)
    simp
  refine ⟨hn, ?_⟩
  intro a b ha hb
  have hs := Subgroup.sq_mem_of_index_two h a
  have hd : a⁻¹ * b ∈ N := by
    rw [Subgroup.mul_mem_iff_of_index_two h, N.inv_mem_iff]
    exact iff_of_false ha hb
  let c : G →* MulAut N := MulAut.conjNormal
  have inner (x : G) (hx : x ∈ N) : c x ∈ innSubgroup N :=
    ⟨⟨x, hx⟩, by ext y; rfl⟩
  have he (x : G) : conjOn N x = c x := by ext y; rfl
  refine ⟨hs, hd, ?_, ?_⟩
  · rw [he a, he b, QuotientGroup.eq]
    rw [← map_inv, ← map_mul]
    exact inner _ hd
  · rw [he a, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    rw [← map_pow]
    exact inner _ hs
