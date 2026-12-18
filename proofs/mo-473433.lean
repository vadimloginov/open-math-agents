import OMAStatements.S_mo_473433
import Mathlib

-- Problem: mo-473433
-- Upstream: https://mathoverflow.net/questions/473433
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.D_mo_473433
open OMA.S_mo_473433

def Good (N : Type*) [AddCommGroup N] [Module (ZMod 4) N] : Prop :=
  ∀ x : N, (2 : ZMod 4) • x = 0 → ∃ y : N, (2 : ZMod 4) • y = x

theorem free_good (I : Type*) : Good (I →₀ ZMod 4) := by
  intro x hx
  refine ⟨Finsupp.mapRange (fun a : ZMod 4 => if a = 2 then 1 else 0) (by decide) x, ?_⟩
  ext i
  have h := congrArg (fun f => f i) hx
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  generalize x i = a at h ⊢
  revert a; decide

theorem good_of_equiv {A B : Type*} [AddCommGroup A] [Module (ZMod 4) A]
    [AddCommGroup B] [Module (ZMod 4) B] (e : A ≃ₗ[ZMod 4] B) (h : Good A) : Good B := by
  intro x hx
  obtain ⟨y, hy⟩ := h (e.symm x) (by rw [← map_smul, hx, map_zero])
  exact ⟨e y, by rw [← map_smul, hy, e.apply_symm_apply]⟩

theorem good_of_res : ∀ n (M : ModuleCat.{u} (ZMod 4)), HasFreeResolution n M → Good M
  | 0, M, ⟨I, ⟨e⟩⟩ => good_of_equiv e (free_good I)
  | n + 1, M, ⟨I, d, hd, hr⟩ => by
    have hK := good_of_res n _ hr
    intro m hm
    obtain ⟨f, rfl⟩ := hd m
    have h2 : (2 : ZMod 4) • f ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, map_smul, hm]
    obtain ⟨k, hk⟩ := hK ⟨_, h2⟩ (by
      apply Subtype.ext
      change (2 : ZMod 4) • (2 : ZMod 4) • f = 0
      rw [smul_smul, show (2 : ZMod 4) * 2 = 0 from rfl, zero_smul])
    have hk' : (2 : ZMod 4) • (k : I →₀ ZMod 4) = (2 : ZMod 4) • f := congrArg Subtype.val hk
    obtain ⟨y, hy⟩ := free_good I (f - k) (by rw [smul_sub, hk', sub_self])
    refine ⟨d y, ?_⟩
    rw [← map_smul, hy, map_sub, k.2, sub_zero]

end OMA.D_mo_473433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) := by
  intro h
  let S := Submodule.span (ZMod 4) {(2 : ZMod 4)}
  obtain ⟨n, hn⟩ := h (ModuleCat.of (ZMod 4) (ULift S)) inferInstance
  have hg := OMA.D_mo_473433.good_of_res n _ hn
  have h2 : (2 : ZMod 4) ∈ S := Submodule.subset_span rfl
  obtain ⟨⟨y⟩, hy⟩ := hg (ULift.up (⟨2, h2⟩ : S))
    (ULift.ext _ _ (Subtype.ext (show (2 : ZMod 4) * 2 = 0 from rfl)))
  have hy' : (2 : ZMod 4) * (y : ZMod 4) = 2 :=
    congrArg (fun z : ULift S => (z.down : ZMod 4)) hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.2
  rw [← ha] at hy'
  revert hy'
  generalize a = b
  revert b
  decide
