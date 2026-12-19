import OMAStatements.S_mo_406194
import Mathlib

-- Problem: mo-406194
-- Upstream: https://mathoverflow.net/questions/406194
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open CategoryTheory


open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_406194.main := by
  intro G _ P n hp z hz
  obtain ⟨hz0, hzu⟩ := hz
  have hz0' : ∀ j, (OMA.S_mo_406194.down P).d n j z = 0 := by
    intro j
    by_cases h : (ComplexShape.down ℕ).Rel n j
    · obtain rfl : j = n - 1 := by simp at h; omega
      exact hz0
    · rw [(OMA.S_mo_406194.down P).shape _ _ h]; rfl
  have hcd : ∀ (C D : OMA.S_mo_406194.Chains) (f : C ⟶ D) (i j : ℕ) (x : C.X i),
      D.d i j (f.f i x) = f.f j (C.d i j x) := by
    intro C D f i j x
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, f.comm]
  have huniq : ∀ (k k' : ℤ) y y', k • z + (OMA.S_mo_406194.down P).d (n+1) n y =
      k' • z + (OMA.S_mo_406194.down P).d (n+1) n y' → k = k' := by
    intro k k' y y' h
    have hc : (OMA.S_mo_406194.down P).d n (n-1) (k • z + (OMA.S_mo_406194.down P).d (n+1) n y) = 0 := by
      rw [map_add, map_zsmul, hz0, ← CategoryTheory.comp_apply,
        HomologicalComplex.d_comp_d]
      exact (congrArg₂ (· + ·) (zsmul_zero k) rfl).trans (zero_add _)
    obtain ⟨m, _, hm⟩ := hzu _ hc
    exact (hm k ⟨y, rfl⟩).trans (hm k' ⟨y', h⟩).symm
  unfold OMA.S_mo_406194.HasProjectiveImage at hp
  obtain ⟨s, hs⟩ := @Module.projective_lifting_property ℤ Int.instRing.toSemiring _ _
    (Submodule.module _) _ _ _ _ _ (Submodule.module _) hp
    ((OMA.S_mo_406194.down P).d n (n-1)).hom.rangeRestrict
    (@LinearMap.id ℤ _ Int.instRing.toSemiring _ (Submodule.module _))
    (LinearMap.surjective_rangeRestrict _)
  set e := OMA.S_mo_406194.compareBar P with he
  have hsd : ∀ y, (OMA.S_mo_406194.down P).d n (n-1) (s y) = y.val := fun y => by
    have h := DFunLike.congr_fun hs y
    exact congrArg Subtype.val h
  have hrr : ∀ v, (OMA.S_mo_406194.down P).d n (n-1) v = 0 →
      s (((OMA.S_mo_406194.down P).d n (n-1)).hom.rangeRestrict v) = 0 := by
    intro v hv
    have : ((OMA.S_mo_406194.down P).d n (n-1)).hom.rangeRestrict v = 0 := Subtype.ext hv
    rw [this, map_zero]
  have hcyc : ∀ x, (OMA.S_mo_406194.down P).d n (n-1) (e.inv.f n x -
      s (((OMA.S_mo_406194.down P).d n (n-1)).hom.rangeRestrict (e.inv.f n x))) = 0 := by
    intro x; rw [map_sub, hsd]; exact sub_self _
  choose wf hwf using fun x => (hzu _ (hcyc x)).exists
  have hb : (OMA.S_mo_406194.Bar G).d n (n-1) (e.hom.f n z) = 0 := by
    rw [hcd, hz0, map_zero]
  have hh := congr_arg (fun φ => (ConcreteCategory.hom φ) z) (e.homotopyHomInvId.comm n)
  simp only [dNext, Homotopy.prevD_chainComplex, AddMonoidHom.mk'_apply, HomologicalComplex.comp_f,
    HomologicalComplex.id_f, ModuleCat.hom_add, LinearMap.add_apply, CategoryTheory.comp_apply,
    CategoryTheory.id_apply] at hh
  rw [hz0', map_zero, zero_add] at hh
  obtain ⟨t, ht⟩ : ∃ t, e.inv.f n (e.hom.f n z) = z + (OMA.S_mo_406194.down P).d (n+1) n t := by
    exact ⟨_, hh.trans (add_comm _ _)⟩
  refine ⟨hb, ⟨t, ht⟩, s.toAddMonoidHom, AddMonoidHom.mk' wf ?_, hsd, hwf, ?_, ?_⟩
  · intro a b
    obtain ⟨y1, h1⟩ := hwf a
    obtain ⟨y2, h2⟩ := hwf b
    obtain ⟨y3, h3⟩ := hwf (a + b)
    apply huniq _ _ y3 (y1 + y2)
    rw [← h3]
    simp only [map_add]
    first | rw [add_smul] | rw [add_zsmul] | simp only [add_smul]
    rw [show ∀ p q r u : ↑((OMA.S_mo_406194.down P).X n), p + q - (r + u) = (p - r) + (q - u) from
      fun p q r u => by abel, h1, h2]
    abel
  · intro u
    obtain ⟨y, hy⟩ := hwf ((OMA.S_mo_406194.Bar G).d (n+1) n u)
    show wf _ = 0
    apply huniq _ _ y (e.inv.f (n+1) u)
    have hb0 : e.inv.f n ((OMA.S_mo_406194.Bar G).d (n+1) n u) =
        (OMA.S_mo_406194.down P).d (n+1) n (e.inv.f (n+1) u) := (hcd _ _ _ _ _ _).symm
    rw [← hy, hb0, hrr _ (by rw [← CategoryTheory.comp_apply, HomologicalComplex.d_comp_d]; simp)]
    simp
  · obtain ⟨y, hy⟩ := hwf (e.hom.f n z)
    show wf _ = 1
    apply huniq _ _ y t
    rw [← hy, hrr _ (by rw [ht, map_add, hz0, ← CategoryTheory.comp_apply,
      HomologicalComplex.d_comp_d]; simp), ht]
    simp
