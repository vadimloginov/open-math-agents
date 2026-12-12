import OMAStatements.S_mo_371724
import Mathlib

-- Problem: mo-371724
-- Upstream: https://mathoverflow.net/questions/371724
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_371724

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ B _ _
    refine ⟨?_, ?_, ?_⟩
    · intro u v w
      simp only [trivExtMul, TrivExt.mk.injEq, mul_assoc, true_and]
      ext x
      simp [dualLeftAct, dualRightAct, mul_assoc, add_assoc]
    · rintro ⟨a, q⟩
      simp only [trivExtMul, TrivExt.mk.injEq, one_mul, mul_one, true_and]
      constructor <;> ext x <;> simp [dualLeftAct, dualRightAct]
    · intro q p
      simp only [trivExtMul, TrivExt.mk.injEq, zero_mul, true_and]
      ext x
      simp [dualLeftAct, dualRightAct]
  · intro K _ B _ _
    constructor
    · intro u v
      simp [trivExtTrace, trivExtMul, dualLeftAct, dualRightAct, add_comm]
    · rintro ⟨a, q⟩ h
      rw [TrivExt.mk.injEq]
      constructor
      · apply (Module.forall_dual_apply_eq_zero_iff K a).mp
        intro p
        simpa [trivExtTrace, trivExtMul, dualLeftAct, dualRightAct] using h ⟨0, p⟩
      · ext x
        simpa [trivExtTrace, trivExtMul, dualLeftAct, dualRightAct] using h ⟨x, 0⟩
  · intro K _
    refine ⟨fun x => ⟨x.a0, x.a1 • LinearMap.id⟩, fun y => ⟨y.fst, y.snd 1⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩
      simp
    · rintro ⟨a, q⟩
      refine congrArg (TrivExt.mk a) ?_
      ext
      simp
    · intro x y
      simp only [dualNumMul, trivExtMul, TrivExt.mk.injEq, true_and]
      ext
      simp [dualLeftAct, dualRightAct]
      ring
    · intro c x
      simp [mul_smul]
    · intro x y
      simp [add_smul]
  · intro K _
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      unfold truncPoly3Mul
      dsimp
      ring
    · rintro ⟨a,b,c⟩ h
      exact TruncPoly3.mk.injEq _ _ _ _ _ _ |>.mpr
        ⟨by simpa [truncPoly3Mul] using h ⟨0,0,1⟩,
         by simpa [truncPoly3Mul] using h ⟨0,1,0⟩,
         by simpa [truncPoly3Mul] using h ⟨1,0,0⟩⟩
    · rintro B _ _ f g ⟨hl, hr, ha, hs⟩
      let e : (K × K × K) ≃ₗ[K] (B × Module.Dual K B) :=
        { toFun := fun x => let y := f ⟨x.1,x.2.1,x.2.2⟩; (y.fst,y.snd)
          invFun := fun y => let x := g ⟨y.1,y.2⟩; (x.a0,x.a1,x.a2)
          left_inv := by intro x; dsimp; rw [hl]
          right_inv := by intro y; dsimp; rw [hr]
          map_add' := by
            intro x y
            exact congrArg (fun z : TrivExt K B => (z.fst,z.snd))
              (ha ⟨x.1,x.2.1,x.2.2⟩ ⟨y.1,y.2.1,y.2.2⟩)
          map_smul' := by
            intro c x
            exact congrArg (fun z : TrivExt K B => (z.fst,z.snd))
              (hs c ⟨x.1,x.2.1,x.2.2⟩) }
      let : Module.Finite K (B × Module.Dual K B) := Module.Finite.equiv e
      let : Module.Finite K B := Module.Finite.of_surjective
        (LinearMap.fst K B (Module.Dual K B)) (fun b => ⟨(b,0), rfl⟩)
      have h := e.finrank_eq
      simp only [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq] at h
      omega
  · intro r C v
    have h : Even (∑ i, ∑ j, v i * (C i j + C j i) * v j) := by
      refine ⟨∑ i, ∑ j, v i * C i j * v j, ?_⟩
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    refine ⟨h, ?_⟩
    obtain ⟨k, hk⟩ := h
    omega
