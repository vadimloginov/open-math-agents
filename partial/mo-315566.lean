import OMAStatements.S_mo_315566
import Mathlib
-- ID: mo-315566
-- UTC: 2026-12-26T10:09:40Z
-- SHA: fe514f2b20abb03b00104fdb4a8df38edee0745a
-- Model: GPT-6
-- Division ring case. Missing: the equivalence for general finite global dimension.
open OMA.S_mo_315566
theorem OMA.partial_1 {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (h : HasAddCoresolution R M) (a : R) (ha : ∀ x : M, a • x = 0) : a = 0 := by
  obtain ⟨r,K,g,b,U,d,e,i,p,⟨E⟩,last,H⟩ := h
  cases r with
  | zero =>
    have : Subsingleton (K 0) := last
    exact E.symm.injective (Subsingleton.elim _ _)
  | succ r =>
    obtain ⟨⟨m,f,l,hl⟩,hi,_⟩ := H 0
    have hf : Function.Injective f := Function.LeftInverse.injective
      (show Function.LeftInverse l f from fun x => DFunLike.congr_fun hl x)
    have z : a • (1 : R) = 0 := by
      let F : R →ₗ[R] Fin m → M := f.comp ((i 0).comp E.symm.toLinearMap)
      have inj : Function.Injective F := hf.comp (hi.comp E.symm.injective)
      apply inj
      rw [map_smul, map_zero]
      exact funext fun j => ha _
    simpa using z

variable {A : Type} [DivisionRing A] {T : Type} [AddCommGroup T] [Module A T]

theorem OMA.partial_2 :
    HasAddCoresolution A T ↔
      ∃ n : ℕ, HasNumSimpleModules A n ∧ HasNumIndecSummands A T n := by
  have simple : IsSimpleModule A A := isSimpleModule_iff_finrank_eq_one.mpr (by simp)
  have iso (X : Type) [AddCommGroup X] [Module A X] [IsSimpleModule A X] :
      Nonempty (X ≃ₗ[A] A) := by
    have := IsSimpleModule.nontrivial A X
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    have hn : LinearMap.toSpanSingleton A X x ≠ 0 := by
      intro h
      exact hx (by simpa using DFunLike.congr_fun h (1 : A))
    exact ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hn)).symm⟩
  have split [Nontrivial T] : IsDirectSummand A A T := by
    obtain ⟨x,hx⟩ := exists_ne (0 : T)
    have hn : LinearMap.toSpanSingleton A T x ≠ 0 := by
      intro h
      exact hx (by simpa using DFunLike.congr_fun h (1 : A))
    exact ⟨_, LinearMap.exists_leftInverse_of_injective _
      (LinearMap.ker_eq_bot.mpr (LinearMap.injective_of_ne_zero hn))⟩
  constructor
  · intro h
    have : Nontrivial T := by
      by_contra! hT
      exact one_ne_zero (OMA.partial_1 h 1 fun x => Subsingleton.elim _ _)
    refine ⟨1, ⟨fun _ => A, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => simple, fun i j ne => (ne (Subsingleton.elim i j)).elim,
      fun X _ _ _ => ⟨0, iso X⟩⟩, fun _ => A, fun _ => inferInstance,
      fun _ => inferInstance, fun _ => ⟨⟨inferInstance, ?_⟩, split⟩,
      fun i j ne => (ne (Subsingleton.elim i j)).elim, ?_⟩
    · intro P Q hPQ
      rcases eq_bot_or_eq_top P with hP|hP
      · exact Or.inl hP
      · exact Or.inr (by simpa [hP] using hPQ.inf_eq_bot)
    · intro X g b hX _
      have := hX.1
      have : IsSimpleModule A X := by
        apply (isSimpleModule_iff A X).mpr
        constructor
        intro P
        obtain ⟨Q,hQ⟩ := P.exists_isCompl
        exact (hX.2 P Q hQ).imp_right fun hz => by simpa [hz] using hQ.sup_eq_top
      exact ⟨0, iso X⟩
  · rintro ⟨n,⟨S,gs,ms,_,_,allS⟩,⟨U,gu,mu,hu,_⟩⟩
    obtain ⟨j,_⟩ := allS A simple
    obtain ⟨⟨nt,_⟩,i,p,hp⟩ := hu j
    have : Nontrivial T := (show Function.LeftInverse p i from
      fun x => DFunLike.congr_fun hp x).injective.nontrivial
    obtain ⟨f,l,hl⟩ := split
    let B := Fin 1 → A
    let E := LinearEquiv.funUnique (Fin 1) A A
    refine ⟨1, fun k => Fin (1-k.val) → A, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => B, fun _ => inferInstance, fun _ => inferInstance, ?_, fun _ => 0,
      ⟨E⟩, ?_, ?_⟩
    · intro k
      exact Fin.cases LinearMap.id (fun j => Fin.elim0 j) k
    · change Subsingleton (Fin 0 → A)
      infer_instance
    · intro k
      fin_cases k
      refine ⟨⟨1, (LinearEquiv.funUnique (Fin 1) A T).symm.toLinearMap.comp (f.comp E.toLinearMap),
        E.symm.toLinearMap.comp (l.comp (LinearEquiv.funUnique (Fin 1) A T).toLinearMap), ?_⟩,
        ?_, ?_, ?_⟩
      · apply LinearMap.ext
        intro x
        have hx : l (f (E x)) = E x := DFunLike.congr_fun hl _
        simp [hx]
      · exact Function.injective_id
      · intro y
        exact ⟨0, funext fun i => Fin.elim0 i⟩
      · simp

