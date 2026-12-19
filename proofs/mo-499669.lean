import OMAStatements.S_mo_499669
import Mathlib

-- Problem: mo-499669
-- Upstream: https://mathoverflow.net/questions/499669
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Abelian in
theorem OMA.pr_aux {C : Type} [Category.{0} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] [HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
    (O units : Sheaf J AddCommGrpCat.{0}) (i : OMA.S_mo_499669.Zsheaf J ⟶ O) (exp : O ⟶ units)
    (z : i ≫ exp = 0) (hS : (ShortComplex.mk i exp z).ShortExact)
    (hsurj : Function.Surjective (Sheaf.H.map exp 0))
    (h1 : Subsingleton (Sheaf.H O 1)) (h2 : Subsingleton (Sheaf.H O 2)) :
    Subsingleton (Sheaf.H (OMA.S_mo_499669.Zsheaf J) 1) ∧
    Module.finrank ℤ (Sheaf.H units 1) =
      Module.finrank ℤ (Sheaf.H (OMA.S_mo_499669.Zsheaf J) 2) := by
  constructor
  · constructor
    intro a b
    suffices ∀ x : Sheaf.H (OMA.S_mo_499669.Zsheaf J) 1, x = 0 by rw [this a, this b]
    intro x
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x (Subsingleton.elim _ _) (n₀ := 0) rfl
    obtain ⟨w, hw⟩ := hsurj y
    rw [← hy, ← hw]
    show ((w.comp (Ext.mk₀ exp) (add_zero 0)).comp hS.extClass rfl) = 0
    rw [Ext.comp_assoc_of_second_deg_zero]
    have := hS.comp_extClass
    simp only at this
    rw [this, Ext.comp_zero]
  · let δ : Sheaf.H units 1 →+ Sheaf.H (OMA.S_mo_499669.Zsheaf J) 2 :=
      hS.extClass.postcomp _ rfl
    have hinj : Function.Injective δ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS x rfl hx
      rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]
    have hsur : Function.Surjective δ := by
      intro x
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x (Subsingleton.elim _ _) (n₀ := 1) rfl
      exact ⟨y, hy⟩
    exact (AddEquiv.ofBijective δ ⟨hinj, hsur⟩).toIntLinearEquiv.finrank_eq

theorem OMA.pr_gen (s : Set (Option ℂ)) (r : ℕ) (hr : OMA.S_mo_499669.coverEuler s = 2 + r) :
    OMA.S_mo_499669.PicardRank s r := by
  intro C _ J _ _ O units i exp z hS hsurj h1 h2 b b0 b4 b3 he
  obtain ⟨hz, hf⟩ := OMA.pr_aux J O units i exp z hS hsurj h1 h2
  have hb1 : b 1 = 0 := by
    simp only [b, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  rw [hf]
  have : b 2 = r := by omega
  simp only [b] at this
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_499669.main := by
  have hsec : OMA.S_mo_499669.intersections OMA.S_mo_499669.secant =
      {some (0 : ℂ), some 1, some (-1)} := by
    ext p
    rcases p with _ | t
    · simp [OMA.S_mo_499669.intersections, OMA.S_mo_499669.linePoint, OMA.S_mo_499669.secant,
        OMA.S_mo_499669.cubic]
    · simp only [OMA.S_mo_499669.intersections, OMA.S_mo_499669.linePoint,
        OMA.S_mo_499669.secant, OMA.S_mo_499669.cubic, Set.mem_setOf_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Option.some.injEq]
      have : (0:ℂ)^2*1 - t^3 + t*1^2 = -(t * ((t - 1) * (t + 1))) := by ring
      rw [this, neg_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hfl : OMA.S_mo_499669.intersections OMA.S_mo_499669.flex = {some (0 : ℂ)} := by
    ext p
    rcases p with _ | t
    · simp [OMA.S_mo_499669.intersections, OMA.S_mo_499669.linePoint, OMA.S_mo_499669.flex,
        OMA.S_mo_499669.cubic]
    · simp [OMA.S_mo_499669.intersections, OMA.S_mo_499669.linePoint, OMA.S_mo_499669.flex,
        OMA.S_mo_499669.cubic]
  refine ⟨?_, hsec, hfl, OMA.pr_gen _ _ ?_, OMA.pr_gen _ _ ?_⟩
  · intro x y z hc h1 h2 h3
    unfold OMA.S_mo_499669.cubic at hc
    have h2' : y * z = 0 := by linear_combination h2 / 2
    rcases mul_eq_zero.1 h2' with hy | hz
    · subst hy
      have hxz : x * z = 0 := by linear_combination h3 / 2
      rcases mul_eq_zero.1 hxz with hx | hz
      · subst hx
        have : z ^ 2 = 0 := by linear_combination h1
        exact ⟨rfl, rfl, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this⟩
      · subst hz
        have : x ^ 2 = 0 := by linear_combination -h1 / 3
        exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this, rfl, rfl⟩
    · subst hz
      have hx : x ^ 2 = 0 := by linear_combination -h1 / 3
      have hx' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
      subst hx'
      have : y ^ 2 = 0 := by linear_combination h3
      exact ⟨rfl, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this, rfl⟩
  · rw [hsec]
    have : ({some (0 : ℂ), some 1, some (-1)} : Set (Option ℂ)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair] <;> norm_num
    simp only [OMA.S_mo_499669.coverEuler, this]
    norm_num
  · rw [hfl]
    simp [OMA.S_mo_499669.coverEuler]
