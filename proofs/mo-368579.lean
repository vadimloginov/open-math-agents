import OMAStatements.S_mo_368579
import Mathlib

-- Problem: mo-368579
-- Upstream: https://mathoverflow.net/questions/368579
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal OMA.S_mo_368579

theorem OMA.solution : type_of% @OMA.S_mo_368579.main := by
  have bound (α : Type) (μ : Cardinal.{0}) (_ : ℵ₀ ≤ #α) (hlt : μ < #α)
      (A : Set (Set α)) (hs : ∀ X ∈ A, #X = #α)
      (hi : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) :
      #A ≤ (#α) ^ μ := by
    have hex (X : A) : Nonempty (μ.out ↪ ↥X.val) := by
      rw [← Cardinal.le_def, mk_out, hs X.val X.property]
      exact hlt.le
    let e := fun X : A => (hex X).some
    let f : A → μ.out → α := fun X i => (e X i).val
    have hinj : Function.Injective f := by
      intro X Y h
      apply Subtype.ext
      by_contra hn
      apply (hi X.val X.property Y.val Y.property hn).not_ge
      have hy (i : μ.out) : f X i ∈ Y.val := by
        rw [h]
        exact (e Y i).property
      let g : μ.out → ↥(X.val ∩ Y.val : Set α) :=
        fun i => ⟨f X i, (e X i).property, hy i⟩
      have hg : Function.Injective g := by
        intro i j hij
        have heq : f X i = f X j := congrArg (fun z : ↥(X.val ∩ Y.val : Set α) => z.val) hij
        exact (e X).injective (Subtype.ext heq)
      simpa only [mk_out] using mk_le_of_injective hg
    simpa only [mk_arrow, lift_id, mk_out] using mk_le_of_injective hinj
  have obstruction (α : Type) (hp : ∀ μ < #α, (#α) ^ μ ≤ #α) :
      ¬ IsIntersectionallyStrange α := by
    rintro ⟨ha, μ, hm, A, hs, hbig, hi⟩
    exact hbig.not_ge ((bound α μ ha hm A hs hi).trans (hp μ hm))
  refine ⟨bound, obstruction, obstruction ℕ ?_⟩
  rw [mk_nat]
  intro μ hm
  obtain ⟨n, rfl⟩ := lt_aleph0.mp hm
  rw [power_natCast]
  exact power_nat_le le_rfl
