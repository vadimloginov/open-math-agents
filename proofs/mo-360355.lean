import OMAStatements.S_mo_360355
import Mathlib

-- Problem: mo-360355
-- Upstream: https://mathoverflow.net/questions/360355
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux360355

open OMA.S_mo_360355 Set

theorem sq_ne {v : Coordinates 1} (hv : v ≠ 0) : (fun i => v i ^ 2) ≠ 0 := by
  intro h
  apply hv
  funext i
  have := congrFun h i
  simpa using this

noncomputable def f : ProjectiveSpace 1 → ProjectiveSpace 1 := fun q =>
  Projectivization.mk ℂ (fun i => q.rep i ^ 2) (sq_ne q.rep_nonzero)

theorem f_mk (v : Coordinates 1) (hv : v ≠ 0) :
    f (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (fun i => v i ^ 2) (sq_ne hv) := by
  have h : Projectivization.mk ℂ (Projectivization.mk ℂ v hv).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  unfold f
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨a ^ 2, ?_⟩
  funext i
  have := congrFun ha i
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [← this]; ring

theorem f_endo : IsEndomorphismOfDegree f 2 := by
  refine ⟨fun i => MvPolynomial.X i ^ 2, ?_, ?_⟩
  · intro i
    simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow 2
  · intro v hv
    have e : (fun i => MvPolynomial.eval v ((MvPolynomial.X i : CoordinatePolynomial 1) ^ 2))
        = fun i => v i ^ 2 := by
      funext i; simp
    refine ⟨by rw [e]; exact sq_ne hv, ?_⟩
    rw [f_mk v hv]
    congr 1
    exact e.symm

def v0 : Coordinates 1 := ![1, 0]

theorem v0_ne : v0 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [v0] at this

noncomputable def p : ProjectiveSpace 1 := Projectivization.mk ℂ v0 v0_ne

theorem f_p : f p = p := by
  unfold p
  rw [f_mk]
  congr 1
  funext i
  fin_cases i <;> simp [v0]

theorem alg_empty : IsProjectiveAlgebraic (∅ : Set (ProjectiveSpace 1)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro q hq
    rw [mem_singleton_iff] at hq
    subst hq
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro v hv
    simp

theorem alg_p : IsProjectiveAlgebraic ({p} : Set (ProjectiveSpace 1)) := by
  refine ⟨{MvPolynomial.X 1}, ?_, ?_⟩
  · intro q hq
    rw [mem_singleton_iff] at hq
    subst hq
    exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
  · intro v hv
    simp only [mem_singleton_iff, forall_eq, MvPolynomial.eval_X]
    unfold p
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨a, ha⟩
      have := congrFun ha 1
      simp [v0] at this
      exact this.symm
    · intro h1
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [v0, h1]

theorem irr_p : IsIrreducibleAlgebraic ({p} : Set (ProjectiveSpace 1)) := by
  refine ⟨alg_p, singleton_nonempty _, ?_⟩
  intro A B _ _ h
  rcases h (mem_singleton p) with h | h
  · left; simpa using h
  · right; simpa using h

theorem inv_p : f '' ({p} : Set (ProjectiveSpace 1)) = {p} := by
  rw [image_singleton, f_p]

theorem dim_empty : algebraicDimension (∅ : Set (ProjectiveSpace 1)) = ⊥ := by
  unfold algebraicDimension
  have : IsEmpty {Y : Set (ProjectiveSpace 1) // Y ⊆ ∅ ∧ IsIrreducibleAlgebraic Y} := by
    constructor
    rintro ⟨Y, hY, hI⟩
    obtain ⟨y, hy⟩ := hI.2.1
    exact hY hy
  exact Order.krullDim_eq_bot

theorem dim_p : (0 : WithBot ℕ∞) ≤ algebraicDimension ({p} : Set (ProjectiveSpace 1)) := by
  unfold algebraicDimension
  have : Nonempty {Y : Set (ProjectiveSpace 1) // Y ⊆ {p} ∧ IsIrreducibleAlgebraic Y} :=
    ⟨⟨{p}, subset_rfl, irr_p⟩⟩
  exact Order.krullDim_nonneg

theorem cover (g : ({p} : Set (ProjectiveSpace 1)) → ({p} : Set (ProjectiveSpace 1))) :
    IsCoveringMap ((Subtype.val ⁻¹' (∅ : Set (ProjectiveSpace 1)))ᶜ.restrictPreimage g) := by
  have hs : ∀ a b : ({p} : Set (ProjectiveSpace 1)), a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [mem_singleton_iff] at ha hb
    subst ha; subst hb; rfl
  have u1 : Subsingleton
      ((Subtype.val ⁻¹' (∅ : Set (ProjectiveSpace 1)))ᶜ : Set ({p} : Set (ProjectiveSpace 1))) :=
    ⟨fun a b => Subtype.ext (hs _ _)⟩
  have u2 : Subsingleton (g ⁻¹'
      ((Subtype.val ⁻¹' (∅ : Set (ProjectiveSpace 1)))ᶜ : Set ({p} : Set (ProjectiveSpace 1)))) :=
    ⟨fun a b => Subtype.ext (hs _ _)⟩
  exact IsCoveringMap.of_discreteTopology _

end OMA.Aux360355

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_360355.main := by
  intro h
  have key := @h 1 2 le_rfl le_rfl OMA.Aux360355.f OMA.Aux360355.f_endo {OMA.Aux360355.p}
    OMA.Aux360355.irr_p OMA.Aux360355.inv_p ∅
    ⟨⟨Set.empty_subset _, OMA.Aux360355.alg_empty, OMA.Aux360355.cover _⟩,
      fun W _ => Set.empty_subset W⟩
  rw [OMA.Aux360355.dim_empty, WithBot.bot_add] at key
  have := OMA.Aux360355.dim_p
  rw [← key] at this
  simp at this
