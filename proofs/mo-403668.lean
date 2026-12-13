import OMAStatements.S_mo_403668
import Mathlib

-- Problem: mo-403668
-- Upstream: https://mathoverflow.net/questions/403668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_403668

open OMA.S_mo_403668 Finset

variable {n : ℕ}

noncomputable def pos (x : Config n) (j : Fin n) : Fin n :=
  ⟨(univ.filter fun i => x.val i < x.val j).card, by
    simpa using card_lt_univ_of_notMem
      (show j ∉ univ.filter (fun i => x.val i < x.val j) by simp)⟩

lemma pos_lt (x : Config n) {i j : Fin n} (h : x.val i < x.val j) :
    pos x i < pos x j := by
  rw [Fin.lt_def]
  unfold pos
  dsimp
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩
  · intro hs
    have := hs (mem_filter.mpr ⟨mem_univ i, h⟩)
    simp at this

lemma pos_inj (x : Config n) : Function.Injective (pos x) := by
  intro i j e
  rcases lt_trichotomy (x.val i) (x.val j) with h | h | h
  · exact ((pos_lt x h).ne e).elim
  · exact x.property h
  · exact ((pos_lt x h).ne e.symm).elim

end OMA.Aux_mo_403668

open OMA.S_mo_403668 OMA.Aux_mo_403668 Finset

theorem OMA.solution : type_of% @OMA.S_mo_403668.main := by
  intro n _
  let M : Matrix (Fin n) (Fin n) ℂ := 1
  refine ⟨fun x => M.submatrix id (pos x), ?_, ?_, ?_⟩
  · intro x
    let e := Equiv.ofBijective (pos x) (Finite.injective_iff_bijective.mp (pos_inj x))
    change IsUnit (M.submatrix id e).det
    rw [Matrix.det_permute', show M = 1 from rfl, Matrix.det_one, mul_one]
    exact (Equiv.Perm.sign e).isUnit.map (Int.castRingHom ℂ)
  · intro σ x
    funext i j
    apply congrArg (M i)
    apply Fin.ext
    unfold pos
    dsimp
    apply card_bij (fun k _ => σ⁻¹ k)
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
    · exact fun _ _ _ _ h => σ⁻¹.injective h
    · intro k hk
      refine ⟨σ k, ?_, by simp⟩
      simpa using hk
  · intro x
    refine ⟨⋂ i, ⋂ j, ⋂ (_ : x.val i < x.val j), {y : Config n | y.val i < y.val j},
      ?_, ?_, ?_⟩
    · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_lt
          ((continuous_apply i).comp continuous_subtype_val)
          ((continuous_apply j).comp continuous_subtype_val)
    · simp
    · intro y hy
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy
      have he : pos y = pos x := by
        funext j
        apply Fin.ext
        unfold pos
        dsimp
        apply congrArg Finset.card
        apply filter_congr
        intro i _
        refine ⟨fun h => ?_, hy i j⟩
        rcases lt_trichotomy (x.val i) (x.val j) with h' | h' | h'
        · exact h'
        · exact (h.ne (congrArg y.val (x.property h'))).elim
        · exact (h.asymm (hy j i h')).elim
      exact congrArg (M.submatrix id) he
