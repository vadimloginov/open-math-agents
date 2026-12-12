import OMAStatements.S_mo_324409
import Mathlib

-- Problem: mo-324409
-- Upstream: https://mathoverflow.net/questions/324409
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_324409.main := by
  have nc (n : ℕ) (hn : 3 < n) :
      ∃ g h : alternatingGroup (Fin n), g * h ≠ h * g := by
    by_contra! h
    have := alternatingGroup.isMulCommutative_iff_card_le_three.mp
      (isMulCommutative_iff.mpr h)
    exact hn.not_ge (by simpa using this)
  refine ⟨alternatingGroup.isSimpleGroup (by simp), nc 6 (by decide),
    alternatingGroup.isSimpleGroup (by simp), nc 5 (by decide), ?_⟩
  let s := (Finset.univ : Finset (Fin 6)).erase 0
  have he : MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) =
      (alternatingGroup.ofSubtype s).range := by
    apply Subgroup.ext
    intro g
    rw [MulAction.mem_stabilizer_iff, alternatingGroup.mem_range_ofSubtype_iff]
    change g.val 0 = 0 ↔ g.val.support ⊆ s
    constructor
    · intro hg x hx
      exact Finset.mem_erase.mpr ⟨fun h => by
        subst x
        exact Equiv.Perm.mem_support.mp hx hg, Finset.mem_univ _⟩
    · intro h
      by_contra h0
      exact (Finset.mem_erase.mp (h (Equiv.Perm.mem_support.mpr h0))).1 rfl
  let e : ↥s ≃ Fin 5 := Fintype.equivOfCardEq (by
    simp [s])
  exact ⟨(MulEquiv.subgroupCongr he).trans
    ((MonoidHom.ofInjective alternatingGroup.ofSubtype_injective).symm.trans e.altCongrHom)⟩
