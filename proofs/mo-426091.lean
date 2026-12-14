import OMAStatements.S_mo_426091
import Mathlib

-- Problem: mo-426091
-- Upstream: https://mathoverflow.net/questions/426091
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_426091
open OMA.S_mo_426091

theorem lattice {K : Type} [CommRing K] (r : FieldOrder K) :
    Nonempty (LatticeOps r) := by
  classical
  have total (a b : K) : r.le a b ∨ r.le b a := by
    by_cases h : r.lt b a
    · exact Or.inr fun g => r.irrefl b (r.trans h g)
    · exact Or.inl h
  have tr {a b c : K} (h : r.le a b) (g : r.le b c) : r.le a c := by
    intro e
    exact (r.cotrans e b).elim g h
  refine ⟨⟨fun a b => if r.le a b then a else b,
    fun a b => if r.le a b then b else a, ?_, ?_⟩⟩
  · intro a b z
    split
    · next h => exact ⟨fun e => ⟨e, tr e h⟩, And.left⟩
    · next h => exact ⟨fun e => ⟨tr e ((total a b).resolve_left h), e⟩, And.right⟩
  · intro a b z
    split
    · next h => exact ⟨fun e => ⟨tr h e, e⟩, And.right⟩
    · next h => exact ⟨fun e => ⟨e, tr ((total a b).resolve_left h) e⟩, And.left⟩

noncomputable def ratOrder : FieldOrder ℚ where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  cotrans := fun h x => (lt_or_ge _ x).imp_right fun e => lt_of_le_of_lt e h
  tight := fun h g => le_antisymm (le_of_not_gt g) (le_of_not_gt h)
  zero_lt_one := zero_lt_one
  add_pos := add_pos
  mul_pos := mul_pos
  inverse := fun a h => ⟨a⁻¹, mul_inv_cancel₀ (h.elim ne_of_lt ne_of_gt)⟩

end OMA.Aux_mo_426091

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := by
  intro h
  obtain ⟨s, _, _, hn⟩ := h.1 ℚ OMA.Aux_mo_426091.ratOrder
    (OMA.Aux_mo_426091.lattice _)
  exact hn (OMA.Aux_mo_426091.lattice s)
