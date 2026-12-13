import OMAStatements.S_mo_297232
import Mathlib

-- Problem: mo-297232
-- Upstream: https://mathoverflow.net/questions/297232
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_297232

namespace OMA.Aux_mo_297232

theorem assoc (x y z : ChowGr24) :
    (x.mul y).mul z = x.mul (y.mul z) := by
  simp only [ChowGr24.mul, ChowGr24.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end OMA.Aux_mo_297232

theorem OMA.solution : type_of% @OMA.S_mo_297232.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine ⟨?_, ?_, OMA.Aux_mo_297232.assoc x y z, ?_, ?_, ?_⟩
    · simp [ChowGr24.add, add_assoc]
    · simp [ChowGr24.add, add_comm]
    · simp only [ChowGr24.mul, ChowGr24.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    · simp [schub1, ChowGr24.mul]
    · simp only [ChowGr24.mul, ChowGr24.add, ChowGr24.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨a,b,c,d,e,f⟩ h
    have ha := h ⟨1,0,0,0,0,0⟩ rfl
    have hb := h ⟨0,1,0,0,0,0⟩ rfl
    have hc := h ⟨0,0,1,0,0,0⟩ rfl
    have hd := h ⟨0,0,0,1,0,0⟩ rfl
    have he := h ⟨0,0,0,0,1,0⟩ rfl
    have hf := h ⟨0,0,0,0,0,1⟩ rfl
    simp [linearForm] at ha hb hc hd he hf
    rw [ha, hb, hc, hd, he, hf]
  · refine ⟨⟨1,1,0,0,1,1⟩, ⟨1,-1,0,0,-1,1⟩, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, ?_⟩
    intro a b ha _ h
    simp at h
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p h i j
      simp [pluckerQuadric, h, i, j]
    · intro p h i j
      simp [pluckerQuadric, h, i, j]
    · rintro ⟨a,b,c,d,e,f⟩
      simp
      grind
    · intro h
      have hh : (1 : Int) = 0 := congrArg ChowGr24.c2 h
      contradiction
    · intro h
      have hh : (1 : Int) = 0 := congrArg ChowGr24.c11 h
      contradiction
