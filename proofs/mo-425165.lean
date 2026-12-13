import OMAStatements.S_mo_425165
import Mathlib

-- Problem: mo-425165
-- Upstream: https://mathoverflow.net/questions/425165
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_425165
open OMA.S_mo_425165

abbrev E := Fin 3 → ℝ

noncomputable def T (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := ![x 0 - t * x 1 - t^2 / 2 * x 2, x 1 + t * x 2, x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring

def L : Submodule ℝ E where
  carrier := {x | x 1 = 0 ∧ x 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp [a,b,c,d]
  smul_mem' := by
    rintro r x ⟨a,b⟩
    simp [a,b]

lemma full (W : Submodule ℝ E) (inv : ∀ t, ∀ v ∈ W, T t v ∈ W)
    (nd : IsNondegenerateOn lorentzForm W) (ne : W ≠ ⊥) : W = ⊤ := by
  have diff (x : E) (hx : x ∈ W) : ![-x 1, x 2, (0 : ℝ)] ∈ W := by
    convert W.smul_mem (1/2 : ℝ) (W.sub_mem (inv 1 x hx) (inv (-1) x hx)) using 1
    funext i
    fin_cases i <;> simp [T] <;> ring
  have ex : ∃ x ∈ W, x 2 ≠ 0 := by
    by_contra! h
    apply ne
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    have d := diff x hx
    have z := nd _ d (by
      intro u hu
      simp [lorentzForm, h x hx, h u hu])
    have e : x 1 = 0 := by simpa using congrFun z 0
    exact nd x hx (by
      intro u hu
      simp [lorentzForm, h x hx, h u hu, e])
  obtain ⟨x,hx,h⟩ := ex
  have d := diff x hx
  have dd := diff _ d
  apply top_unique
  intro y _
  let a := y 2 / x 2
  let b := (y 1 - a * x 1) / x 2
  let c := (a * x 0 - b * x 1 - y 0) / x 2
  convert W.add_mem (W.add_mem (W.smul_mem a hx) (W.smul_mem b d)) (W.smul_mem c dd) using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [c,b,a] <;> field_simp <;> ring

end OMA.Aux_mo_425165

open OMA.Aux_mo_425165 OMA.S_mo_425165

theorem OMA.solution : type_of% @OMA.S_mo_425165.main := by
  constructor
  · intro V _ _ B pos W w hw orth
    by_contra h
    exact (pos w h).ne' (orth w hw)
  refine ⟨T, ?_, ⟨?_, ?_⟩, ?_, full⟩
  · intro t x y
    simp [lorentzForm,T]
    ring
  · apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [T]
  · intro s t
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [T] <;> ring
  · refine ⟨L, ?_, ?_, ?_, ?_⟩
    · intro h
      have m : ![1,0,(0 : ℝ)] ∈ L := ⟨rfl,rfl⟩
      rw [h, Submodule.mem_bot] at m
      simpa using congrFun m 0
    · intro h
      have m : ![0,1,(0 : ℝ)] ∈ L := h.symm ▸ Submodule.mem_top
      have e : (1 : ℝ) = 0 := m.1
      exact one_ne_zero e
    · rintro t v ⟨a,b⟩
      exact ⟨by simp [T,a,b], b⟩
    · rintro v ⟨a,b⟩
      simp [lorentzForm,b,a]
