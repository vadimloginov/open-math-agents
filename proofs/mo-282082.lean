import OMAStatements.S_mo_282082
import Mathlib

-- Problem: mo-282082
-- Upstream: https://mathoverflow.net/questions/282082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_282082
open OMA.S_mo_282082

def rep : Bool × Bool → Mat
  | (false, false) => 1
  | (true, false) => !![1, 0; 0, -1]
  | (false, true) => !![0, 1; 1, 0]
  | (true, true) => !![0, 1; -1, 0]

theorem prod (a b c d : Bool) :
    rep (a,b) * rep (c,d) =
      (↑(if b && c then (-1 : ℂˣ) else 1) : ℂ) • rep (a ^^ c, b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem irr (W : Submodule ℂ Vec)
    (inv : ∀ g : LorentzPlane, ∀ v ∈ W, (rep g.2).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : ∀ v ∈ W, v 0 = 0
  · left
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    funext i
    fin_cases i
    · exact h v hv
    · simpa [rep, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        h _ (inv (0,false,true) v hv)
  right
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  have he : (![1,0] : Vec) ∈ W := by
    have e := W.smul_mem ((2 * v 0)⁻¹) (W.add_mem hv (inv (0,true,false) v hv))
    convert e using 1
    funext i
    fin_cases i <;> simp [rep, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  have hf : (![0,1] : Vec) ∈ W := by
    convert inv (0,false,true) _ he using 1
    funext i
    fin_cases i <;> simp [rep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  apply eq_top_iff.mpr
  intro w _
  convert W.add_mem (W.smul_mem (w 0) he) (W.smul_mem (w 1) hf) using 1
  funext i
  fin_cases i <;> simp

end OMA.Aux_mo_282082

open OMA.Aux_mo_282082 OMA.S_mo_282082 in
theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  refine ⟨fun g => rep g.2, (continuous_of_discreteTopology (f := rep)).comp continuous_snd,
    ?_, rfl, ?_, fun _ => rfl, irr, ?_⟩
  · rintro ⟨t,a,b⟩
    cases a <;> cases b <;> norm_num [rep, Matrix.det_fin_two]
  · rintro ⟨t,a,b⟩ ⟨u,c,d⟩
    exact ⟨_, prod a b c d⟩
  · rintro ⟨c,h⟩
    let x : LorentzPlane := (0,true,false)
    let y : LorentzPlane := (0,false,true)
    have e : lorentzMul x y = lorentzMul y x := by simp [lorentzMul,x,y]
    have p := h x y
    rw [e, ← h y x] at p
    have q := congrArg (fun M : Mat => M 0 1) p
    simp [Matrix.mul_apply, Fin.sum_univ_two, x, y, rep] at q
    have z : (c x : ℂ) * (c y : ℂ) = 0 := by
      change (c (0,true,false) : ℂ) * (c (0,false,true) : ℂ) = 0
      linear_combination q / 2
    exact mul_ne_zero (c x).ne_zero (c y).ne_zero z
