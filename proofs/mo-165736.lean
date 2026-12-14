import OMAStatements.S_mo_165736
import Mathlib

-- Problem: mo-165736
-- Upstream: https://mathoverflow.net/questions/165736
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_165736
namespace OMA.Aux_mo_165736

noncomputable def shear (i j : Fin 3) (h : i ≠ j) (t : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun x k := if k = j then x k + t * x i else x k
  invFun x k := if k = j then x k - t * x i else x k
  left_inv x := by ext k; by_cases e : k = j <;> simp [e, h]
  right_inv x := by ext k; by_cases e : k = j <;> simp [e, h]
  map_add' x y := by ext k; by_cases e : k = j <;> simp [e]; ring
  map_smul' c x := by ext k; by_cases e : k = j <;> simp [e]; ring

variable {D : Finset (Fin 4)} {p q : D}

lemma vary (a b : Vec) (i j : Fin 3) (h : i ≠ j)
    (hi : i.val < p.val.val) (hj : p.val.val ≤ j.val)
    (ha : ∀ t, a ∈ cut (shear i j h t) p.val)
    (hb : ∀ t, ∀ x ∈ cut (shear i j h t) q.val, pairing b x = 0)
    (hf : Finite (Fiber D p q a b)) : False := by
  let f : ℂ → Fiber D p q a b := fun t =>
    ⟨fun k => cut (shear i j h t) k.val, ⟨_, fun _ => rfl⟩, ha t, hb t⟩
  suffices Finite ℂ from not_finite ℂ
  apply Finite.of_injective f
  intro s t e
  have E : cut (shear i j h s) p.val = cut (shear i j h t) p.val :=
    congrArg (fun z : Fiber D p q a b => z.val p) e
  let v : Vec := fun k => if k = i then 1 else 0
  have hv : shear i j h s v ∈ cut (shear i j h t) p.val := by
    rw [← E]
    refine ⟨v, ?_, rfl⟩
    intro k hk
    simp [v, show k ≠ i by intro w; subst k; omega]
  obtain ⟨x, hx, ex⟩ := hv
  have ei := congrFun ex i
  have ej := congrFun ex j
  simp [shear, h, v] at ei
  simpa [shear, h.symm, v, hx j hj, ei] using ej.symm

noncomputable def u : Vec := ![0,0,1]

lemma full (g : Vec ≃ₗ[ℂ] Vec) (d : Fin 4) (hd : d.val = 3) : u ∈ cut g d := by
  refine ⟨g.symm u, ?_, g.apply_symm_apply _⟩
  intro i hi
  omega

end OMA.Aux_mo_165736
open OMA.Aux_mo_165736

theorem OMA.solution : type_of% @OMA.S_mo_165736.main := by
  intro D _ _ p q onto small
  have uu : pairing u u ≠ 0 := by simp [pairing, u, Fin.sum_univ_succ]
  have un : u ≠ 0 := by
    intro e
    apply uu
    rw [e]
    simp [pairing]
  have zu : pairing 0 u = 0 := by simp [pairing]
  have uz : pairing u 0 = 0 := by simp [pairing]
  have hp : p.val.val ≠ 0 := by
    intro e
    obtain ⟨⟨F, ⟨g, hg⟩, ha, _⟩⟩ := (onto u 0).mpr zu
    rw [hg] at ha
    obtain ⟨x, hx, ex⟩ := ha
    have xz : x = 0 := funext fun i => hx i (by omega)
    exact un (ex.symm.trans (by rw [xz, map_zero]))
  obtain ⟨⟨F, ⟨g, hg⟩, _, hb⟩⟩ := (onto 0 u).mpr uz
  have hq : q.val.val ≠ 3 := by
    intro e
    exact uu (hb u (by rw [hg]; exact full g _ e))
  have hp' : p.val.val ≠ 3 := by
    intro e
    exact uu ((onto u u).mp ⟨⟨F, ⟨g, hg⟩, by rw [hg]; exact full g _ e, hb⟩⟩)
  by_cases e : p.val.val = 1
  · refine vary (p := p) (q := q) 0 u 0 1 (by decide) (by simp [e]) (by simp [e]) ?_ ?_
      (small 0 u uz (by simp [orbitCodim, un]))
    · intro t
      exact ⟨0, fun _ _ => rfl, map_zero _⟩
    · rintro t _ ⟨x, hx, rfl⟩
      have hz := hx 2 (by change q.val.val ≤ 2; omega)
      simp [pairing, Fin.sum_univ_succ, u, shear, hz]
  · have ep : p.val.val = 2 := by omega
    let a : Vec := ![1,0,0]
    have an : a ≠ 0 := by
      intro w
      simpa [a] using congrFun w 0
    refine vary (p := p) (q := q) a 0 1 2 (by decide) (by simp [ep]) (by simp [ep]) ?_ ?_
      (small a 0 (by simp [pairing]) (by simp [orbitCodim, an]))
    · intro t
      refine ⟨a, ?_, ?_⟩
      · intro i hi
        fin_cases i <;> simp [ep, a] at hi ⊢
      · ext i
        fin_cases i <;> simp [shear, a]
    · simp [pairing]
