import OMAStatements.S_mo_244054
import Mathlib

-- Problem: mo-244054
-- Upstream: https://mathoverflow.net/questions/244054
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux244054
open OMA.S_mo_244054

variable {ι : Type}

lemma grad_add (pos : ι → ℝ × ℝ) (t : ι × ι × ι) (u v : ι → ℝ) :
    grad pos t (u + v) = grad pos t u + grad pos t v := by
  simp only [grad, Pi.add_apply, Prod.mk_add_mk]
  congr 1 <;> ring

lemma grad_smul (pos : ι → ℝ × ℝ) (t : ι × ι × ι) (c : ℝ) (u : ι → ℝ) :
    grad pos t (c • u) = c • grad pos t u := by
  simp only [grad, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

lemma stiff_comm (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι)) (u v : ι → ℝ) :
    stiff pos tris u v = stiff pos tris v u := by
  unfold stiff
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma stiff_add_left (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι)) (u u' v : ι → ℝ) :
    stiff pos tris (u + u') v = stiff pos tris u v + stiff pos tris u' v := by
  unfold stiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [grad_add]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma stiff_smul_left (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι)) (c : ℝ) (u v : ι → ℝ) :
    stiff pos tris (c • u) v = c * stiff pos tris u v := by
  unfold stiff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [grad_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

noncomputable def B (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι)) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (stiff pos tris)
    (fun u u' v => stiff_add_left pos tris u u' v)
    (fun c u v => by rw [stiff_smul_left]; rfl)
    (fun u v v' => by
      rw [stiff_comm, stiff_add_left, stiff_comm pos tris v u, stiff_comm pos tris v' u])
    (fun c u v => by
      rw [stiff_comm, stiff_smul_left, stiff_comm pos tris v u]; rfl)

lemma B_apply (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι)) (u v : ι → ℝ) :
    B pos tris u v = stiff pos tris u v := rfl

lemma const_on_tri (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι))
    (hdet : ∀ t ∈ tris, det3 pos t ≠ 0) (v : ι → ℝ) (h0 : stiff pos tris v v = 0) :
    ∀ t ∈ tris, v t.2.1 = v t.1 ∧ v t.2.2 = v t.1 := by
  intro t ht
  have hd := hdet t ht
  unfold stiff at h0
  have hnn : ∀ s ∈ tris, 0 ≤ (|det3 pos s| / 2) *
      ((grad pos s v).1 * (grad pos s v).1 + (grad pos s v).2 * (grad pos s v).2) := by
    intro s _
    have := abs_nonneg (det3 pos s)
    have := mul_self_nonneg (grad pos s v).1
    have := mul_self_nonneg (grad pos s v).2
    positivity
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 t ht
  have hpos : 0 < |det3 pos t| / 2 := by have := abs_pos.2 hd; positivity
  have hs : (grad pos t v).1 * (grad pos t v).1 + (grad pos t v).2 * (grad pos t v).2 = 0 := by
    rcases mul_eq_zero.1 ht0 with h | h
    · exact absurd h hpos.ne'
    · exact h
  have h1 : (grad pos t v).1 = 0 := by nlinarith [mul_self_nonneg (grad pos t v).1, mul_self_nonneg (grad pos t v).2]
  have h2 : (grad pos t v).2 = 0 := by nlinarith [mul_self_nonneg (grad pos t v).1, mul_self_nonneg (grad pos t v).2]
  simp only [grad] at h1 h2
  rw [div_eq_zero_iff] at h1 h2
  have h1' := h1.resolve_right hd
  have h2' := h2.resolve_right hd
  unfold det3 at hd
  constructor
  · have : (v t.2.1 - v t.1) * (((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
      - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2)) = 0 := by
      linear_combination ((pos t.2.1).1 - (pos t.1).1) * h1' + ((pos t.2.1).2 - (pos t.1).2) * h2'
    have := (mul_eq_zero.1 this).resolve_right hd
    linarith
  · have : (v t.2.2 - v t.1) * (((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
      - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2)) = 0 := by
      linear_combination ((pos t.2.2).1 - (pos t.1).1) * h1' + ((pos t.2.2).2 - (pos t.1).2) * h2'
    have := (mul_eq_zero.1 this).resolve_right hd
    linarith

lemma definite (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι))
    (hdet : ∀ t ∈ tris, det3 pos t ≠ 0)
    (hconn : ∀ i j : ι, Relation.ReflTransGen
        (fun x y : ι => ∃ t ∈ tris, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ∧
          (y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)) i j)
    (D : Finset ι) (hD : D.Nonempty) (v : ι → ℝ) (hv : ∀ i ∈ D, v i = 0)
    (h0 : stiff pos tris v v = 0) : v = 0 := by
  have hc := const_on_tri pos tris hdet v h0
  have key : ∀ i j : ι, v i = v j := by
    intro i j
    induction hconn i j with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨t, ht, hx, hy⟩ := hstep
      obtain ⟨e1, e2⟩ := hc t ht
      rw [ih]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [e1, e2]
  obtain ⟨d, hd⟩ := hD
  funext i
  rw [key i d, hv d hd]; rfl

end OMA.Aux244054

open OMA.S_mo_244054 OMA.Aux244054 in
theorem OMA.solution : type_of% @OMA.S_mo_244054.main := by
  classical
  intro ι _ pos tris hdet _ hconn D hD g ℓ
  let V0 : Submodule ℝ (ι → ℝ) :=
    { carrier := {v | ∀ i ∈ D, v i = 0}
      add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c a ha i hi => by simp [ha i hi] }
  have hV0 : ∀ v : ι → ℝ, v ∈ V0 ↔ ∀ i ∈ D, v i = 0 := fun v => Iff.rfl
  let A : V0 →ₗ[ℝ] Module.Dual ℝ V0 := V0.subtype.dualMap ∘ₗ B pos tris ∘ₗ V0.subtype
  have hA : ∀ w v : V0, A w v = stiff pos tris w.1 v.1 := fun w v => rfl
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h0 : stiff pos tris w.1 w.1 = 0 := by rw [← hA, hw]; rfl
    exact Subtype.ext (definite pos tris hdet hconn D hD w.1 w.2 h0)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := V0)).symm).1 hinj
  let u₀ : ι → ℝ := fun i => if i ∈ D then g i else 0
  obtain ⟨w, hw⟩ := hsurj (V0.subtype.dualMap (ℓ - B pos tris u₀))
  refine ⟨u₀ + w.1, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have := w.2 i hi
    simp [u₀, hi, this]
  · intro v hv
    have := congrArg (fun f => f ⟨v, hv⟩) hw
    simp only [hA] at this
    rw [stiff_add_left, this]
    simp [B_apply]
  · rintro u' ⟨hu1, hu2⟩
    have hmem : u' - (u₀ + w.1) ∈ V0 := by
      intro i hi
      have := w.2 i hi
      simp [u₀, hi, this, hu1 i hi]
    have h0 : stiff pos tris (u' - (u₀ + w.1)) (u' - (u₀ + w.1)) = 0 := by
      have e1 := hu2 _ hmem
      have e2 : stiff pos tris (u₀ + w.1) (u' - (u₀ + w.1)) = ℓ (u' - (u₀ + w.1)) := by
        have := congrArg (fun f => f ⟨_, hmem⟩) hw
        simp only [hA] at this
        rw [stiff_add_left, this]
        simp [B_apply]
      have e3 : stiff pos tris (u' - (u₀ + w.1)) (u' - (u₀ + w.1))
          = stiff pos tris u' (u' - (u₀ + w.1)) - stiff pos tris (u₀ + w.1) (u' - (u₀ + w.1)) := by
        exact LinearMap.map_sub₂ (B pos tris) u' (u₀ + w.1) (u' - (u₀ + w.1))
      rw [e3, e1, e2, sub_self]
    have := definite pos tris hdet hconn D hD _ hmem h0
    exact sub_eq_zero.1 this
