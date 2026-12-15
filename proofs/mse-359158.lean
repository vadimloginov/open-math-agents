import OMAStatements.S_mse_359158
import Mathlib

-- Problem: mse-359158
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mse_359158
open OMA.S_mse_359158

variable {A : Type} [AddCommGroup A]

lemma orient (g : Nat) (f : Nat → A) : orientCoboundary g f = 0 := by
  unfold orientCoboundary
  induction g with
  | zero => rfl
  | succ n ih => rw [addSum, ih]; abel

lemma first (n : Nat) (x : A) :
    addSum (fun i => if i = 0 then x else 0) (n + 1) = x := by
  induction n with
  | zero => simp [addSum]
  | succ n ih => rw [addSum, ih]; simp

lemma twice (n : Nat) (f : Nat → A) :
    nonOrientCoboundary n f = addSum f n + addSum f n := by
  unfold nonOrientCoboundary
  induction n with
  | zero => simp [addSum]
  | succ n ih => rw [addSum, ih, addSum]; abel

lemma criterion (c : Nat) (hc : 1 ≤ c) (x y : A) :
    NonOrientBundleEq A c x y ↔ ∃ z, x - y = z + z := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨addSum f c, hf.trans (twice c f)⟩
  · rintro ⟨z, hz⟩
    cases c with
    | zero => omega
    | succ n =>
      refine ⟨fun i => if i = 0 then z else 0, ?_⟩
      rw [twice, first, hz]

lemma conjugate {Q : Type} [Group Q] (a b a' b' : Nat → Q) (q : Q) (g : Nat)
    (h : ∀ i, i < g → a' i = q * a i * q⁻¹ ∧ b' i = q * b i * q⁻¹) :
    surfaceCommProd a' b' g = q * surfaceCommProd a b g * q⁻¹ := by
  induction g with
  | zero => simp [surfaceCommProd]
  | succ n ih =>
    obtain ⟨ha, hb⟩ := h n (Nat.lt_succ_self n)
    rw [surfaceCommProd, surfaceCommProd, ih (fun i hi => h i (by omega)), ha, hb]
    group

end OMA.Aux_mse_359158

open OMA.S_mse_359158 OMA.Aux_mse_359158

theorem OMA.solution : type_of% @OMA.S_mse_359158.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ g
    have e (x y : A) : OrientBundleEq A g x y ↔ x = y := by
      simp [OrientBundleEq, orient, sub_eq_zero]
    exact ⟨e, fun h x => (e x 0).mpr (h x)⟩
  · intro A _ c hc
    simp only [criterion c hc]
    refine ⟨fun _ _ => trivial, fun x => ⟨0, by simp⟩, ?_, ?_, fun h x => h _⟩
    · rintro x y ⟨z, hz⟩
      exact ⟨-z, by rw [← neg_sub x y, hz]; abel⟩
    · rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨u + v, ?_⟩
      rw [← sub_add_sub_cancel x y z, hu, hv]
      abel
  · intro c hc
    simp only [criterion c hc]
    constructor
    · intro z
      by_cases h : z % 2 = 0
      · exact Or.inl ⟨z / 2, by omega⟩
      · exact Or.inr ⟨z / 2, by omega⟩
    · rintro ⟨z, hz⟩
      omega
  · intro A _ g k hk x y
    cases k with
    | zero => omega
    | succ n =>
      refine ⟨fun i => if i = 2 * g then x - y else 0, ?_⟩
      simp [puncCoboundary, orient, first]
  · intro Q _ g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      exact ⟨1, by simp⟩
    · rintro a b a' b' ⟨q, h⟩
      refine ⟨q⁻¹, fun i hi => ?_⟩
      rw [(h i hi).1, (h i hi).2]
      constructor <;> group
    · rintro a b a' b' a'' b'' ⟨q, h⟩ ⟨r, k⟩
      refine ⟨r * q, fun i hi => ?_⟩
      rw [(k i hi).1, (k i hi).2, (h i hi).1, (h i hi).2]
      constructor <;> group
    · rintro a b a' b' ha ⟨q, h⟩
      unfold IsSurfaceRep at *
      rw [conjugate a b a' b' q g h, ha]
      simp
    · rintro rfl a b a' b'
      exact ⟨rfl, 1, by simp⟩
    · intro comm
      have triv (q x : Q) : q * x * q⁻¹ = x := by rw [comm q x]; simp
      constructor
      · intro a b
        unfold IsSurfaceRep
        induction g with
        | zero => rfl
        | succ n ih => rw [surfaceCommProd, ih, triv]; simp
      · intro a b a' b'
        simp [SurfaceRepConj, triv]
