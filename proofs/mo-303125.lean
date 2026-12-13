import OMAStatements.S_mo_303125
import Mathlib

-- Problem: mo-303125
-- Upstream: https://mathoverflow.net/questions/303125
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_303125
namespace OMA.Aux_mo_303125

def build {n : ℕ} (T : RealTorus n) (u : Fin n → ℤ) : DeligneHom T where
  map x i := x 0 * u i + x 1 * T.sigma u i
  map_add x y i := by grind only
  map_smul c x i := by grind only
  map_sigma x i := by
    rw [T.sigma_add, T.sigma_smul, T.sigma_smul, T.sigma_invol]
    exact Int.add_comm _ _

lemma expandMap {m : ℕ} (h : DeligneHom (anisotropicTorus m)) (x : Fin 2 → ℤ) (i : Fin m) :
    h.map x i = x 0 * hodgeCochar h i + x 1 * (-hodgeCochar h i) := by
  let e : Fin 2 → ℤ := fun j => if j.val = 0 then 1 else 0
  have hx : (fun j => x 0 * e j + x 1 * deligneTorus.sigma e j) = x := by
    funext j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> simp [e, deligneTorus]
  have H := h.map_add (fun j => x 0 * e j) (fun j => x 1 * deligneTorus.sigma e j) i
  rw [hx, h.map_smul, h.map_smul, h.map_sigma] at H
  exact H

lemma liftMap {n m : ℕ} {T : RealTorus n} (p : RealTorusHom T (anisotropicTorus m))
    (h : DeligneHom (anisotropicTorus m)) (u : Fin n → ℤ)
    (hu : ∀ i, p.map u i = hodgeCochar h i) : LiftsHom p h (build T u) := by
  intro x i
  simp only [build, p.map_add, p.map_smul, p.map_sigma, anisotropicTorus]
  rw [expandMap, hu]

lemma square (a : ℤ) : 0 ≤ a * a ∧ (a ≠ 0 → 0 < a * a) := by
  by_cases h : a = 0
  · simp [h]
  have hp : 0 < a * a := by
    by_cases ha : 0 < a
    · exact Int.mul_pos ha ha
    · have hn : a < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg hn hn
  omega

lemma squares (X : Fin 3 → ℤ) (hx : ∃ i, X i ≠ 0) :
    0 < X 0 * X 0 + X 1 * X 1 + X 2 * X 2 := by
  obtain ⟨i, hi⟩ := hx
  have h0 := square (X 0)
  have h1 := square (X 1)
  have h2 := square (X 2)
  have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases he with rfl | rfl | rfl <;> omega

lemma cartan : IsCartanInvolution3 sl2Bracket sl2CartanInv := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y i
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> simp [sl2CartanInv] <;> omega
  · intro X Y i
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> simp [sl2CartanInv, sl2Bracket] <;> grind only
  · intro X i
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> simp [sl2CartanInv]
  · intro X hx
    have H := squares X hx
    have eq : OMA.S_mo_303125.killingForm sl2Bracket X (sl2CartanInv X) =
        -4 * (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) - 4 * (X 0 * X 0) := by
      simp +decide [OMA.S_mo_303125.killingForm, sl2Bracket, sl2CartanInv, basis3]
      grind only
    rw [eq]
    have h0 := square (X 0)
    omega

lemma compact : IsCompactLieAlg3 so3Bracket := by
  intro X hx
  have H := squares X hx
  have eq : OMA.S_mo_303125.killingForm so3Bracket X X =
      -2 * (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) := by
    simp +decide [OMA.S_mo_303125.killingForm, so3Bracket, basis3]
    grind only
  rw [eq]
  omega

end OMA.Aux_mo_303125

open OMA.Aux_mo_303125

theorem OMA.solution : type_of% @OMA.S_mo_303125.main := by
  refine ⟨?_, ⟨?_, cartan, ?_, compact⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n m T p h roots
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨hodgeCochar g, hg _⟩
    · rintro ⟨u, hu⟩
      exact ⟨_, liftMap p h u hu⟩
    · intro g hg
      constructor
      · intro i
        unfold weightCochar
        rw [hg, expandMap]
        grind only
      · intro a _
        apply congrArg a
        exact funext (hg _)
  · intro a ha
    simp only [a1Roots, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide
  · intro hc
    exact (by decide : ¬ OMA.S_mo_303125.killingForm sl2Bracket (basis3 0) (basis3 0) < 0)
      (hc _ ⟨0, by decide⟩)
  · rintro ⟨g, hg⟩
    have H := hg (fun i => if i.val = 0 then 1 else 0) 0
    change 2 * hodgeCochar g 0 = 1 at H
    omega
  · intro g hg x i
    unfold sl2Torus at g
    have H := hg (fun v => v 0) (by simp [a1Roots])
    change 2 * hodgeCochar g 0 = -1 ∨ 2 * hodgeCochar g 0 = 0 ∨
      2 * hodgeCochar g 0 = 1 at H
    have hz : hodgeCochar g 0 = 0 := by omega
    have he : i = 0 := by omega
    subst i
    rw [expandMap g x]
    simp [hz]
  · let g : DeligneHom gl2Torus :=
      { map := id
        map_add := fun _ _ _ => rfl
        map_smul := fun _ _ _ => rfl
        map_sigma := by
          intro x i
          have he : i = 0 ∨ i = 1 := by omega
          rcases he with rfl | rfl <;> rfl }
    refine ⟨g, ?_, ?_, 0, by exact Int.one_ne_zero⟩
    · intro x i
      have he : i = 0 := by omega
      subst i
      rfl
    · intro i
      have he : i = 0 := by omega
      subst i
      rfl
  · intro m h
    let u : Fin (m + m) → ℤ := fun i =>
      if hi : i.val < m then hodgeCochar h ⟨i.val, hi⟩ else 0
    refine ⟨_, liftMap (resWeilProj m) h u ?_⟩
    intro i
    have hn : ¬ i.val + m < m := by omega
    simp [resWeilProj, u, i.isLt, hn]
