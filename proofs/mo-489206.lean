import OMAStatements.S_mo_489206
import Mathlib

-- Problem: mo-489206
-- Upstream: https://mathoverflow.net/questions/489206
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H_mo_489206
open OMA.S_mo_489206
variable {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ)
theorem frame_iff {M : Type} [AddCommGroup M] [Module R M] (B : Submodule R M)
    (p : M →ₗ[R] B) (hp : ∀ y : B, p y = y) (d : ℕ) (U : Submodule R B) :
    Frame R d U ↔ Frame R d (U.map B.subtype) := by
  constructor
  · rintro ⟨u, q, h1, h2⟩
    refine ⟨B.subtype ∘ₗ u, q ∘ₗ p, fun x => by simp [hp, h1], fun y => ?_⟩
    simp only [Submodule.mem_map, h2, LinearMap.comp_apply]
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨u x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨u, q, h1, h2⟩
    have hm : ∀ x, u x ∈ B := by
      intro x
      obtain ⟨z, -, hz⟩ := (Submodule.mem_map).1 ((h2 (u x)).2 ⟨x, rfl⟩)
      rw [← hz]; exact z.2
    refine ⟨LinearMap.codRestrict B u hm, q ∘ₗ B.subtype, fun x => by simp [h1], fun y => ?_⟩
    have := h2 (B.subtype y)
    have e : y ∈ U ↔ B.subtype y ∈ U.map B.subtype := by
      constructor
      · intro hy; exact Submodule.mem_map.2 ⟨y, hy, rfl⟩
      · intro hy
        obtain ⟨z, hz, he⟩ := Submodule.mem_map.1 hy
        rw [← B.injective_subtype he]; exact hz
    rw [e, this]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩

noncomputable def proj (i : Node n) : V R a →ₗ[R] block R a i where
  toFun x := ⟨fun t => if i.l ≤ t ∧ t ≤ i.r then x t else 0, fun t ht => by simp [ht]⟩
  map_add' x y := by
    apply Subtype.ext; funext t; by_cases h : i.l ≤ t ∧ t ≤ i.r <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext; funext t; by_cases h : i.l ≤ t ∧ t ≤ i.r <;> simp [h]

theorem proj_id (i : Node n) (y : block R a i) : proj R a i y = y := by
  apply Subtype.ext; funext t
  by_cases h : i.l ≤ t ∧ t ≤ i.r
  · simp [proj, h]
  · simp [proj, h, y.2 t h]

theorem part1 (U : Diagram R a) : QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
  have hf : ∀ i, Frame R (size a i) (U i) ↔ Frame R (size a i) (ambient R a U i) :=
    fun i => frame_iff R (block R a i) (proj R a i) (proj_id R a i) _ (U i)
  have ha : ∀ i j (h : Arrow i j), (∀ x, x ∈ U i → arrowMap R a h x ∈ U j) ↔
      ambient R a U i ≤ ambient R a U j := by
    intro i j h
    constructor
    · intro H y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
      exact Submodule.mem_map.2 ⟨_, H x hx, rfl⟩
    · intro H x hx
      have := H (Submodule.mem_map.2 ⟨x, hx, rfl⟩)
      obtain ⟨z, hz, he⟩ := Submodule.mem_map.1 this
      have : z = arrowMap R a h x := Subtype.ext he
      rw [← this]; exact hz
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (hf i).1 (h1 i), fun i j h => (ha i j h).1 (h2 i j h), ?_, ?_⟩
    · intro i _ x hx t ht
      obtain ⟨z, -, rfl⟩ := Submodule.mem_map.1 hx
      exact z.2 t (fun h => absurd h.2 (not_le.2 ht))
    · intro i _ x hx t ht
      obtain ⟨z, -, rfl⟩ := Submodule.mem_map.1 hx
      exact z.2 t (fun h => absurd h.1 (not_le.2 ht))
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨fun i => (hf i).2 (h1 i), fun i j h => (ha i j h).2 (h2 i j h)⟩

theorem le_block (W : Node n → Submodule R (V R a)) (hW : ArrayLocus R a W) (i : Node n) :
    W i ≤ block R a i := by
  obtain ⟨-, h2, h3, h4⟩ := hW
  intro x hx t ht
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.r.2
  by_cases hr : i.r < t
  · let j : Node n := ⟨⟨0, hn⟩, i.r, lt_of_le_of_lt (Fin.le_def.2 (Nat.zero_le _)) i.lt⟩
    exact h3 j rfl x (h2 i j ⟨Fin.le_def.2 (Nat.zero_le _), le_rfl⟩ hx) t hr
  · have hl : t < i.l := by
      by_contra hc; exact ht ⟨not_lt.1 hc, not_lt.1 hr⟩
    let j : Node n := ⟨i.l, ⟨n - 1, by omega⟩, by
      have := i.lt; have := i.r.2; rw [Fin.lt_def] at *; simp; omega⟩
    exact h4 j (by simp [j]; omega) x (h2 i j ⟨le_rfl, by rw [Fin.le_def]; simp [j]; omega⟩ hx) t hl
end OMA.H_mo_489206

theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  intro n R _ a
  refine ⟨OMA.H_mo_489206.part1 R a, fun W hW => ?_⟩
  have hamb : OMA.S_mo_489206.ambient R a (fun i => (W i).comap (OMA.S_mo_489206.block R a i).subtype) = W := by
    funext i
    simp only [OMA.S_mo_489206.ambient, Submodule.map_comap_subtype]
    exact inf_eq_right.2 (OMA.H_mo_489206.le_block R a W hW i)
  refine ⟨_, ⟨(OMA.H_mo_489206.part1 R a _).2 (by rw [hamb]; exact hW), hamb⟩, ?_⟩
  rintro U ⟨-, hU⟩
  funext i
  apply Submodule.map_injective_of_injective (OMA.S_mo_489206.block R a i).injective_subtype
  have := congrFun (hU.trans hamb.symm) i
  exact this
