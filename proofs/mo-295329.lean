import OMAStatements.S_mo_295329
import Mathlib

-- Problem: mo-295329
-- Upstream: https://mathoverflow.net/questions/295329
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_295329.main := by
  intro G Ω _ _ _ _ _ B hB block
  classical
  let T := fun g : G => B.image (g • ·)
  have cover (x : Ω) : ∃ g : G, x ∈ T g := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G b x
    exact ⟨g, Finset.mem_image.mpr ⟨b, hb, hg⟩⟩
  have pair (g h : G) : T g = T h ∨ Disjoint (T g) (T h) := by
    rcases block (h⁻¹ * g) with he | hd
    · left
      have e := congrArg (fun S : Finset Ω => S.image (h • ·)) he
      simpa [T, Finset.image_image, Function.comp_def, mul_smul] using e
    · right
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hy
      apply Finset.disjoint_left.mp hd _ hb
      exact Finset.mem_image.mpr ⟨a, ha, by rw [mul_smul, ← eb, inv_smul_smul]⟩
  have size (g : G) : (T g).card = B.card :=
    Finset.card_image_of_injective _ (MulAction.toPerm g).injective
  refine ⟨cover, pair, size, ?_⟩
  let F := (Set.range T).toFinset
  have pd : (F : Set (Finset Ω)).PairwiseDisjoint id := by
    intro A hA C hC ne
    obtain ⟨g, rfl⟩ := Set.mem_toFinset.mp (show A ∈ F from hA)
    obtain ⟨h, rfl⟩ := Set.mem_toFinset.mp (show C ∈ F from hC)
    exact (pair g h).resolve_left ne
  have allU : F.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨g, hg⟩ := cover x
    exact Finset.mem_biUnion.mpr ⟨T g, Set.mem_toFinset.mpr ⟨g, rfl⟩, hg⟩
  rw [← Finset.card_univ, ← allU, Finset.card_biUnion pd]
  apply Finset.dvd_sum
  intro A hA
  obtain ⟨g, rfl⟩ := Set.mem_toFinset.mp hA
  exact dvd_of_eq (size g).symm
