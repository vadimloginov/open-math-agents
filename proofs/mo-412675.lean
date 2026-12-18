import OMAStatements.S_mo_412675
import Mathlib

-- Problem: mo-412675
-- Upstream: https://mathoverflow.net/questions/412675
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_412675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412675.main) := by
  intro h
  have himg1 : (fun x : ℝ => x) '' cube = Set.Icc 0 1 := by simp [cube]
  have himg2 : (fun x : ℝ => x + 1) '' cube = Set.Icc 1 2 := by
    simp only [cube, Set.image_add_const_Icc]; norm_num
  have himgo1 : (fun x : ℝ => x) '' cubeInterior = Set.Ioo 0 1 := by simp [cubeInterior]
  have himgo2 : (fun x : ℝ => x + 1) '' cubeInterior = Set.Ioo 1 2 := by
    simp only [cubeInterior, Set.image_add_const_Ioo]; norm_num
  have hd1 : deriv (fun x : ℝ => x) = fun _ => 1 := by funext x; simp
  have hd2 : deriv (fun x : ℝ => x + 1) = fun _ => 1 := by funext x; simp
  have hint : Set.Icc (0:ℝ) 1 ∩ Set.Icc 1 2 = {1} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, _⟩; linarith
    · rintro rfl; norm_num
  have hdis : Disjoint (Set.Ioo (0:ℝ) 1) (Set.Ioo 1 2) :=
    Set.disjoint_left.2 fun x h1 h2 => by
      simp only [Set.mem_Ioo] at h1 h2; linarith [h1.2, h2.1]
  have emb1 : Topology.IsEmbedding (fun t : cubeInterior => (fun x : ℝ => x) t) :=
    Topology.IsEmbedding.subtypeVal
  have emb2 : Topology.IsEmbedding (fun t : cubeInterior => (fun x : ℝ => x + 1) t) :=
    (Homeomorph.addRight (1:ℝ)).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have adm : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      admissible [(a, fun x : ℝ => x), (b, fun x : ℝ => x + 1)] := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨ha, contDiff_id.contDiffOn, emb1, by intro t _; rw [hd1]; norm_num⟩
      · exact ⟨hb, (contDiff_id.add contDiff_const).contDiffOn, emb2,
          by intro t _; rw [hd2]; norm_num⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨?_, Or.inr (Or.inr ⟨by norm_num, ?_⟩)⟩, by simp⟩
      · rw [himgo1, himgo2]; exact hdis
      · rw [himg1, himg2]; norm_num [hint]
  obtain ⟨ε, hε, hω⟩ := h _ _ (adm 1 1 (Or.inl rfl) (Or.inl rfl))
    (adm 1 (-1) (Or.inl rfl) (Or.inr rfl)) (by ext x; simp [imageSet])
  have := hω (fun _ => 1) contDiff_const
  simp [chainIntegral, hd1, hd2] at this
