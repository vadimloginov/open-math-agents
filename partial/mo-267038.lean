import OMAStatements.S_mo_267038
-- ID: mo-267038
-- UTC: 2026-12-26T12:48:59Z
-- SHA: b2e0813a0e96b41520f949767802ba764a1de428
-- Model: GPT-6
-- Exact cover certificate with n^4 bits. A polynomial-time TM2 implementation
-- of verification (including decoding and graph checks) and NP-hardness remain.
open OMA.S_mo_267038

theorem OMA.partial_1 {n : ℕ} (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)) :
    Extends G paths ↔ ∃ w : (Fin 4 → Fin n) → Bool,
      (∀ a ∈ paths, w a = true) ∧
      (∀ a, w a = true → IsPath G a) ∧
      (∀ e ∈ G.edgeSet, ∃ a, w a = true ∧ e ∈ pathEdges a ∧
        ∀ b, w b = true → e ∈ pathEdges b → pathEdges b = pathEdges a) := by
  classical
  constructor
  · rintro ⟨parts, hp, hv, he⟩
    refine ⟨fun a => decide (IsPath G a ∧ pathEdges a ∈ parts), ?_, ?_, ?_⟩
    · exact fun a ha => decide_eq_true (hp a ha)
    · exact fun a ha => (of_decide_eq_true ha).1
    intro e hg
    obtain ⟨P, ⟨hP, hm⟩, hu⟩ := he e hg
    obtain ⟨a, ha, rfl⟩ := hv P hP
    refine ⟨a, decide_eq_true ⟨ha, hP⟩, hm, ?_⟩
    exact fun b hb hbe => hu _ ⟨(of_decide_eq_true hb).2, hbe⟩
  · rintro ⟨w, hp, hv, he⟩
    let s := Finset.univ.filter fun a => w a = true
    have mem (a) : a ∈ s ↔ w a = true := by simp [s]
    refine ⟨s.image pathEdges, ?_, ?_, ?_⟩
    · intro a ha
      exact ⟨hv a (hp a ha), Finset.mem_image_of_mem _ ((mem a).mpr (hp a ha))⟩
    · intro P hP
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨a, hv a ((mem a).mp ha), rfl⟩
    intro e hg
    obtain ⟨a, ha, hm, hu⟩ := he e hg
    refine ⟨pathEdges a, ⟨Finset.mem_image_of_mem _ ((mem a).mpr ha), hm⟩, ?_⟩
    rintro P ⟨hP, hpe⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact hu b ((mem b).mp hb) hpe
