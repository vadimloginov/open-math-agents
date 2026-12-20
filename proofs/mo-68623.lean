import OMAStatements.S_mo_68623
import Mathlib

-- Problem: mo-68623
-- Upstream: https://mathoverflow.net/questions/68623
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_68623 in
theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  have hsup : ∀ a : ℤ, leftChart ⊔ rightChart a = Finsupp.supported ℂ ℂ (Set.Ici 0 ∪ Set.Iic a) := by
    intro a; unfold leftChart rightChart; rw [Finsupp.supported_union]
  have key : ∀ a : ℤ, Nontrivial (H1 a) ↔ a ≤ -2 := by
    intro a
    constructor
    · intro h; by_contra hc
      obtain ⟨u, v, huv⟩ := h
      apply huv
      have hall : ∀ y : H1 a, y = 0 := by
        intro y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Submodule.Quotient.mk_eq_zero, hsup, Finsupp.mem_supported]
        intro i _
        simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic]; omega
      rw [hall u, hall v]
    · intro h
      refine nontrivial_of_ne (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ))) 0 ?_
      intro h0
      rw [Submodule.Quotient.mk_eq_zero, hsup] at h0
      have this := h0
      have h7 := (Finsupp.mem_supported' _ _).mp this (-1)
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Finsupp.single_eq_same] at h7
      exact one_ne_zero (h7 (by omega))
  refine ⟨?_, ?_, key, ?_⟩
  · intro V _ d val hd hv h3
    classical
    have hne : ∃ w, d w ≠ 0 := by
      by_contra hc; simp only [not_exists, not_not] at hc; simp [hc] at hd
    obtain ⟨w, hw⟩ := hne
    have hz : ∀ v ∈ Finset.univ.erase w, d v = 0 := by
      intro v hvv
      have h2 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ w)
      have h4 := Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) hvv
      omega
    have hge : ∑ v ∈ Finset.univ.erase w, 3 ≤ ∑ v ∈ Finset.univ.erase w, val v :=
      Finset.sum_le_sum (fun v hvv => h3 v (hz v hvv))
    have h5 := Finset.add_sum_erase Finset.univ val (Finset.mem_univ w)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w), smul_eq_mul] at hge
    have hc : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    rw [Finset.card_univ] at hge
    omega
  · intro h
    rw [Submodule.Quotient.mk_eq_zero, hsup] at h
    have h7 := (Finsupp.mem_supported' _ _).mp h (-1)
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Finsupp.single_eq_same] at h7
    exact one_ne_zero (h7 (by omega))
  · intro f hf
    obtain ⟨x, hx⟩ := hf ⟨Finsupp.single 0 1, by
      exact ⟨Finsupp.single_mem_supported ℂ _ (by simp), Finsupp.single_mem_supported ℂ _ (by simp)⟩⟩
    have hx0 : x = 0 := by
      obtain ⟨⟨p, hp1, hp2⟩, ⟨q, hq1, hq2⟩⟩ := x
      have e : ∀ r : Laurent, r ∈ leftChart → r ∈ rightChart (-1) → r = 0 := by
        intro r h1 h2
        ext i
        by_contra hi
        have a1 := h1 (Finsupp.mem_support_iff.mpr hi)
        have a2 := h2 (Finsupp.mem_support_iff.mpr hi)
        simp only [Set.mem_Ici, Set.mem_Iic] at a1 a2; omega
      have := e p hp1 hp2; have := e q hq1 hq2
      subst p; subst q; rfl
    subst hx0
    rw [map_zero] at hx
    have := congrArg (fun y : H0 0 => (y : Laurent) 0) hx
    simp at this
