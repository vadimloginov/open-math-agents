import OMAStatements.S_mo_362411
import Mathlib
-- ID: mo-362411
-- UTC: 2026-12-26T14:09:42Z
-- SHA: c30125e2d7563ac4689ecc83b6f720e4b237cd59
-- Model: GPT-6
-- A minimal quotient reduction. Existence or impossibility of such a group remains open.
open OMA.S_mo_362411 QuotientGroup

theorem OMA.partial_1 (h : type_of% @OMA.S_mo_362411.main) :
    ∃ (Q : Type) (_ : Group Q), IsAmenableGroup Q ∧
      (∀ H : Subgroup Q, H.FG) ∧ ¬ IsElementaryAmenable Q ∧
      ∀ (K : Subgroup Q) [K.Normal], K ≠ ⊥ →
        IsElementaryAmenable (Q ⧸ K) ∧ ¬ IsElementaryAmenable K := by
  classical
  obtain ⟨G, g, ⟨μ, pos, mass, add, inv⟩, fg, neg⟩ := h
  let S : Set (Subgroup G) := {N | ∃ _ : N.Normal, ¬ IsElementaryAmenable (G ⧸ N)}
  have start : (⊥ : Subgroup G) ∈ S :=
    ⟨inferInstance, fun h => neg (.of_mulEquiv _ _ quotientBot h)⟩
  have bound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, z ≤ u := by
    intro c sub chain y hy
    obtain ⟨F, eq⟩ := fg (sSup c)
    have aux : ∀ A : Finset G, (↑A : Set G) ⊆ (sSup c : Subgroup G) → ∃ U ∈ c, (↑A : Set G) ⊆ U := by
      intro A
      induction A using Finset.induction_on with
      | empty => exact fun _ => ⟨y, hy, by simp⟩
      | @insert a A ha ih =>
        simp only [Finset.coe_insert, Set.insert_subset_iff]
        rintro ⟨ha', hA⟩
        obtain ⟨U, hu, hU⟩ := ih hA
        obtain ⟨V, hv, hV⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ chain.directedOn).mp ha'
        obtain ⟨W, hw, uw, vw⟩ := chain.directedOn U hu V hv
        exact ⟨W, hw, vw hV, hU.trans uw⟩
    obtain ⟨U, hu, hU⟩ := aux F ((Subgroup.closure_le _).mp eq.le)
    exact ⟨U, sub hu, fun z hz => (le_sSup hz).trans (eq ▸ (Subgroup.closure_le _).mpr hU)⟩
  obtain ⟨N, _, ⟨⟨nN, bad⟩, maximal⟩⟩ := zorn_le_nonempty₀ S bound ⊥ start
  let f := mk' N
  have sur : Function.Surjective f := mk'_surjective N
  refine ⟨G ⧸ N, inferInstance, ?_, ?_, bad, ?_⟩
  · refine ⟨fun s => μ (f ⁻¹' s), fun _ => pos _, mass, fun s t d =>
      add _ _ (d.preimage f), ?_⟩
    intro b s
    obtain ⟨a, rfl⟩ := sur b
    dsimp only
    rw [← inv a (f ⁻¹' s)]
    congr 1
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨a⁻¹ * x, show f (a⁻¹ * x) ∈ s from by rw [map_mul, map_inv, ← he, inv_mul_cancel_left]; exact hz,
        mul_inv_cancel_left _ _⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨f z, hz, (map_mul f a z).symm⟩
  · intro H
    obtain ⟨A, e, fin⟩ := (Subgroup.fg_iff _).mp (fg (H.comap f))
    apply (Subgroup.fg_iff _).mpr
    exact ⟨f '' A, by rw [← MonoidHom.map_closure, e, Subgroup.map_comap_eq_self_of_surjective sur], fin.image f⟩
  · intro K nK ne
    have le : N ≤ K.comap f := by
      intro x hx
      change f x ∈ K
      rw [show f x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact K.one_mem
    have good : IsElementaryAmenable (G ⧸ K.comap f) := by
      by_contra hn
      have e := le.antisymm (maximal (show K.comap f ∈ S from ⟨inferInstance, hn⟩) le)
      apply ne
      apply Subgroup.comap_injective sur
      rw [← e]
      exact (ker_mk' N).symm
    have eqv := quotientQuotientEquivQuotient N (K.comap f) le
    change (G ⧸ N) ⧸ (K.comap f).map f ≃* _ at eqv
    have e := quotientMulEquivOfEq (Subgroup.map_comap_eq_self_of_surjective sur K)
    have hQ := IsElementaryAmenable.of_mulEquiv _ _ (eqv.symm.trans e) good
    exact ⟨hQ, fun hk => bad (.extension _ K hk hQ)⟩
