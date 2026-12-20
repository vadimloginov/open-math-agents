import OMAStatements.S_mo_355916
import Mathlib

-- Problem: mo-355916
-- Upstream: https://mathoverflow.net/questions/355916
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_355916 in
theorem OMA.solution : type_of% @OMA.S_mo_355916.main := by
  intro A B D _ _ _ π l hl hsq
  have key : ∀ (a : A) e, π (a +ᵥ e) = π e + polar π l a := by
    intro a e
    have := hsq a e l
    rw [hl, sub_zero] at this
    unfold polar
    rw [← this]; abel
  have padd : ∀ a b : A, polar π l (a+b) = polar π l a + polar π l b := by
    intro a b
    show π ((a+b) +ᵥ l) = _
    rw [add_vadd, key]
    rw [add_comm]; rfl
  let P : A →+ B := AddMonoidHom.mk' (polar π l) padd
  have pneg : ∀ a : A, polar π l (-a) = - polar π l a := fun a => map_neg P a
  have pzero : polar π l (0 : A) = 0 := map_zero P
  have part3 : ∀ p q : LinearSystem π × A, OMA.S_mo_355916.translate π p = OMA.S_mo_355916.translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k := by
    intro p q
    constructor
    · intro h
      unfold OMA.S_mo_355916.translate at h
      have hq1 : q.1.val = back p.1.val (q.2 - p.2) := by
        unfold back
        rw [show -(q.2 - p.2) = -q.2 + p.2 by abel, add_vadd, h, ← add_vadd]
        simp
      refine ⟨q.2 - p.2, ⟨?_, hq1, by abel⟩, ?_⟩
      · have h1 := q.1.2
        have h2 := p.1.2
        rw [hq1, back, key, h2, zero_add, pneg] at h1
        exact neg_eq_zero.mp h1
      · rintro k ⟨-, -, hk⟩
        rw [hk]; abel
    · rintro ⟨k, ⟨-, h1, h2⟩, -⟩
      unfold OMA.S_mo_355916.translate back at *
      rw [h1, h2, ← add_vadd]
      simp
  have memq : ∀ (e : LinearSystem π) (k : A), polar π l k = 0 → π (back e.val k) = 0 := by
    intro e k hk
    rw [back, key, e.2, pneg, hk]; simp
  have part4 : ∀ (p : LinearSystem π × A) (k : A), polar π l k = 0 →
      ∃ q : LinearSystem π × A, q.1.val = back p.1.val k ∧ q.2 = p.2 + k ∧
        OMA.S_mo_355916.translate π q = OMA.S_mo_355916.translate π p ∧ (q = p ↔ k = 0) := by
    intro p k hk
    refine ⟨(⟨back p.1.val k, memq p.1 k hk⟩, p.2 + k), rfl, rfl, ?_, ?_⟩
    · show (p.2 + k) +ᵥ ((-k) +ᵥ p.1.val) = p.2 +ᵥ p.1.val
      rw [← add_vadd]
      simp
    · constructor
      · intro h
        have := congrArg Prod.snd h
        simpa using this
      · intro h
        subst h
        ext
        · simp [back]
        · simp
  refine ⟨padd, ?_, part3, part4, ?_, ?_⟩
  · refine ⟨{ toFun := fun p => ⟨(OMA.S_mo_355916.translate π p, p.2), by
                show π (p.2 +ᵥ p.1.val) = _
                rw [key, p.1.2, zero_add]⟩
              invFun := fun q => (⟨back q.val.1 q.val.2, by
                rw [back, key, q.2, pneg]; simp⟩, q.val.2)
              left_inv := ?_
              right_inv := ?_ }, fun p => rfl, fun q => rfl⟩
    · rintro ⟨⟨e, he⟩, a⟩
      ext
      · show (-a) +ᵥ (a +ᵥ e) = e
        rw [← add_vadd]; simp
      · rfl
    · rintro ⟨⟨e, a⟩, h⟩
      ext
      · show a +ᵥ ((-a) +ᵥ e) = e
        rw [← add_vadd]; simp
      · rfl
  · constructor
    · intro hb
      refine ⟨?_, ?_⟩
      · show Function.Injective P
        rw [injective_iff_map_eq_zero]
        intro k hk
        have hk' : polar π l k = 0 := hk
        obtain ⟨q, -, -, h3, h4⟩ := part4 (⟨l, hl⟩, 0) k hk'
        exact h4.mp (hb.1 h3)
      · rintro _ ⟨e, rfl⟩
        obtain ⟨p, hp⟩ := hb.2 e
        refine ⟨p.2, ?_⟩
        rw [← hp]; unfold OMA.S_mo_355916.translate; rw [key, p.1.2, zero_add]
    · rintro ⟨hi, hr⟩
      constructor
      · intro p q h
        obtain ⟨k, ⟨hk, h1, h2⟩, -⟩ := (part3 p q).mp h
        have : k = 0 := hi (by rw [hk, pzero])
        subst this
        ext
        · rw [h1]; simp [back]
        · rw [h2]; simp
      · intro e
        obtain ⟨a, ha⟩ := hr ⟨e, rfl⟩
        refine ⟨(⟨(-a) +ᵥ e, ?_⟩, a), ?_⟩
        · rw [key, ← ha, pneg]; simp
        · show a +ᵥ ((-a) +ᵥ e) = e
          rw [← add_vadd]; simp
  · intro A' B' D' _ _ _ π' u v r hr hπ
    refine ⟨?_, ?_, ?_⟩
    · intro a
      unfold polar
      rw [← hr, hπ]
    · intro p
      refine ⟨(⟨r p.1.val, by rw [hπ, p.1.2, map_zero]⟩, u p.2), rfl, rfl, ?_⟩
      unfold OMA.S_mo_355916.translate
      rw [hr]
    · intro e a
      unfold back
      rw [hr, map_neg]
