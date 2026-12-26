import OMAStatements.S_mo_256498
import Mathlib

-- ID: mo-256498
-- UTC: 2026-12-26T18:51:38Z
-- Upstream: 034092521ff5280f4c8d92bd1ac15a63b925d92f
-- Model: GPT-6
-- Reflection and complementation cancel the signed sum for odd orbit count.
-- The other orbit counts, product formula and ASM equivalence remain open here.

open Polynomial OMA.S_mo_256498

theorem OMA.partial_1 (m : ℕ) (h : Odd (Nat.card (Orbit m))) :
    (orbitEnumerator m).eval (-1) = (Nat.card (SelfComplementary m) : ℤ) := by
  classical
  let : Fintype (Orbit m) := Fintype.ofFinite _
  let : Fintype (PlanePartition m) := Fintype.ofFinite _
  let C : PlanePartition m → PlanePartition m := fun P =>
    ⟨Finset.univ.filter (fun p => reflectedOrbit p ∉ P.val), by
      intro p hp q h₁ h₂ h₃
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact fun hq => hp (P.property _ hq _ (Fin.rev_le_rev.mpr h₃)
        (Fin.rev_le_rev.mpr h₂) (Fin.rev_le_rev.mpr h₁))⟩
  have mem (P : PlanePartition m) (p : Orbit m) :
      p ∈ (C P).val ↔ reflectedOrbit p ∉ P.val := by simp [C]
  have revrev (p : Orbit m) : reflectedOrbit (reflectedOrbit p) = p := by
    ext <;> simp [reflectedOrbit]
  have inv : Function.Involutive C := by
    intro P
    apply Subtype.ext
    ext p
    rw [mem, mem, revrev, not_not]
  have size (P : PlanePartition m) :
      (C P).val.card + P.val.card = Nat.card (Orbit m) := by
    let e : Orbit m ≃ Orbit m := ⟨reflectedOrbit, reflectedOrbit, revrev, revrev⟩
    have hc : (C P).val = (P.val.map e.toEmbedding)ᶜ := by
      ext p
      rw [mem, Finset.mem_compl, Finset.mem_map]
      apply not_congr
      constructor
      · exact fun hp => ⟨reflectedOrbit p, hp, revrev p⟩
      · rintro ⟨q,hq,rfl⟩
        change reflectedOrbit (reflectedOrbit q) ∈ P.val
        rwa [revrev]
    rw [hc, Finset.card_compl, Finset.card_map, Nat.card_eq_fintype_card,
      Nat.sub_add_cancel (Finset.card_le_univ _)]
  have : IsEmpty (SelfComplementary m) := by
    constructor
    intro P
    have fixed : C P.val = P.val := by
      apply Subtype.ext
      ext p
      exact (mem _ _).trans (P.property p).symm
    have s := size P.val
    rw [fixed] at s
    obtain ⟨k,hk⟩ := h
    omega
  have hz : Nat.card (SelfComplementary m) = 0 := by simp
  rw [hz, Int.natCast_zero]
  let f : PlanePartition m → ℤ := fun P => (-1) ^ P.val.card
  have flip (P : PlanePartition m) : f (C P) = -f P := by
    have a : f (C P) * f P = -1 := by
      unfold f
      rw [← pow_add, size, h.neg_one_pow]
    have b : f P * f P = 1 := by
      unfold f
      rw [← mul_pow]; simp
    calc
      _ = f (C P) * (f P * f P) := by rw [b, mul_one]
      _ = _ := by rw [← mul_assoc, a, neg_one_mul]
  have eq := Equiv.sum_comp (⟨C, C, inv, inv⟩ : PlanePartition m ≃ PlanePartition m) f
  change (∑ P, f (C P)) = ∑ P, f P at eq
  simp only [flip, Finset.sum_neg_distrib] at eq
  unfold orbitEnumerator
  rw [eval_finsetSum]
  simp only [eval_pow, eval_X]
  change ∑ P, f P = 0
  omega

