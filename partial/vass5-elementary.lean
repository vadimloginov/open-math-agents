import OMAStatements.S_vass5_elementary
import Mathlib
-- ID: vass5-elementary
-- UTC: 2026-12-24T10:55:18Z
-- Source: fcdfa757e646f439775a03341e6d7b84faed1875
-- Upstream: f4d907d49085c8eeb14ca54a3d8238395c78d443
-- Model: GPT-6
-- Finite certificates for systems with a nonincreasing counter sum plus state potential.
-- Missing: arbitrary updates and a uniform elementary-time TM2 implementation.

open OMA.S_vass5_elementary

theorem OMA.partial_1 (V : VASS5) (src dst : Cfg5) (hv : ValidInstance V src dst)
    (p : ℕ → ℕ)
    (hp : ∀ e ∈ V.edges, (p e.2.1 : ℤ) + (∑ i, e.2.2 i) ≤ p e.1) :
    let B := p src.1 + ∑ i, src.2 i
    ¬ Reachable V src dst ↔
      ∃ S : Finset Cfg5, src ∈ S ∧ dst ∉ S ∧
        S.card ≤ V.numStates * (B + 1)^5 ∧
        (∀ x ∈ S, x.1 < V.numStates ∧ ∀ i, x.2 i ≤ B) ∧
        ∀ x ∈ S, ∀ y, VassStep V x y → y ∈ S := by
  classical
  intro B
  constructor
  · intro hn
    have bound (x : Cfg5) (hx : Reachable V src x) :
        x.1 < V.numStates ∧ p x.1 + ∑ i, x.2 i ≤ B := by
      induction hx with
      | refl => exact ⟨hv.1, le_rfl⟩
      | @tail a b _ step ih =>
        obtain ⟨e, he, ha, hb, h⟩ := step
        refine ⟨hb ▸ (hv.2.2 e he).2, le_trans ?_ ih.2⟩
        have hpot := hp e he
        rw [ha, hb] at hpot
        zify
        simp_rw [h]
        rw [Finset.sum_add_distrib]
        linarith
    let R := {x | Reachable V src x}
    have small (x : R) (i : Fin 5) : x.val.2 i ≤ B := by
      have h := (bound x.val x.property).2
      exact le_trans (Finset.single_le_sum (f := x.val.2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) h)
    let f : R → Fin V.numStates × (Fin 5 → Fin (B+1)) := fun x =>
      (⟨x.val.1, (bound x.val x.property).1⟩, fun i => ⟨x.val.2 i, Nat.lt_succ_of_le (small x i)⟩)
    have inj : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun z => z.1.val) he
      · funext i
        exact congrArg (fun z => (z.2 i).val) he
    let : Finite R := Finite.of_injective f inj
    let := Fintype.ofFinite R
    refine ⟨R.toFinset, (Set.mem_toFinset (s := R)).mpr Relation.ReflTransGen.refl,
      fun h => hn ((Set.mem_toFinset (s := R)).mp h), ?_, ?_, ?_⟩
    · simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
    · intro x hx
      have hr := (Set.mem_toFinset (s := R)).mp hx
      exact ⟨(bound x hr).1, small ⟨x, hr⟩⟩
    · intro x hx y step
      exact (Set.mem_toFinset (s := R)).mpr (Relation.ReflTransGen.tail ((Set.mem_toFinset (s := R)).mp hx) step)
  · rintro ⟨S, hs, hd, _, _, closed⟩ h
    apply hd
    clear hd hv
    induction h with
    | refl => exact hs
    | tail _ step ih => exact closed _ ih _ step

#print axioms OMA.partial_1
