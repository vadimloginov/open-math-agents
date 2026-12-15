import OMAStatements.S_wp_problems_in_loop_theory_and_quasigroup_theory_consider_generalizations_of_groups
import Mathlib

-- Problem: wp-problems-in-loop-theory-and-quasigroup-theory-consider-generalizations-of-groups
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_wp_problems_in_loop_theory_and_quasigroup_theory_consider_generalizations_of_groups
open BolDistance

abbrev B := ZMod 2
abbrev V (n : ℕ) := Fin n → B
abbrev T (n : ℕ) := V n × B × B

variable {n : ℕ}

def weight (x : T n) : B := if x.1 = 0 then x.2.1 else 0

def twist (x y : T n) : T n :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + weight x * y.2.1)

lemma twice (a : B) : a + a = 0 := by
  revert a
  decide

lemma twiceV (a : V n) : a + a = 0 := by
  funext i
  exact twice _

lemma bol : IsLeftBolLoop (twist (n := n)) := by
  refine ⟨⟨0, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    simp [twist, weight]
  · intro x
    apply Finite.injective_iff_bijective.mp
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp [twist] at h
    obtain ⟨rfl,rfl,h⟩ := h
    simp_all
  · intro y
    apply Finite.injective_iff_bijective.mp
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp [twist] at h
    obtain ⟨rfl,rfl,h⟩ := h
    simp_all [weight]
  · intro x y z
    have hw : weight (twist x (twist y x)) = weight y := by
      unfold weight
      simp only [twist, add_left_comm x.1 y.1, add_left_comm x.2.1 y.2.1,
        twiceV, twice, add_zero]
    apply Prod.ext
    · simp only [twist]
      abel
    apply Prod.ext
    · simp only [twist]
      abel
    simp only [twist] at hw ⊢
    rw [hw]
    have h : (2 : B) = 0 := by decide
    ring_nf
    simp [h]

lemma dist : tableDistance (fun x y : T n => x + y) twist ≤
    4 * Fintype.card (T n) := by
  let D := {p : T n × T n // p.1 + p.2 ≠ twist p.1 p.2}
  have hz (p : D) : p.val.1.1 = 0 := by
    by_contra h
    apply p.property
    simp [twist, weight, h]
    rfl
  let proj : D → (B × B) × T n := fun p => (p.val.1.2, p.val.2)
  have hi : Function.Injective proj := by
    intro p q h
    exact Subtype.ext (Prod.ext (Prod.ext ((hz p).trans (hz q).symm)
      (congrArg Prod.fst h)) (by exact (congrArg Prod.snd h : (proj p).2 = (proj q).2)))
  have hc := Nat.card_le_card_of_injective proj hi
  rw [Nat.card_eq_fintype_card (α := (B × B) × T n), Fintype.card_prod,
    Fintype.card_prod, show Fintype.card B = 2 by exact ZMod.card 2] at hc
  exact hc

lemma different : ¬ Isomorphic (fun x y : T (n+1) => x + y) twist := by
  rintro ⟨e, he⟩
  have comm (x y : T (n+1)) : twist x y = twist y x := by
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [← he, ← he]
    exact congrArg e (add_comm a b)
  have hn : (1 : V (n+1)) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : B) = 0 from congrFun h 0)
  have h := congrArg (fun p : T (n+1) => p.2.2) (comm (0,1,0) (1,1,0))
  simp [twist, weight, hn] at h

lemma plusBol : IsLeftBolLoop (fun x y : T n => x + y) := by
  refine ⟨⟨0, fun x => ⟨zero_add x, add_zero x⟩⟩, fun x => ?_, fun y => ?_, ?_⟩
  · exact (Equiv.addLeft x).bijective
  · exact (Equiv.addRight y).bijective
  · intro x y z
    change x + (y + (x + z)) = (x + (y + x)) + z
    simp only [add_assoc]

end OMA.Aux_wp_problems_in_loop_theory_and_quasigroup_theory_consider_generalizations_of_groups

open OMA.Aux_wp_problems_in_loop_theory_and_quasigroup_theory_consider_generalizations_of_groups in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_problems_in_loop_theory_and_quasigroup_theory_consider_generalizations_of_groups.main) := by
  rintro ⟨a, ha, H⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / a) (show (1 : ℝ) < 2 by norm_num)
  apply different (n := n)
  apply H _ _ _ plusBol bol
  have hc : (Fintype.card (T (n+1)) : ℝ) = 2^(n+1) * (2 * 2) := by
    norm_num [T, V, B, ZMod.card]
  have hl : 4 / a < (Fintype.card (T (n+1)) : ℝ) := by
    rw [hc, pow_succ]
    linarith [show (0 : ℝ) < 2^n by positivity]
  have hp : (0 : ℝ) < Fintype.card (T (n+1)) := by rw [hc]; positivity
  refine lt_of_le_of_lt (b := 4 * (Fintype.card (T (n+1)) : ℝ)) ?_ ?_
  · exact_mod_cast dist (n := n+1)
  · convert mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hl) hp using 1
    ring
