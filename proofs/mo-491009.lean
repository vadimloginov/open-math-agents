import OMAStatements.S_mo_491009
import Mathlib

-- Problem: mo-491009
-- Upstream: https://mathoverflow.net/questions/491009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_491009
open OMA.S_mo_491009

lemma dimension (g : ℕ) : Module.finrank (ZMod 2) (J2 g) = 2 * g := by
  let f : (Fin (2*g+2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ i, x i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have hf : f.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨Pi.single 0 a, ?_⟩
    change ∑ i : Fin (2*g+2), (Pi.single 0 a : Fin (2*g+2) → ZMod 2) i = a
    simp [Pi.single_apply]
  have h := f.finrank_range_add_finrank_ker
  rw [hf, show f.ker = evenSubmodule g from rfl, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at h
  have hn : allOnesVec g ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg (fun x : evenSubmodule g => x.val 0) e)
  have q := (Submodule.span (ZMod 2) {allOnesVec g}).finrank_quotient_add_finrank
  rw [finrank_span_singleton hn] at q
  unfold J2
  omega

variable (g : ℕ)

lemma alt (x : J2 g) : weilForm g x x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun v => ?_
  change ∑ i, v.val i * v.val i = 0
  have sq : ∀ a : ZMod 2, a * a = a := by decide
  simp only [sq]
  exact v.property

lemma coords (v : evenSubmodule g) (i j : Fin (2*g+2)) :
    weilForm g (Submodule.Quotient.mk v) (ePair g i j) = v.val i + v.val j := by
  simp [weilForm, ePair, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]

lemma nd (x : J2 g) : (∀ y, weilForm g x y = 0) → x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun v h => ?_
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  refine ⟨v.val 0, ?_⟩
  apply Subtype.ext
  funext i
  change v.val 0 * 1 = v.val i
  rw [mul_one]
  have e := h (ePair g 0 i)
  rw [coords] at e
  exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ e

lemma pairs (i j k l : Fin (2*g+2)) (h : i ≠ j) (d : k ≠ l) :
    weilForm g (ePair g i j) (ePair g k l) =
      ((({i,j} : Finset _) ∩ {k,l}).card : ZMod 2) := by
  conv => lhs; arg 1; unfold ePair
  rw [coords, Finset.inter_comm, ← Finset.filter_mem_eq_inter, ← Finset.sum_boole]
  simp only [Pi.add_apply, Pi.single_apply, Finset.sum_insert (show k ∉ ({l} : Finset _) by simpa using d), Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
  have t (a : Fin (2*g+2)) : (if a = i then (1 : ZMod 2) else 0) + (if a = j then 1 else 0) = (if a = i ∨ a = j then 1 else 0) := by
    by_cases e : a = i
    · subst a; simp [h]
    · simp [e]
  rw [t, t]

variable (K : Type) [Field K]

lemma signAdd (a b : ZMod 2) :
    (if a + b = 0 then (1 : K) else -1) =
    (if a = 0 then (1 : K) else -1) * (if b = 0 then (1 : K) else -1) := by
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

lemma signPow (n : ℕ) :
    (if (n : ZMod 2) = 0 then (1 : K) else -1) = (-1 : K)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, signAdd, ih, pow_succ]; simp

lemma formula (i j k l : Fin (2*g+2)) (h : i ≠ j) (d : k ≠ l) :
    weilPairingK K g (ePair g i j) (ePair g k l) =
      (-1 : K)^(({i,j} : Finset _) ∩ {k,l}).card := by
  unfold weilPairingK
  rw [pairs g i j k l h d, signPow]

end OMA.Aux_mo_491009

open OMA.S_mo_491009 OMA.Aux_mo_491009

theorem OMA.solution : type_of% @OMA.S_mo_491009.main := by
  refine ⟨dimension, fun g => ⟨alt g, nd g, pairs g⟩, ?_, ?_⟩
  · intro K inst h g
    refine ⟨?_, ?_, ?_, ?_, formula g K⟩
    · intro x y z
      simp only [weilPairingK, map_add, LinearMap.add_apply, signAdd]
    · intro x y z
      simp only [weilPairingK, map_add, signAdd]
    · intro x
      simp [weilPairingK, alt]
    · intro x hx
      apply nd g x
      intro y
      by_contra he
      have hh := hx y
      simp only [weilPairingK, if_neg he] at hh
      apply h
      calc
        (2 : K) = -1 + 1 := by rw [hh]; ring
        _ = 0 := neg_add_cancel _
  · intro K inst g c hc
    constructor
    · intro i j k l hij hkl hd
      rw [formula g K i j k l hij hkl, Finset.disjoint_iff_inter_eq_empty.mp hd,
        Finset.card_empty, pow_zero]
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      have a := sub_ne_zero.mpr (hc.ne hd.1.1)
      have b := sub_ne_zero.mpr (hc.ne hd.1.2)
      have d := sub_ne_zero.mpr (hc.ne hd.2.1)
      have e := sub_ne_zero.mpr (hc.ne hd.2.2)
      unfold weierstrassRat
      rw [← neg_sub (c i) (c k), ← neg_sub (c j) (c k),
        ← neg_sub (c i) (c l), ← neg_sub (c j) (c l)]
      field_simp
    · intro i j l hij hil hjl
      have E : ({i,j} : Finset _) ∩ {i,l} = {i} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
      rw [formula g K i j i l hij hil, E, Finset.card_singleton, pow_one]
      have a := sub_ne_zero.mpr (hc.ne hij)
      have b := sub_ne_zero.mpr (hc.ne hil)
      have d := sub_ne_zero.mpr (hc.ne hjl)
      unfold weierstrassRat
      rw [← neg_sub (c i) (c j), ← neg_sub (c i) (c l), ← neg_sub (c j) (c l)]
      field_simp
