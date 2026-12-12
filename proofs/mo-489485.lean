import OMAStatements.S_mo_489485
import Mathlib

-- Problem: mo-489485
-- Upstream: https://mathoverflow.net/questions/489485
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_489485 MulAction

namespace OMA.Aux_mo_489485

variable {G K : Type} [Group G] [Field K] (N : Subgroup G) [N.Normal]

omit [Field K] in
lemma conj_eq (g : G) (a : N → K) (n : N) :
    conjFn N g a n = a ((MulAut.conjNormal g).symm n) := by
  apply congrArg a
  exact Subtype.ext (MulAut.conjNormal_symm_apply g n).symm

lemma invariant [Fintype N] (g : G) (a b : N → K) :
    charInner N (conjFn N g a) (conjFn N g b) = charInner N a b := by
  unfold charInner
  congr 1
  exact Fintype.sum_equiv (MulAut.conjNormal g : MulAut N).symm.toEquiv _ _
    (fun n => by simp only [conj_eq, map_inv]; rfl)

omit [Field K] in
lemma orbit_size (a : N → K) (O : Finset (N → K))
    (h : ∀ b, b ∈ O ↔ ∃ g : G, b = conjFn N g a) :
    O.card = (inertiaSubgroup N a).index := by
  let : MulAction G (N → K) := {
    smul := conjFn N
    one_smul := by intro b; funext n; change conjFn N 1 b n = b n; simp [conj_eq]; rfl
    mul_smul := by
      intro g k b
      funext n
      change conjFn N (g * k) b n = conjFn N g (conjFn N k b) n
      simp [conjFn, mul_assoc] }
  have ho : orbit G a = (O : Set (N → K)) := by
    ext b
    change (∃ g : G, conjFn N g a = b) ↔ b ∈ O
    rw [h]
    exact exists_congr fun _ => eq_comm
  change O.card = (stabilizer G a).index
  rw [index_stabilizer, ho, Set.ncard_coe_finset]

variable [Fintype N]

omit [N.Normal] in
lemma expand (O : Finset (N → K)) (m : (N → K) → K) (a b : N → K)
    (ha : ∀ n, a n = ∑ t ∈ O, m t * t n) :
    charInner N a b = ∑ t ∈ O, m t * charInner N t b := by
  unfold charInner
  simp only [ha, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_left_comm, Finset.mul_sum _ _ (m t)]
  simp only [mul_assoc]

omit [N.Normal] in
lemma symmetry (a b : N → K) : charInner N a b = charInner N b a := by
  unfold charInner
  congr 1
  exact Fintype.sum_equiv (Equiv.inv N) _ _ (fun n => by simp [mul_comm])

end OMA.Aux_mo_489485

open OMA.Aux_mo_489485

theorem OMA.solution : type_of% @OMA.S_mo_489485.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ _ _ _ x
    have hx : 0 < Nat.card X := by
      let : Nonempty X := ⟨x⟩
      exact Nat.card_pos
    refine ⟨?_, by rw [index_stabilizer_of_transitive, Nat.card_eq_fintype_card], ?_⟩
    · intro y
      apply Nat.eq_of_mul_eq_mul_right hx
      rw [← index_stabilizer_of_transitive G y, Subgroup.card_mul_index,
        index_stabilizer_of_transitive, ← index_stabilizer_of_transitive G x,
        Subgroup.card_mul_index]
    · intro m d hm hd
      have hc (f : X → ℕ) (hf : ∀ (g : G) y, f (g • y) = f y) (y : X) : f y = f x := by
        obtain ⟨g, rfl⟩ := exists_smul_eq G x y
        exact hf g x
      refine ⟨hc m hm, hc d hd, ?_⟩
      simp only [hc m hm, hc d hd, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        index_stabilizer_of_transitive, Nat.card_eq_fintype_card]
      exact mul_comm _ _
  · intro G X _ _ _ _ _ I h x
    have hc (y : X) : Nat.card (I y) = Nat.card (I x) := by
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      exact (Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv
        (p := fun z => z ∈ I x) (q := fun z => z ∈ I (g • x)) (h.2 g x))).symm
    have prod (y : X) :
        Nat.card (I y) * (I y).relIndex (stabilizer G y) * Fintype.card X =
          Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← index_stabilizer_of_transitive G y,
        mul_assoc, Subgroup.relIndex_mul_index (h.1 y), Subgroup.card_mul_index,
        Nat.card_eq_fintype_card]
    refine ⟨hc, ?_, prod x⟩
    intro y
    let : Nonempty X := ⟨x⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := I x))
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := X))
    simpa only [hc y] using (prod y).trans (prod x).symm
  · intro G K _ _ _ N _ _
    refine ⟨invariant N, fun g a => by simp [conj_eq], ?_⟩
    intro _ χ a O m hχ ha ho orth dec
    let b : N → K := fun n => χ n.1
    have le : N ≤ inertiaSubgroup N a := by
      intro g hg
      exact funext (ha ⟨g, hg⟩)
    have coeff (t) (ht : t ∈ O) : charInner N b t = m t := by
      rw [expand N O m b t dec]
      exact (Finset.sum_congr rfl (fun u hu => congrArg (m u * ·) (orth u hu t ht))).trans
        (by simp [ht])
    have hm (t) (ht : t ∈ O) : m t = charInner N b a := by
      rw [← coeff t ht]
      obtain ⟨g, rfl⟩ := (ho t).mp ht
      have fix : conjFn N g b = b := funext fun n => hχ g n.1
      simpa only [fix] using invariant N g b a
    have size := orbit_size N a O ho
    refine ⟨le, hm, size, ?_, ?_, by rw [size, Subgroup.relIndex_mul_index le]⟩
    · change χ (1 : N).1 = charInner N b a * a 1 * _
      rw [dec]
      calc
        _ = ∑ _t ∈ O, charInner N b a * a 1 := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [hm t ht]
          obtain ⟨g, rfl⟩ := (ho t).mp ht
          simp [conj_eq]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, size, mul_comm]
    · change charInner N b b = _ * (charInner N b a) ^ 2
      rw [expand N O m b b dec]
      calc
        _ = ∑ _t ∈ O, (charInner N b a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [symmetry N t b, coeff t ht, hm t ht, sq]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, size]
