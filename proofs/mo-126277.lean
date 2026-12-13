import OMAStatements.S_mo_126277
import Mathlib

-- Problem: mo-126277
-- Upstream: https://mathoverflow.net/questions/126277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_126277
open OMA.S_mo_126277

variable (M : S_mo_126277.Monoid) (F : S_mo_126277.Field)

lemma az (x : F.K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

lemma mz (x : F.K) : F.mul x F.zero = F.zero := by
  have h := F.left_distrib x F.zero F.zero
  rw [F.zero_add] at h
  have e := congrArg (F.add (F.neg (F.mul x F.zero))) h
  rw [← F.add_assoc, F.neg_add, F.zero_add] at e
  exact e.symm

lemma shuffle (a b c d : F.K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b c, F.add_assoc c, F.add_assoc]

lemma shift (t : F.K) (a b : M.M) (n : Nat) (c : Fin n → F.K)
    (χ : Fin n → S_mo_126277.Character M F) :
    charSum M F n (fun i => F.mul (c i) (F.add t ((χ i).toFun b))) χ a =
    F.add (F.mul t (charSum M F n c χ a)) (charSum M F n c χ (M.mul b a)) := by
  induction n with
  | zero => rw [charSum, charSum, charSum, mz, F.zero_add]
  | succ n ih =>
    rw [charSum, charSum, charSum, ih, F.left_distrib t, shuffle]
    congr 1
    rw [S_mo_126277.Character.map_mul, F.mul_assoc, F.mul_comm (F.add _ _),
      F.left_distrib, F.left_distrib, F.mul_comm _ t, ← F.mul_assoc _ t, F.mul_comm _ t, F.mul_assoc t,
      F.mul_comm _ ((χ _).toFun b)]

lemma vanish (n : Nat) (χ : Fin n → S_mo_126277.Character M F) (a : M.M) :
    charSum M F n (fun _ => F.zero) χ a = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [charSum, ih, F.zero_add, F.mul_comm, mz]

lemma independent (n : Nat) (c : Fin n → F.K) (χ : Fin n → S_mo_126277.Character M F)
    (hd : PairwiseDistinct χ) (h : ∀ a, charSum M F n c χ a = F.zero) :
    ∀ i, c i = F.zero := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let k : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
    let j : Fin n → Fin (n+1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have front : ∀ i : Fin n, c (j i) = F.zero := by
      intro i
      obtain ⟨b, hb⟩ := hd (j i) k (fun e => Nat.ne_of_lt i.isLt (congrArg (@Fin.val (n+1)) e))
      let t := F.neg ((χ k).toFun b)
      let d := fun l => F.mul (c l) (F.add t ((χ l).toFun b))
      have dk : d k = F.zero := by
        unfold d t
        rw [F.neg_add, mz]
      have hs : ∀ a, charSum M F n (fun l => d (j l)) (fun l => χ (j l)) a = F.zero := by
        intro a
        have e : charSum M F (n+1) d χ a = F.zero := by
          unfold d
          rw [shift, h, h, mz, F.zero_add]
        rw [charSum] at e
        change F.add _ (F.mul (d k) _) = _ at e
        rw [dk, F.mul_comm F.zero, mz, az] at e
        exact e
      have e := ih _ _ (fun u v huv => hd (j u) (j v)
        (fun eq => huv (Fin.ext (congrArg (@Fin.val (n+1)) eq)))) hs i
      refine Classical.byContradiction fun hn => ?_
      have q := congrArg (F.mul (F.inv (c (j i)))) e
      unfold d at q
      rw [← F.mul_assoc, F.inv_mul _ hn, F.one_mul, mz] at q
      have r := congrArg (F.add ((χ k).toFun b)) q
      unfold t at r
      rw [← F.add_assoc, F.add_comm _ (F.neg _), F.neg_add, F.zero_add, az] at r
      exact hb r
    have last := h M.one
    rw [charSum] at last
    change F.add (charSum M F n (fun i => c (j i)) (fun i => χ (j i)) M.one)
      (F.mul (c k) ((χ k).toFun M.one)) = F.zero at last
    rw [funext front, vanish, F.zero_add, S_mo_126277.Character.map_one,
      F.mul_comm, F.one_mul] at last
    intro l
    by_cases hl : l.val < n
    · exact front ⟨l.val, hl⟩
    · have eq : l = k := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ l.isLt) (Nat.le_of_not_gt hl))
      exact eq.symm ▸ last

end OMA.Aux_mo_126277

theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  refine ⟨?_, OMA.Aux_mo_126277.independent, ?_⟩
  · intro f hn hp
    have bound : ∀ N, N ≥ 1 → OMA.S_mo_126277.partialSumNat f N ≥ f 0 := by
      intro N
      induction N with
      | zero => omega
      | succ n ih =>
        intro _
        rw [OMA.S_mo_126277.partialSumNat]
        cases n with
        | zero => simp only [OMA.S_mo_126277.partialSumNat, Int.zero_add, Int.le_refl]
        | succ n =>
          have := hn (n+1)
          have := ih (Nat.succ_pos n)
          omega
    exact ⟨bound, fun L h => Int.lt_of_lt_of_le hp (Int.le_trans (bound 1 (Nat.le_refl 1)) (h 1 (Nat.le_refl 1)))⟩
  · intro M F m E
    refine Classical.byContradiction fun h => ?_
    apply E.leading_ne_zero
    apply OMA.Aux_mo_126277.independent M F _ E.coeff E.char E.distinct
    intro a
    exact Classical.byContradiction fun ha => h ⟨a, ha⟩
