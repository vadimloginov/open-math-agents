import OMAStatements.S_mo_336155
import Mathlib

-- Problem: mo-336155
-- Upstream: https://mathoverflow.net/questions/336155
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_336155
open OMA.S_mo_336155

def unary (U : Ultrafilter Primes) (op : ∀ p : Primes, ZMod p.val → ZMod p.val) :
    UltraFp U → UltraFp U :=
  Quotient.map (fun f p => op p (f p)) (fun _ _ h =>
    Filter.mem_of_superset h fun p hp => congrArg (op p) hp)

def binary (U : Ultrafilter Primes)
    (op : ∀ p : Primes, ZMod p.val → ZMod p.val → ZMod p.val) :
    UltraFp U → UltraFp U → UltraFp U :=
  Quotient.map₂ (fun f g p => op p (f p) (g p)) (fun _ _ h _ _ k =>
    Filter.mem_of_superset (Filter.inter_mem h k) fun p hp =>
      congrArg₂ (op p) hp.1 hp.2)

end OMA.Aux_mo_336155

open OMA.S_mo_336155 OMA.Aux_mo_336155 in
theorem OMA.solution : type_of% @OMA.S_mo_336155.main := by
  intro U
  let _ : ∀ p : Primes, Fact p.val.Prime := fun p => ⟨p.property⟩
  let _ : Zero (UltraFp U) := ⟨mkUltra U 0⟩
  let _ : One (UltraFp U) := ⟨mkUltra U 1⟩
  let _ : Add (UltraFp U) := ⟨binary U fun _ => (· + ·)⟩
  let _ : Mul (UltraFp U) := ⟨binary U fun _ => (· * ·)⟩
  let _ : Neg (UltraFp U) := ⟨unary U fun _ => (-·)⟩
  let _ : Inv (UltraFp U) := ⟨unary U fun _ => (·⁻¹)⟩
  have sur : Function.Surjective (mkUltra U) := Quotient.mk_surjective
  let _ : Field (UltraFp U) := by
    apply Field.ofMinimalAxioms
    · intro a b c
      obtain ⟨f,rfl⟩ := sur a
      obtain ⟨g,rfl⟩ := sur b
      obtain ⟨h,rfl⟩ := sur c
      exact congrArg (mkUltra U) (add_assoc f g h)
    · intro a
      obtain ⟨f,rfl⟩ := sur a
      exact congrArg (mkUltra U) (zero_add f)
    · intro a
      obtain ⟨f,rfl⟩ := sur a
      exact congrArg (mkUltra U) (neg_add_cancel f)
    · intro a b c
      obtain ⟨f,rfl⟩ := sur a
      obtain ⟨g,rfl⟩ := sur b
      obtain ⟨h,rfl⟩ := sur c
      exact congrArg (mkUltra U) (mul_assoc f g h)
    · intro a b
      obtain ⟨f,rfl⟩ := sur a
      obtain ⟨g,rfl⟩ := sur b
      exact congrArg (mkUltra U) (mul_comm f g)
    · intro a
      obtain ⟨f,rfl⟩ := sur a
      exact congrArg (mkUltra U) (one_mul f)
    · intro a ha
      obtain ⟨f,rfl⟩ := sur a
      have hn : {p | f p = 0} ∉ U := fun h => ha (Quotient.sound h)
      apply Quotient.sound
      exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hn)
        fun p hp => mul_inv_cancel₀ (show f p ≠ 0 from hp)
    · exact congrArg (mkUltra U) (show (fun p : Primes => (0 : ZMod p.val)⁻¹) = 0 by
        funext p
        exact inv_zero)
    · intro a b c
      obtain ⟨f,rfl⟩ := sur a
      obtain ⟨g,rfl⟩ := sur b
      obtain ⟨h,rfl⟩ := sur c
      exact congrArg (mkUltra U) (mul_add f g h)
    · refine ⟨0, 1, fun h => ?_⟩
      have he : {p : Primes | (0 : ZMod p.val) = 1} ∈ (U : Filter Primes) :=
        Quotient.exact h
      obtain ⟨p,hp⟩ := Filter.nonempty_of_mem he
      exact zero_ne_one (show (0 : ZMod p.val) = 1 from hp)
  refine ⟨inferInstance, fun _ _ => ⟨rfl,rfl⟩, ?_⟩
  have cast (n : ℕ) : (n : UltraFp U) = mkUltra U (fun p => ↑n) := by
    induction n with
    | zero => simp only [Nat.cast_zero]; rfl
    | succ n ih =>
      rw [Nat.cast_succ, ih]
      exact congrArg (mkUltra U) (funext fun p => (Nat.cast_succ n).symm)
  constructor
  · intro hc p hp
    have e : (p.val : UltraFp U) = ↑(0 : ℕ) := by
      rw [cast, cast]
      apply Quotient.sound
      apply Filter.mem_of_superset hp
      rintro q (rfl : q = p)
      simp
    exact p.property.ne_zero (Nat.cast_injective (R := UltraFp U) e)
  · intro hn
    constructor
    intro m n e
    rw [cast, cast] at e
    have he : {p : Primes | (m : ZMod p.val) = ↑n} ∈ (U : Filter Primes) :=
      Quotient.exact e
    have hf : {p : Primes | p.val ≤ max m n}.Finite :=
      (Set.finite_Iic _).preimage Subtype.val_injective.injOn
    have hs : {p : Primes | p.val ≤ max m n} ∉ U := by
      intro h
      obtain ⟨p, _, eq⟩ := Ultrafilter.eq_pure_of_finite_mem hf h
      apply hn p
      simp [eq]
    obtain ⟨p,hp,hl⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem he (Ultrafilter.compl_mem_iff_notMem.mpr hs))
    have lt : max m n < p.val := lt_of_not_ge hl
    have ev := congrArg ZMod.val (show (m : ZMod p.val) = ↑n from hp)
    rwa [ZMod.val_natCast_of_lt (max_lt_iff.mp lt).1,
      ZMod.val_natCast_of_lt (max_lt_iff.mp lt).2] at ev
