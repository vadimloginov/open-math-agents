import OMAStatements.S_mo_445894
import Mathlib

-- Problem: mo-445894
-- Upstream: https://mathoverflow.net/questions/445894
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_445894

namespace OMA.Aux_mo_445894

variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
  (F : Tower K A)

lemma liftMem (q : ℤ) {x : A} (h : x ∈ F.T 0 q) (n : ℕ) : x ∈ F.T n q := by
  induction n with
  | zero => exact h
  | succ n ih => exact F.nested n q ih

lemma step (n : ℕ) (q : ℤ) (x : A) (hx : x ∈ F.T (n+1) q)
    (ht : F.d x ∈ F.T n (q+1)) :
    ∃ a y, a ∈ F.T n q ∧ F.d a = F.d x ∧ y ∈ F.T (n+1) (q-1) ∧ x = a + F.d y := by
  obtain ⟨a,m,b,c,ha,hbc,hx'⟩ := F.expand n q x hx
  let k : Fin m → K := fun r => (r.val : K) + 1
  let w : Fin m → A := fun r => k r • b r - F.d (c r)
  have hc : Coeff (F.T n) (q+1) (fun r => F.d (b r)) w := by
    intro r
    obtain ⟨hb,ho⟩ := hbc r
    constructor
    · rw [show q+1+2*((r.val : ℤ)+1) = q+2*(r.val+1)+1 by ring]
      exact F.diff n _ _ hb
    · dsimp [w]
      apply Submodule.sub_mem
      · rw [show q+1+2*(r.val : ℤ)+1 = q+2*(r.val+1) by ring]
        exact Submodule.smul_mem _ _ hb
      · rw [show q+1+2*(r.val : ℤ)+1 = q+2*r.val+1+1 by ring]
        exact F.diff n _ _ ho
  have he : poly (F.u n) (F.v n) (F.d a - F.d x) (fun r => F.d (b r)) w = 0 := by
    unfold poly
    rw [sub_add_eq_add_sub, sub_eq_zero]
    conv => rhs; rw [hx', poly, map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [map_add, F.de, F.do', add_assoc]
    simp only [w, k, O, sub_eq_add_neg, mul_add]
  obtain ⟨hd,_,hw⟩ := F.free n (q+1) _ _ _ (Submodule.sub_mem _ (F.diff n q a ha) ht) hc he
  let z : Fin m → A := fun r => (k r)⁻¹ • c r
  refine ⟨a, ∑ r, E (F.u n) r.val (z r), ha, sub_eq_zero.mp hd, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro r _
    apply F.evenMem
    rw [show q-1+2*((r.val : ℤ)+1) = q+2*r.val+1 by ring]
    exact Submodule.smul_mem _ _ (hbc r).2
  · rw [hx', poly, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have hk : k r ≠ 0 := by
      unfold k
      exact_mod_cast Nat.succ_ne_zero r.val
    have hz : F.d (z r) = b r := by
      dsimp [z]
      rw [map_smul, ← sub_eq_zero.mp (show k r • b r - F.d (c r) = 0 from hw r),
        inv_smul_smul₀ hk]
    rw [F.de, hz, show ((r.val : K)+1) • z r = c r from smul_inv_smul₀ hk _]

lemma descend (q : ℤ) (n : ℕ) (x : A) (hx : x ∈ F.T n q)
    (ht : F.d x ∈ F.T 0 (q+1)) :
    ∃ a y, a ∈ F.T 0 q ∧ F.d a = F.d x ∧ y ∈ F.T n (q-1) ∧ x = a + F.d y := by
  induction n generalizing x with
  | zero => exact ⟨x, 0, hx, rfl, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨a,y,ha,hd,hy,he⟩ := step F n q x hx (liftMem F _ ht n)
    obtain ⟨b,z,hb,hdb,hz,ha'⟩ := ih a ha (hd.symm ▸ ht)
    exact ⟨b,z+y,hb,hdb.trans hd,Submodule.add_mem _ (F.nested n _ hz) hy,
      by rw [he, ha', map_add, add_assoc]⟩

end OMA.Aux_mo_445894

open OMA.Aux_mo_445894

theorem OMA.solution : type_of% @OMA.S_mo_445894.main := by
  intro K A _ _ _ _ F q
  constructor
  · rintro x ⟨n,hx⟩ hd
    obtain ⟨a,y,ha,he,hy,h⟩ := descend F q n x hx (by rw [hd]; exact Submodule.zero_mem _)
    exact ⟨a,y,ha,he.trans hd,⟨n,hy⟩,h⟩
  · rintro a ha ⟨y,⟨n,hy⟩,hd⟩
    obtain ⟨z,_,hz,he,_,_⟩ := descend F (q-1) n y hy (by rw [hd, sub_add_cancel]; exact ha)
    exact ⟨z,hz,he.trans hd⟩
