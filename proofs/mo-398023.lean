import OMAStatements.S_mo_398023
import Mathlib

-- Problem: mo-398023
-- Upstream: https://mathoverflow.net/questions/398023
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_398023.main := by
  intro R _ E _ _ I _ _ d step lim H _ _ F top bot anti gr
  have prop (p q : ℕ) (h : Subsingleton (E 2 p q)) (r : ℕ) (hr : 2 ≤ r) :
      Subsingleton (E r p q) := by
    induction r, hr using Nat.le_induction with
    | base => exact h
    | succ r _ ih => exact step r p q ih
  have same (n p : ℕ) (hp : p ≤ n) (h : Subsingleton (E 2 p (n-p))) :
      F n (p+1) = F n p := by
    refine le_antisymm (anti n p) ?_
    intro x hx
    let y : F n p := ⟨x, hx⟩
    let Q := (F n (p+1)).comap (F n p).subtype
    have := lim p (n-p) h
    have hy : (Submodule.Quotient.mk y : F n p ⧸ Q) = 0 :=
      (gr n p (n-p) (by omega)).injective (Subsingleton.elim _ _)
    exact (Submodule.Quotient.mk_eq_zero Q).mp hy
  have bij (n p q : ℕ) (e : p + q = n) (hb : F n (p+1) = ⊥) :
      Function.Bijective (fun x : F n p => gr n p q e (Submodule.Quotient.mk x)) := by
    let Q := (F n (p+1)).comap (F n p).subtype
    apply (gr n p q e).bijective.comp (f := Q.mkQ)
    refine ⟨?_, Q.mkQ_surjective⟩
    intro x y h
    have hm : x.val - y.val ∈ F n (p+1) := (Submodule.Quotient.eq Q).mp h
    rw [hb, Submodule.mem_bot] at hm
    exact Subtype.ext (sub_eq_zero.mp hm)
  constructor
  · intro col
    constructor
    · intro r hr p q h
      have := prop (p+r) (q+1-r) (col _ _ (by omega)) r hr
      exact Subsingleton.elim _ _
    intro n
    have chain (k : ℕ) (hk : k ≤ n) : F n (k+1) = F n 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (same n (k+1) hk (col _ _ (by omega))).trans (ih (by omega))
    have hb := (chain n le_rfl).symm.trans (bot n)
    refine ⟨hb, ?_⟩
    let f : H n → F n 0 := fun x => ⟨x, (top n).symm ▸ Submodule.mem_top⟩
    have hf : Function.Bijective f :=
      ⟨fun _ _ h => congrArg Subtype.val h, fun x => ⟨x.val, Subtype.ext rfl⟩⟩
    exact (bij n 0 n (Nat.zero_add n) hb).comp hf
  · intro row
    constructor
    · intro r hr p q h
      have := prop p q (row _ _ (by omega)) r hr
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    intro n
    have chain (k : ℕ) (hk : k ≤ n) : F n k = ⊤ := by
      induction k with
      | zero => exact top n
      | succ k ih =>
        exact (same n k (by omega) (row _ _ (by omega))).trans (ih (by omega))
    have ht := chain n le_rfl
    refine ⟨ht, ?_⟩
    intro f hf
    have b := bij n n 0 (Nat.add_zero n) (bot n)
    have bf : Function.Bijective f := by
      constructor
      · intro x y
        obtain ⟨a, rfl⟩ := b.surjective x
        obtain ⟨c, rfl⟩ := b.surjective y
        intro h
        rw [hf, hf] at h
        rw [show a = c from Subtype.ext h]
      · intro x
        let a : F n n := ⟨x, ht.symm ▸ Submodule.mem_top⟩
        exact ⟨_, hf a⟩
    refine ⟨bf, ?_⟩
    intro ψ hψ
    ext x
    obtain ⟨y, rfl⟩ := bf.surjective x
    exact congrArg f (DFunLike.congr_fun hψ y)
