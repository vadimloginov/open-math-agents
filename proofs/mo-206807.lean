import OMAStatements.S_mo_206807
import Mathlib

-- Problem: mo-206807
-- Upstream: https://mathoverflow.net/questions/206807
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_206807
open OMA.S_mo_206807

def pack (n : ℕ) (x : W) : W := List.replicate n false ++ true :: x

lemma unpack (n : ℕ) (x : W) : strip (pack n x) = x := by
  induction n with
  | zero => simp [strip, pack]
  | succ n ih =>
    rw [pack, List.replicate_succ]
    exact ih

def pad (d : ℕ) (x : W) := pack ((x.length + 2)^((d+1)+(d+1))) x

lemma polyPad (d : ℕ) : Poly (pad d) := by
  exact FP.seq FP.append (FP.zeros ((d+1)+(d+1)))
    (FP.seq FP.append (FP.const [true]) FP.fst)

lemma bounds (d : ℕ) (x : W) :
    x.length ≤ (pad d x).length.sqrt ∧
    (x.length + 2)^d ≤ (pad d x).length.sqrt := by
  have h : (x.length + 2)^(d+1) ≤ (pad d x).length.sqrt := by
    rw [Nat.le_sqrt, ← pow_add]
    simp [pad, pack]
  constructor
  · exact le_trans (by omega : x.length ≤ x.length + 2)
      ((Nat.le_self_pow (by omega : d+1 ≠ 0) _).trans h)
  · exact (Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : d ≤ d+1)).trans h

def valid (d : ℕ) (A : Lang) (x : W) := pad d (strip x) = x ∧ A (strip x)

lemma census (d : ℕ) (A : Lang) (n : ℕ) (S : Finset W)
    (hs : ∀ x ∈ S, valid d A x ∧ x.length ≤ n) :
    S.card ≤ 2 ^ (n.sqrt + 1) := by
  let f : S → List.Vector Bool (n.sqrt + 1) := fun x =>
    ⟨pack (n.sqrt - (strip x.val).length) (strip x.val), by
      have h := (bounds d (strip x.val)).1
      rw [(hs x.val x.property).1.1] at h
      have hl := h.trans (Nat.sqrt_le_sqrt (hs x.val x.property).2)
      simp only [pack, List.length_append, List.length_replicate, List.length_cons]
      omega⟩
  have hi : Function.Injective f := by
    intro x y he
    have e := congrArg (fun z : List.Vector Bool (n.sqrt + 1) => strip z.toList) he
    simp only [f, List.Vector.toList_mk, unpack] at e
    apply Subtype.ext
    exact (hs x.val x.property).1.1.symm.trans
      ((congrArg (pad d) e).trans (hs y.val y.property).1.1)
  have hc := Fintype.card_le_of_injective _ ((Equiv.vectorEquivFin Bool
    (n.sqrt + 1)).injective.comp hi)
  simpa [Fintype.card_fun] using hc

end OMA.Aux_mo_206807

open OMA.S_mo_206807 OMA.Aux_mo_206807

theorem OMA.solution : type_of% @OMA.S_mo_206807.main := by
  constructor
  · rintro A ha ⟨a, hyes⟩ ⟨b, hb⟩ hn
    by_contra h
    apply hn
    refine ⟨ha, ?_⟩
    intro L hl
    have hp : P L := by
      by_contra hnp
      exact h ⟨L, hl, hnp⟩
    obtain ⟨f, hf, he⟩ := hp
    refine ⟨fun x => if f x = [true] then a else b,
      FP.branch hf (FP.const [true]) (FP.const a) (FP.const b), ?_⟩
    intro x
    rw [he]
    by_cases hx : f x = [true] <;> simp [hx, hyes, hb]
  · rintro A ⟨⟨v, ⟨hv, he⟩, d, hd⟩, hc⟩
    have eqv : ∀ x, A x ↔ valid d A (pad d x) := by
      intro x
      simp only [valid, pad, unpack, true_and]
    let u : Op := fun x w => if pad d (strip x) = x then v (strip x) w else []
    have hu : Verifies (valid d A) u := by
      refine ⟨FP.branch (FP.seq (f := fun x _ => pad d x) (polyPad d) FP.skip FP.snd) FP.fst
        (FP.seq hv FP.skip FP.snd) (FP.const []), ?_⟩
      intro x
      by_cases h : pad d (strip x) = x <;> simp [valid, u, h, he]
    have short : ∀ x w, u x w = [true] → w.length ≤ x.length.sqrt := by
      intro x w hw
      unfold u at hw
      split at hw
      · next h =>
          have hl := (hd _ _ hw).trans (bounds d (strip x)).2
          rwa [h] at hl
      · contradiction
    refine ⟨valid d A, ⟨⟨u, hu, 1, ?_⟩, ?_⟩, ⟨pad d, polyPad d, eqv⟩,
      census d A, u, hu, short⟩
    · intro x w hw
      have h := (short x w hw).trans (Nat.sqrt_le_self _)
      rw [pow_one]
      omega
    · intro L hl
      obtain ⟨f, hf, ef⟩ := hc L hl
      exact ⟨fun x => pad d (f x), FP.seq (f := fun x _ => pad d x) (polyPad d) hf FP.fst,
        fun x => (ef x).trans (eqv _)⟩
