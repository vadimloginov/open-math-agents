import OMAStatements.S_mo_191539
import Mathlib
-- ID: mo-191539
-- UTC: 2026-12-22T22:37:21Z
-- SHA: 8b1814ffd30c1f08c97ca5fb6bcff3708afc7adc
-- Model: GPT-6
-- Missing: a polynomial TM2 implementation of the verifier and the NP-hardness reduction.
open OMA.S_mo_191539 Computability

-- Read a unary prefix, then consume the specified number of binary digits.
set_option maxHeartbeats 1000000 in
theorem OMA.partial_1 :
    let read := fun x : Bits => (x.takeWhile id).length
    let parse := fun x : Bits =>
      Nat.rec (motive := fun _ => Bits → List ℕ) (fun _ => []) (fun _ recu y =>
        if y = [] then [] else
          let n := read y
          let z := y.drop (n+1)
          decodeNat (z.take n) :: recu (z.drop n)) x.length x
    (∀ w, parse (encode w) = w) ∧ Function.Injective encode ∧
      ∀ w, w.length ≤ (encode w).length := by
  intro read parse
  have unaryRead (n : ℕ) (z : Bits) : read (List.replicate n true ++ false :: z) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold read at *
      simp [List.replicate_succ,List.takeWhile]
  have len (w : List ℕ) : w.length ≤ (encode w).length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      change _ ≤ (frame (encodeNat a) ++ encode w).length
      simp only [frame,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
  let P := Nat.rec (motive := fun _ => Bits → List ℕ) (fun _ => []) (fun _ recu y =>
        if y = [] then [] else
          let n := read y
          let z := y.drop (n+1)
          decodeNat (z.take n) :: recu (z.drop n))
  have aux (w : List ℕ) (k : ℕ) (h : w.length ≤ k) : P k (encode w) = w := by
    induction w generalizing k with
    | nil => cases k <;> simp [P,encode]
    | cons a w ih =>
      cases k with
      | zero => simp at h
      | succ k =>
        let t := encodeNat a
        let z := encode w
        have E : encode (a::w) = List.replicate t.length true ++ false :: (t ++ z) := by
          simp [encode,frame,t,z]
        have ne : encode (a::w) ≠ [] := by simp [E]
        have drop : (encode (a::w)).drop (t.length+1) = t ++ z := by
          rw [E, ← List.drop_drop, show (List.replicate t.length true ++ false :: (t ++ z)).drop t.length = false :: (t ++ z) from by simp]
          simp
        have R : read (encode (a::w)) = t.length := by rw [E,unaryRead]
        change (if encode (a::w) = [] then [] else
          let n := read (encode (a::w))
          let l := (encode (a::w)).drop (n+1)
          decodeNat (l.take n) :: P k (l.drop n)) = _
        rw [if_neg ne,R]
        simp only [drop,List.take_left,List.drop_left]
        exact congrArg₂ List.cons (decode_encodeNat a) (ih k (by simpa using h))
  have ok : Function.LeftInverse parse encode := fun w => aux w _ (len w)
  exact ⟨ok,ok.injective,len⟩

-- An injective quadratic-size binary certificate for every successful swap list.
theorem OMA.partial_2 (w : List ℕ) :
    let code := fun s : List (Fin w.length × Fin w.length) =>
      s.flatMap fun p => List.replicate p.1.val true ++ [false] ++
        List.replicate p.2.val true ++ [false]
    Function.Injective code ∧ ∀ s, s.length ≤ w.length / 2 →
      (code s).length ≤ (encode w).length ^ 2 := by
  intro code
  have cancel (i j : ℕ) (x y : Bits)
      (e : List.replicate i true ++ false :: x = List.replicate j true ++ false :: y) :
      i = j ∧ x = y := by
    induction i generalizing j with
    | zero => cases j <;> simp [List.replicate_succ] at * <;> assumption
    | succ i ih =>
      cases j with
      | zero => simp [List.replicate_succ] at e
      | succ j =>
        simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at e
        exact ⟨congrArg Nat.succ (ih j e).1,(ih j e).2⟩
  constructor
  · intro s t e
    induction s generalizing t with
    | nil => cases t <;> simp [code] at *
    | cons p s ih =>
      cases t with
      | nil => simp [code] at e
      | cons q t =>
        simp only [code,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append] at e
        obtain ⟨a,b⟩ := cancel _ _ _ _ e
        obtain ⟨c,d⟩ := cancel _ _ _ _ b
        exact congrArg₂ List.cons (Prod.ext (Fin.ext a) (Fin.ext c)) (ih (by simpa only [code,List.append_assoc,List.cons_append,List.nil_append] using d))
  · intro s hs
    have le (t : List (Fin w.length × Fin w.length)) :
        (code t).length ≤ 2 * t.length * w.length := by
      induction t with
      | nil => simp [code]
      | cons p t ih =>
        change (List.replicate p.1.val true ++ [false] ++ List.replicate p.2.val true ++ [false] ++ code t).length ≤ _
        simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        nlinarith [p.1.isLt,p.2.isLt]
    exact (le s).trans ((Nat.mul_le_mul_right w.length (show 2*s.length ≤ w.length by omega)).trans
      (by rw [← sq]; exact Nat.pow_le_pow_left (OMA.partial_1.2.2 w) 2))
