import OMAStatements.S_mo_422879
import Mathlib

-- Problem: mo-422879
-- Upstream: https://mathoverflow.net/questions/422879
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_422879

lemma exactM {D : Type} [Ring D] (d : D →+ D) (e : D →+* D)
    (inv : ∀ x, e (e x) = x) (anti : ∀ x, d (e x) = -e (d x))
    (prod : ∀ x y, d (x * y) = d x * y + e x * d y)
    (a b c s t : D) (hb : d b = 0) (hs : d s = a * b) (ht : d t = b * c)
    (ha : ∃ u, a = d u) (hc : ∃ v, c = d v) :
    ∃ w, s * c - e a * t = d w := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hc
  have hz : d (s - u * b) = 0 := by rw [map_sub, hs, prod, hb, mul_zero, add_zero, sub_self]
  refine ⟨e (s - u * b) * v + e u * t, ?_⟩
  rw [map_add, prod, anti, hz, map_zero, neg_zero, zero_mul, zero_add, inv,
    prod, anti, inv, ht, sub_mul, mul_assoc, neg_mul]
  abel


lemma assocB :
    (let mulB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x y i =>
        match i.1 with
        | 0 => x 0 * y 0
        | 6 => x 0 * y 6 + x 6 * y 0 + x 1 * y 2
        | 7 => x 0 * y 7 + x 7 * y 0 + x 2 * y 3
        | 8 => x 0 * y 8 + x 8 * y 0 + x 4 * y 3
        | _ => x 0 * y i + x i * y 0
     (∀ x y z, mulB (mulB x y) z = mulB x (mulB y z))) := by
    intro M

    · intro x y z
      funext i
      fin_cases i <;> simp [M, Fin.reduceFinMk] <;> ring

lemma laws :
    (let mulB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x y i =>
        match i.1 with
        | 0 => x 0 * y 0
        | 6 => x 0 * y 6 + x 6 * y 0 + x 1 * y 2
        | 7 => x 0 * y 7 + x 7 * y 0 + x 2 * y 3
        | 8 => x 0 * y 8 + x 8 * y 0 + x 4 * y 3
        | _ => x 0 * y i + x i * y 0
     let dB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x i =>
        match i.1 with
        | 6 => x 4
        | 7 => x 5
        | _ => 0
     let oneB : Fin 9 → ZMod 2 := fun i => if i = 0 then 1 else 0
     (∀ x, mulB oneB x = x ∧ mulB x oneB = x) ∧
     (∀ x, dB (dB x) = 0) ∧
     (∀ x y, dB (mulB x y) = mulB (dB x) y + mulB x (dB y))) := by
    intro M d o
    refine ⟨?_, ?_, ?_⟩
    · intro x
      constructor <;> funext i <;> fin_cases i <;> simp [M, o, Fin.reduceFinMk]
    · intro x
      funext i
      fin_cases i <;> rfl
    · intro x y
      funext i
      fin_cases i <;> simp [M, d, Fin.reduceFinMk, add_comm]

lemma ideal :
    (let mulB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x y i =>
        match i.1 with
        | 0 => x 0 * y 0
        | 6 => x 0 * y 6 + x 6 * y 0 + x 1 * y 2
        | 7 => x 0 * y 7 + x 7 * y 0 + x 2 * y 3
        | 8 => x 0 * y 8 + x 8 * y 0 + x 4 * y 3
        | _ => x 0 * y i + x i * y 0
     let dB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x i =>
        match i.1 with
        | 6 => x 4
        | 7 => x 5
        | _ => 0
     let I : (Fin 9 → ZMod 2) → Prop :=
      fun x => dB x = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧ x 8 = 0
     (∀ x y, I x → dB y = 0 → I (mulB x y) ∧ I (mulB y x)) ∧
     (∀ x, dB x = 0 → x 0 = 0 → ∃ w, dB w = mulB x x)) := by
    intro M d I
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      obtain ⟨dx, x0, x2, x8⟩ := hx
      have x4 : x 4 = 0 := congrFun dx 6
      have y4 : y 4 = 0 := congrFun hy 6
      have x5 : x 5 = 0 := congrFun dx 7
      constructor <;> refine ⟨?_, ?_, ?_, ?_⟩
      all_goals try funext i; fin_cases i
      all_goals simp [M, d, Fin.reduceFinMk, x0, x2, x8, x4, y4, x5]
    · intro x hx x0
      have x4 : x 4 = 0 := congrFun hx 6
      refine ⟨fun i => if i = 4 then x 1 * x 2 else x 2 * x 3, ?_⟩
      funext i
      fin_cases i <;> simp [M, d, Fin.reduceFinMk, x0, x4]

end OMA.Aux_mo_422879

open OMA.Aux_mo_422879

theorem OMA.solution : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ X Y h h0 x hx
    rw [h, hx, h0]
  · intro R _ ch f x y add prod hx hy
    have cube (a : R) (ha : f a = a ^ 2) : f (a ^ 3) = a ^ 4 := by
      have sq : f (a ^ 2) = 0 := by
        rw [sq, prod, ha, mul_comm a (a ^ 2), ch]
      rw [pow_succ, prod, sq, ha, zero_mul, zero_add]
      ring
    rw [add, cube x hx, cube y hy]
  · decide
  · intro C D _ _ d e δ E φ _ inv anti prod _ i j k hd he a b c s t ha hb hc hs ht
    constructor
    · rw [map_sub, prod, prod, hs, hc, anti, ha, map_zero, inv, ht]
      simp [mul_assoc]
    · rw [map_sub, map_mul, map_mul, he]
      apply exactM δ E i j k _ (φ b)
      · rw [← hd, hb, map_zero]
      · rw [← hd, hs, map_mul]
      · rw [← hd, ht, map_mul]
  · intro M d o a b c s t m I
    refine ⟨assocB, laws.1, laws.2.1, laws.2.2, ideal.1, ideal.2, ?_⟩
    · have ha : I a := by exact ⟨by funext i; fin_cases i <;> rfl, rfl, rfl, rfl⟩
      have hc : I c := by exact ⟨by funext i; fin_cases i <;> rfl, rfl, rfl, rfl⟩
      have hm : d m = 0 := by funext i; fin_cases i <;> rfl
      have hn : ¬ I m := by intro h; exact one_ne_zero (show (1 : ZMod 2) = 0 from h.2.2.2)
      have hs : d s = M a b := by funext i; fin_cases i <;> rfl
      have ht : d t = M b c := by funext i; fin_cases i <;> rfl
      have he : M s c - M a t = m := by funext i; fin_cases i <;> rfl
      refine ⟨ha.1, ?_, hc.1, hs, ht, he, ha, hc, hm, hn, ?_⟩
      · funext i; fin_cases i <;> rfl
      intro D _ δ E φ _ inv anti prod add mul hd ep h
      have zero : φ 0 = 0 := by simpa using (add 0 0)
      have hb : d b = 0 := by funext i; fin_cases i <;> rfl
      apply hn
      apply (h m hm).mp
      have eq : φ m = φ s * φ c - E (φ a) * φ t := by
        rw [← ep, ← mul, ← mul, eq_sub_iff_add_eq, ← add, ← he, sub_add_cancel]
      rw [eq]
      exact exactM δ E inv anti prod _ (φ b) _ _ _ (by rw [← hd, hb, zero])
        (by rw [← hd, hs, mul]) (by rw [← hd, ht, mul])
        ((h a ha.1).mpr ha) ((h c hc.1).mpr hc)
