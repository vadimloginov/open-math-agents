import OMAStatements.S_mo_456214
import Mathlib

-- Problem: mo-456214
-- Upstream: https://mathoverflow.net/questions/456214
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_456214
open OMA.S_mo_456214

variable (G : GroupData) (A : AbData)

lemma uniqueInv (x y : G.Carrier) (e : G.mul x y = G.one) : G.inv x = y := by
  calc
    _ = G.mul (G.inv x) (G.mul x y) := by rw [e, G.mul_one]
    _ = y := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]

lemma twice (x : G.Carrier) : G.inv (G.inv x) = x :=
  uniqueInv G _ _ (G.inv_mul x)

lemma reverseMul (x y : G.Carrier) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  apply uniqueInv
  rw [G.mul_assoc, ← G.mul_assoc y, G.mul_inv, G.one_mul, G.mul_inv]

lemma flipSupp (f : G.Carrier → A.Carrier) (hf : HasFinSupp G A f) :
    HasFinSupp G A (fun h => f (G.inv h)) := by
  obtain ⟨s, hs⟩ := hf
  exact ⟨s.map G.inv, fun h hn => hs _ fun hm =>
    hn (List.mem_map.mpr ⟨_, hm, twice G h⟩)⟩

lemma scalarZero (z : Int) : abZsmul A z A.zero = A.zero := by
  have hn (k : Nat) : abNsmul A k A.zero = A.zero := by
    induction k with
    | zero => rfl
    | succ k ih => rw [abNsmul, A.zero_add, ih]
  cases z with
  | ofNat k => exact hn k
  | negSucc k =>
    rw [abZsmul, hn, ← A.zero_add (A.neg A.zero), A.add_neg]

lemma addSupp (f g : G.Carrier → A.Carrier)
    (hf : HasFinSupp G A f) (hg : HasFinSupp G A g) :
    HasFinSupp G A (fun h => A.add (f h) (g h)) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ++ t, fun h hn => ?_⟩
  simp only [List.mem_append, not_or] at hn
  dsimp only
  rw [hs h hn.1, A.zero_add, ht h hn.2]

lemma rows (f : G.Carrier → A.Carrier) (hf : HasFinSupp G A f)
    (l : List (G.Carrier × Int)) :
    HasFinSupp G A (fun h => abListSum A (l.map fun p =>
      abZsmul A p.2 (indLeftAct G A p.1 f h))) := by
  induction l with
  | nil => exact ⟨[], fun _ _ => rfl⟩
  | cons p l ih =>
    simp only [List.map_cons, abListSum]
    refine addSupp G A _ _ ?_ ih
    obtain ⟨s, hs⟩ := hf
    refine ⟨s.map (G.mul p.1), fun h hn => ?_⟩
    unfold indLeftAct
    dsimp only
    rw [hs, scalarZero]
    intro hm
    exact hn (List.mem_map.mpr ⟨_, hm, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩)

lemma total {m : Nat} (f : Fin m → G.Carrier → A.Carrier)
    (hf : ∀ i, HasFinSupp G A (f i)) :
    HasFinSupp G A (fun h => abFinSum A (fun i => f i h)) := by
  induction m with
  | zero => exact ⟨[], fun _ _ => rfl⟩
  | succ m ih =>
    simp only [abFinSum]
    exact addSupp G A _ _ (hf _) (ih (fun i => f i.succ) (fun i => hf _))

def ZG : GroupData :=
  ⟨Int, 0, (· + ·), Neg.neg, Int.add_assoc, Int.zero_add, Int.add_zero,
    fun _ => by omega, fun _ => by omega⟩

def ZA : AbData :=
  ⟨Int, 0, (· + ·), Neg.neg, Int.add_assoc, Int.zero_add, Int.add_comm, fun _ => by omega⟩

def line : FreeCocompactComplex ZG where
  rk n := if n < 2 then 1 else 0
  bdry _ _ _ := [((1 : Int), 1), ((0 : Int), -1)]

lemma vanish (f : Int → Int) (s : List Int) (hs : ∀ h, h ∉ s → f h = 0)
    (step : ∀ h, f (h + 1) = f h) (h : Int) : f h = 0 := by
  have bound : ∃ b : Int, ∀ x ∈ s, x ≤ b := by
    clear hs
    induction s with
    | nil => exact ⟨0, by simp⟩
    | cons a s ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max a b, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hb x hx).trans (le_max_right _ _)
  obtain ⟨b, hb⟩ := bound
  have move (n : Nat) : f (h + n) = f h := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, step, ih]
  rw [← move (b + 1 - h).toNat]
  apply hs
  intro hm
  have := hb _ hm
  omega

end OMA.Aux_mo_456214

open OMA.S_mo_456214 OMA.Aux_mo_456214

theorem OMA.solution : type_of% @OMA.S_mo_456214.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G A X n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ
      choose s hs using fun i => flipSupp G A _ (φ i).property
      refine ⟨(List.finRange _).flatMap s, fun h i hn => hs i h fun hm => ?_⟩
      exact hn (List.mem_flatMap.mpr ⟨i, by simp, hm⟩)
    · intro a b e i h
      simpa only [psiMap, twice] using e (G.inv h) i
    · intro F hF
      obtain ⟨s, hs⟩ := hF
      refine ⟨fun i => ⟨fun h => F (G.inv h) i,
        flipSupp G A (fun h => F h i) ⟨s, fun h => hs h i⟩⟩, ?_⟩
      intro h i
      simp only [psiMap, twice]
    · intro φ j
      exact total G A (fun i h => abListSum A ((X.bdry n j i).map fun p =>
        abZsmul A p.2 (indLeftAct G A p.1 (φ i).val h)))
        (fun i => rows G A _ (φ i).property _)
    · intro φ h j
      simp only [cellCobdry, psiMap, homIndCobdry, indLeftAct, reverseMul]
  · intro G A X n
    refine ⟨?_, fun _ _ e i h => e h i, fun c => ⟨fun i h => c h i, fun _ _ => rfl⟩,
      fun _ _ _ => rfl⟩
    intro f a b h
    simp only [coindRightAct, reverseMul, G.mul_assoc]
  · refine ⟨ZG, rfl, ZA, rfl, line, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl,
      ⟨fun _ => (1 : Int), fun _ => rfl, ⟨(0 : Fin 1), by exact (one_ne_zero : (1 : Int) ≠ 0)⟩⟩, ?_,
      ⟨fun _ _ => (1 : Int), fun _ _ => rfl, ⟨(0 : Int), (0 : Fin 1), by exact (one_ne_zero : (1 : Int) ≠ 0)⟩⟩, ?_⟩
    · intro F hF e h i
      change Int → Fin 1 → Int at F
      obtain ⟨s, hs⟩ := hF
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply vanish (fun x => F x (0 : Fin 1)) s (fun x => hs x _) _ h
      intro x
      have he := e x (0 : Fin 1)
      change (F (x + 1) (0 : Fin 1) : Int) + 0 + (-(F (x + 0) (0 : Fin 1) + 0) + 0) + 0 = 0 at he
      simp only [add_zero] at he
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact he)
    · intro F hF e h i
      change Int → Fin 1 → Int at F
      obtain ⟨s, hs⟩ := hF
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply vanish (fun x => F x (0 : Fin 1)) s (fun x => hs x _) _ h
      intro x
      have he := e (x + 1) (0 : Fin 1)
      change (F (x + 1 + -1) (0 : Fin 1) : Int) + 0 + (-(F (x + 1 + -0) (0 : Fin 1) + 0) + 0) + 0 = 0 at he
      simp only [neg_zero, add_zero, add_neg_cancel_right] at he
      symm
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact he)
