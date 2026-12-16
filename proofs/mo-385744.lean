import OMAStatements.S_mo_385744
import Mathlib

-- Problem: mo-385744
-- Upstream: https://mathoverflow.net/questions/385744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_385744
open OMA.S_mo_385744
variable (G : GroupData)

lemma headProd {n : Nat} (v : CycSimplex G n) :
    simplexProd G v = G.mul (v 0) (prodFin G (fun i : Fin n => v i.succ)) := by
  induction n with
  | zero => exact (G.one_mul (v 0)).trans (G.mul_one _).symm
  | succ n ih =>
    let w : CycSimplex G n := fun i => v i.castSucc
    change G.mul (simplexProd G w) _ = G.mul _ (G.mul (prodFin G (fun i : Fin n => w i.succ)) (v (Fin.last _)))
    rw [ih, G.mul_assoc]
    rfl

lemma inner (n : Nat) (i : Fin (n+1)) (v : CycSimplex G (n+1)) :
    simplexProd G (faceInner G i v) = simplexProd G v := by
  induction n with
  | zero =>
    have e : i = 0 := Fin.ext (by omega)
    subst i
    exact (G.one_mul _).trans (congrArg (fun a => G.mul a (v 1)) (G.one_mul (v 0)).symm)
  | succ n ih =>
    let w : CycSimplex G (n+1) := fun j => v j.castSucc
    let u : CycSimplex G n := fun j => faceInner G i v j.castSucc
    change G.mul (simplexProd G u) (faceInner G i v (Fin.last _)) =
      G.mul (simplexProd G w) (v (Fin.last _))
    by_cases h : i.val = n+1
    · have e : u = fun j => w j.castSucc := by
        funext j
        exact if_pos (show j.val < i.val by omega)
      have ei : i = Fin.last _ := Fin.ext h
      subst i
      rw [e]
      simp only [faceInner, Fin.val_last, lt_self_iff_false, if_false, if_true]
      exact (G.mul_assoc _ _ _).symm
    · let j : Fin (n+1) := ⟨i.val, by omega⟩
      have e : u = faceInner G j w := by funext a; rfl
      rw [e, ih]
      simp only [faceInner, Fin.val_last, if_neg (show ¬ n+1 < i.val by omega),
        if_neg (Ne.symm h)]
      rfl

lemma rotate (a b : G.carrier) : IsConj G (G.mul a b) (G.mul b a) := by
  refine ⟨b, ?_⟩
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one]

lemma cyclic (n : Nat) (v : CycSimplex G n) :
    IsConj G (simplexProd G v) (simplexProd G (cycOp G v)) := by
  rw [headProd G (cycOp G v)]
  have e : (fun i : Fin n => cycOp G v i.succ) = fun i => v i.castSucc := by
    funext i
    simp [cycOp]
    rfl
  rw [e]
  exact rotate G (prodFin G (fun i : Fin n => v i.castSucc)) (v (Fin.last _))

lemma extra (n : Nat) (v : CycSimplex G n) :
    simplexProd G (extraDeg G v) = simplexProd G v := by
  rw [headProd]
  have e : (fun i : Fin (n+1) => extraDeg G v i.succ) = v := by
    funext i
    simp [extraDeg]
  rw [e]
  exact G.one_mul _

lemma invUniq (a b : G.carrier) (h : G.mul a b = G.one) : G.inv a = b := by
  rw [← G.mul_one (G.inv a), ← h, ← G.mul_assoc, G.inv_mul, G.one_mul]

lemma lastFace (n : Nat) (v : CycSimplex G (n+1)) :
    IsConj G (simplexProd G v) (simplexProd G (faceLast G v)) := by
  have e : faceLast G v = faceInner G 0 (cycOp G v) := by
    funext j
    by_cases h : j.val = 0
    · have hj : j = 0 := Fin.ext h
      subst j
      rfl
    · simp [faceLast, faceInner, cycOp, h]
  rw [e, inner]
  exact cyclic G _ _

variable (M : MixedComplex)
def down {a b : Int} (h : a = b+1) (x : (M.deg a).Carrier) : (M.deg b).Carrier :=
  (M.b b).toFun (h ▸ x)

def up {a b : Int} (h : a+1 = b) (x : (M.deg a).Carrier) : (M.deg b).Carrier :=
  h ▸ (M.B a).toFun x

lemma d0 (n : Int) (x : NegCycChain M (n+1)) :
    negCycD M n x 0 = down M (by unfold negCycDeg; omega) (x 0) := by rfl

lemma ds (n : Int) (x : NegCycChain M (n+1)) (k : Nat) :
    negCycD M n x (k+1) = (M.deg _).add
      (down M (by unfold negCycDeg; omega) (x (k+1)))
      (up M (by unfold negCycDeg; omega) (x k)) := by rfl

lemma dd {a b c : Int} (h : b = c+1) (g : a = b+1) (x : (M.deg a).Carrier) :
    down M h (down M g x) = (M.deg c).zero := by
  subst a b
  exact M.b_sq _ _

lemma uu {a b c : Int} (h : b+1 = c) (g : a+1 = b) (x : (M.deg a).Carrier) :
    up M h (up M g x) = (M.deg c).zero := by
  subst c b
  exact M.B_sq _ _

lemma du {a b c d : Int} (h : b = c+1) (g : a+1 = b) (p : d+1 = c)
    (q : a = d+1) (x : (M.deg a).Carrier) :
    (M.deg c).add (down M h (up M g x)) (up M p (down M q x)) = (M.deg c).zero := by
  subst a c b
  exact M.bB_anticomm _ _

lemma da {a b : Int} (h : a = b+1) (x y : (M.deg a).Carrier) :
    down M h ((M.deg a).add x y) = (M.deg b).add (down M h x) (down M h y) := by
  subst a
  exact (M.b b).map_add _ _

lemma ua {a b : Int} (h : a+1 = b) (x y : (M.deg a).Carrier) :
    up M h ((M.deg a).add x y) = (M.deg b).add (up M h x) (up M h y) := by
  subst b
  exact (M.B a).map_add _ _

lemma az (V : QVec) (x : V.Carrier) : V.add x V.zero = x :=
  (V.add_comm _ _).trans (V.zero_add _)

lemma square (n : Int) (x : NegCycChain M (n+1+1)) (k : Nat) :
    negCycD M n (negCycD M (n+1) x) k = negCycZero M n k := by
  unfold negCycZero
  cases k with
  | zero => rw [d0, d0, dd]
  | succ k =>
    rw [ds, ds, da, dd, QVec.zero_add]
    cases k with
    | zero => rw [d0, du]
    | succ k => rw [ds, ua, uu, az, du]

lemma cycSucc (n : Int) (x : NegCycChain M (n+1)) :
    IsNegCycCycle M (n+1) x ↔ ∀ k, negCycD M n x k = negCycZero M n k := by
  have aux (t : Int) (e : t = n) :
      (∀ k, negCycD M t (fun j => (show negCycDeg (n+1) j = negCycDeg (t+1) j by rw [e]) ▸ x j) k =
        (M.deg (negCycDeg t k)).zero) ↔ ∀ k, negCycD M n x k = negCycZero M n k := by
    subst t
    rfl
  exact aux (n+1-1) (by omega)

lemma hoch {a b : Int} (h : a = b+1) (x : (M.deg a).Carrier) :
    down M h x = (M.deg b).zero ↔ IsHochCycle M a x := by
  subst a
  have aux (t : Int) (e : t = b) :
      down M (show b+1 = b+1 from rfl) x = (M.deg b).zero ↔
      (M.b t).toFun ((show b+1 = t+1 by rw [e]) ▸ x) = (M.deg t).zero := by
    subst t
    rfl
  exact aux (b+1-1) (by omega)

lemma elliptic (H : ∀ a u, (M.B a).toFun u = (M.deg (a+1)).zero)
    (n : Int) (x : NegCycChain M (n+1)) (k : Nat) :
    negCycD M n x k = down M (by unfold negCycDeg; omega) (x k) := by
  have z : ∀ {a b : Int} (h : a+1 = b) (u : (M.deg a).Carrier),
      up M h u = (M.deg b).zero := by
    intro a b h u
    subst b
    exact H _ _
  cases k with
  | zero => exact d0 _ _ _
  | succ k => rw [ds, z, az]

variable (m : Int)
lemma trivialDeg (a : Int) (h : a ≠ 0) (g : a ≠ 1)
    (x : (laurentDeg a).Carrier) : x = (laurentDeg a).zero := by
  cases a with
  | negSucc _ => rfl
  | ofNat k =>
    cases k with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => contradiction
      | succ _ => rfl

lemma ld (n : Int) (x : NegCycChain (laurentMixed m) (n+1)) (k : Nat) :
    negCycD (laurentMixed m) n x (k+1) =
    up (laurentMixed m) (by unfold negCycDeg; omega) (x k) := by
  rw [ds]
  exact (laurentDeg _).zero_add _

lemma uz {a b : Int} (h : a+1 = b) (x : (laurentDeg a).Carrier) :
    up (laurentMixed m) h x = (laurentDeg b).zero ↔
      (m : Rat) = 0 ∨ a ≠ 0 ∨ x = (laurentDeg a).zero := by
  subst b
  by_cases e : a = 0
  · subst a
    change Rat at x
    change (m : Rat) * (x : Rat) = 0 ↔ (m : Rat) = 0 ∨ (0 : Int) ≠ 0 ∨ (x : Rat) = 0
    simp
  · have z : up (laurentMixed m) (show a+1 = a+1 from rfl) x = (laurentDeg (a+1)).zero := by
      cases a with
      | negSucc _ => rfl
      | ofNat k =>
        cases k with
        | zero => contradiction
        | succ _ => rfl
    exact iff_of_true z (.inr (.inl e))

lemma lc (n : Int) (x : NegCycChain (laurentMixed m) n) :
    IsNegCycCycle (laurentMixed m) n x ↔
    ∀ k, (m : Rat) = 0 ∨ negCycDeg n k ≠ 0 ∨ x k = negCycZero (laurentMixed m) n k := by
  obtain ⟨t, rfl⟩ : ∃ t : Int, n = t+1 := ⟨n-1, by omega⟩
  rw [cycSucc]
  constructor
  · intro h k
    have e := h (k+1)
    rw [ld] at e
    exact (uz m _ _).mp e
  · intro h k
    cases k with
    | zero => rfl
    | succ k =>
      rw [ld]
      exact (uz m _ _).mpr (h k)

lemma preimageUp (hm : m ≠ 0) {a b : Int} (h : a+1 = b) (x : (laurentDeg b).Carrier)
    (hx : b ≠ 1 → x = (laurentDeg b).zero) :
    ∃ y : (laurentDeg a).Carrier, up (laurentMixed m) h y = x := by
  subst b
  by_cases e : a = 0
  · subst a
    change Rat at x
    refine ⟨(x / (m : Rat) : Rat), ?_⟩
    change (m : Rat) * (x / (m : Rat)) = x
    exact mul_div_cancel₀ _ (by exact_mod_cast hm)
  · refine ⟨(laurentDeg a).zero, ?_⟩
    rw [hx (by omega)]
    exact (uz m _ _).mpr (.inr (.inl e))

lemma hyper (hm : m ≠ 0) (n : Int) (hn : n ≠ 1)
    (x : NegCycChain (laurentMixed m) n) (hx : IsNegCycCycle (laurentMixed m) n x) :
    IsNegCycBdry (laurentMixed m) n x := by
  have z (k : Nat) (h : negCycDeg n k ≠ 1) : x k = negCycZero (laurentMixed m) n k := by
    rcases (lc m n x).mp hx k with a | b | c
    · exact False.elim (hm (by exact_mod_cast a))
    · exact trivialDeg _ b h _
    · exact c
  have p (k : Nat) := preimageUp m hm
    (show negCycDeg (n+1) k + 1 = negCycDeg n (k+1) by unfold negCycDeg; omega)
    (x (k+1)) (z (k+1))
  choose y hy using p
  refine ⟨y, ?_⟩
  intro k
  cases k with
  | zero => exact (z 0 (by unfold negCycDeg; omega)).symm
  | succ k =>
    exact (ld m n y k).trans (hy k)

lemma nonzeroEntry (a : Int) :
    ∃ x : (laurentDeg a).Carrier, a = 0 ∨ a = 1 → x ≠ (laurentDeg a).zero := by
  by_cases h : a = 0 ∨ a = 1
  · rcases h with rfl | rfl
    all_goals
      refine ⟨(1 : Rat), fun _ => ?_⟩
      exact one_ne_zero (α := Rat)
  exact ⟨(laurentDeg a).zero, fun e => (h e).elim⟩

lemma low (n : Int) (hn : n ≤ 1) :
    ∃ x : NegCycChain (laurentMixed 0) n,
      IsNegCycCycle (laurentMixed 0) n x ∧ ¬ IsNegCycBdry (laurentMixed 0) n x := by
  choose v hv using nonzeroEntry
  refine ⟨fun k => v (negCycDeg n k), (lc _ _ _).mpr (fun _ => .inl (by simp)), ?_⟩
  rintro ⟨y, hy⟩
  let k := (1-n).toNat / 2
  apply hv (negCycDeg n k) (by unfold negCycDeg k; omega)
  refine (hy k).symm.trans ?_
  cases k with
  | zero => rfl
  | succ j =>
    rw [ld]
    exact (uz _ _ _).mpr (.inl (by simp))

lemma tailOne (k : Nat) (x y : (laurentDeg (negCycDeg 1 (k+1))).Carrier) : x = y := by
  have z := trivialDeg (negCycDeg 1 (k+1)) (by unfold negCycDeg; omega)
    (by unfold negCycDeg; omega)
  exact (z x).trans (z y).symm

lemma boundaryOne (x : NegCycChain (laurentMixed m) 1) (hx : IsNegCycBdry (laurentMixed m) 1 x)
    (k : Nat) : x k = negCycZero (laurentMixed m) 1 k := by
  obtain ⟨y, hy⟩ := hx
  cases k with
  | zero => exact (hy 0).symm
  | succ k => exact tailOne k _ _

end OMA.Aux_mo_385744

open OMA.S_mo_385744 OMA.Aux_mo_385744

theorem OMA.solution : type_of% @OMA.S_mo_385744.main := by
  refine ⟨?_, ?_, low, ?_, ?_⟩
  · intro G
    refine ⟨?_, ?_, ?_, inner G, lastFace G, cyclic G, extra G⟩
    · intro x
      refine ⟨G.one, ?_⟩
      rw [invUniq G G.one G.one (G.one_mul _), G.one_mul, G.mul_one]
    · rintro x y ⟨a, rfl⟩
      refine ⟨G.inv a, ?_⟩
      rw [invUniq G (G.inv a) a (G.inv_mul _), ← G.mul_assoc, ← G.mul_assoc,
        G.inv_mul, G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]
    · rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
      have e : G.inv (G.mul b a) = G.mul (G.inv a) (G.inv b) := by
        apply invUniq
        rw [G.mul_assoc, ← G.mul_assoc a, G.mul_inv, G.one_mul, G.mul_inv]
      refine ⟨G.mul b a, ?_⟩
      simp only [e, G.mul_assoc]
  · intro M
    refine ⟨square M, ?_⟩
    intro H
    refine ⟨?_, ?_, ?_⟩
    · intro n x
      obtain ⟨t, rfl⟩ : ∃ t : Int, n = t+1 := ⟨n-1, by omega⟩
      rw [cycSucc]
      apply forall_congr'
      intro k
      rw [elliptic M H]
      exact hoch _ _ _
    · rintro n x ⟨y, hy⟩ k
      have e := hy k
      rw [elliptic M H] at e
      unfold down at e
      exact ⟨_, e⟩
    · intro n y x
      apply forall_congr'
      intro k
      rw [elliptic M H]
      rfl
  · intro n hn x k
    exact trivialDeg (negCycDeg n k) (by unfold negCycDeg; omega)
      (by unfold negCycDeg; omega) _
  · intro m hm
    refine ⟨hyper m hm, ?_, ?_, boundaryOne m, ?_⟩
    · exact (lc _ _ _).mpr (fun k => .inr (.inl (by unfold negCycDeg; omega)))
    · intro h
      exact one_ne_zero (α := Rat) (boundaryOne m _ h 0)
    · intro x _
      refine ⟨x 0, ?_⟩
      intro k
      cases k with
      | zero => exact (Rat.mul_one (x 0)).symm
      | succ k => exact tailOne k _ _
