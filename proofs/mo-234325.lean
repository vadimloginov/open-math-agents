import OMAStatements.S_mo_234325
import Mathlib

-- Problem: mo-234325
-- Upstream: https://mathoverflow.net/questions/234325
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


open OMA.S_mo_234325
namespace OMA.Aux_mo_234325

def mat (x y z a b : ℚ) : SL3 :=
  ⟨![![x,a,y], ![0,z,b], ![0,0,-(x+z)]], by simp⟩

def e4 : Fin 4 → SL3 :=
  ![mat 1 0 0 0 0, mat 0 1 0 0 0, mat 0 0 0 1 0, mat 0 0 0 0 1]

def c4 (i j : Fin 4) : Fin 4 → ℚ :=
  ![![0, ![0,2,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,-2,0,0],0,0,0],
    ![![0,0,-1,0],0,0,![0,1,0,0]],
    ![![0,0,0,-1],0,![0,-1,0,0],0]] i j

def L4 : LieStruct ℚ 4 where
  c := c4
  skew := by decide +kernel
  jacobi := by decide +kernel

theorem sub4 : IsSL3Subalgebra L4 e4 := by
  constructor
  · intro f h i
    fin_cases i
    · simpa [Fin.sum_univ_succ, e4, mat] using h 0 0
    · simpa [Fin.sum_univ_succ, e4, mat] using h 0 2
    · simpa [Fin.sum_univ_succ, e4, mat] using h 0 1
    · simpa [Fin.sum_univ_succ, e4, mat] using h 1 2
  · decide +kernel

def r4 : Fin 4 → Fin 4 → ℚ :=
  ![![0,-1/2,0,0], ![1/2,0,0,0], ![0,0,0,-1], ![0,0,1,0]]

theorem inv4 : IsMatInv (coboundaryForm L4 ![0,1,0,0]) r4 := by
  unfold IsMatInv
  decide +kernel

variable {k : Type} [Field k] {m : ℕ} {B R : Fin m → Fin m → k}

lemma cancel (h : IsMatInv B R) (f : Fin m → k)
    (hf : ∀ a, ∑ i, R i a * f i = 0) (j : Fin m) : f j = 0 := by
  calc
    f j = ∑ i, (∑ a, R i a * B a j) * f i := by simp [h.2]
    _ = ∑ a, B a j * ∑ i, R i a * f i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp [hf]

def tr (R : Fin m → Fin m → k) (f : Fin m → Fin m → Fin m → k)
    (a b c : Fin m) : k :=
  ∑ i, R i a * ∑ j, R j b * ∑ l, R l c * f i j l

lemma rotate (f : Fin m → Fin m → Fin m → k) (a b c : Fin m) :
    tr R (fun i j l => f j l i) a b c = tr R f b c a := by
  simp only [tr, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  ring

def form (L : LieStruct k m) (B : Fin m → Fin m → k) (i j l : Fin m) :=
  ∑ s, L.c i j s * B s l

lemma reduceForm (L : LieStruct k m) (h : IsMatInv B R) (a b c : Fin m) :
    tr R (form L B) a b c = ∑ i, ∑ j, R i a * R j b * L.c i j c := by
  have aux (i j : Fin m) : ∑ l, R l c * form L B i j l = L.c i j c := by
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ s, L.c i j s * ∑ l, B s l * R l c := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by simp [h.1]
  simp only [tr, aux, Finset.mul_sum, mul_assoc]

def cyc (f : Fin m → Fin m → Fin m → k) (i j l : Fin m) :=
  f i j l + f j l i + f l i j

lemma transform (L : LieStruct k m) (hr : IsSkew R) (h : IsMatInv B R)
    (a b c : Fin m) :
    tr R (cyc (form L B)) a b c =
    ∑ p, ∑ q, (R p b * R q c * L.c p q a +
       R a p * R q c * L.c p q b +
       R a p * R b q * L.c p q c) := by
  let f := form L B
  have rot : tr R (fun i j l => f l i j) a b c = tr R f c a b :=
    (rotate (R := R) (fun i j l => f j l i) a b c).trans (rotate f b c a)
  calc
    _ = tr R f a b c + tr R (fun i j l => f j l i) a b c +
        tr R (fun i j l => f l i j) a b c := by
      simp only [tr, cyc, f, mul_add, Finset.sum_add_distrib]
    _ = _ := by
      rw [rot, rotate f a b c]
      simp only [f, reduceForm L h, Finset.sum_add_distrib]
      rw [add_comm (∑ i, ∑ j, R i a * R j b * L.c i j c), add_right_comm,
        Finset.sum_comm (f := fun i j => R i c * R j a * L.c i j b)]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [hr p a, L.skew q p]
        ring
      · apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [hr p a, hr q b]
        ring

lemma equiv (L : LieStruct k m) (hb : IsSkew B) (hr : IsSkew R) (h : IsMatInv B R) :
    Is2Cocycle L B ↔ IsCYBE L R := by
  have aux : Is2Cocycle L B ↔ ∀ i j l, cyc (form L B) i j l = 0 := by
    simp only [Is2Cocycle, hb, true_and, cyc, form, Finset.sum_add_distrib]
  rw [aux]
  constructor
  · intro hf
    refine ⟨hr, fun a b c => ?_⟩
    rw [← transform L hr h]
    simp [tr, hf]
  · intro hy i j l
    apply cancel h _ _ l
    intro c
    apply cancel h _ _ j
    intro b
    apply cancel h _ _ i
    intro a
    exact (transform L hr h a b c).trans (hy.2 a b c)

lemma cob (L : LieStruct k m) (g : Fin m → k) :
    Is2Cocycle L (coboundaryForm L g) := by
  constructor
  · intro i j
    unfold coboundaryForm
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [L.skew i j, neg_mul]
  · intro i j l
    simp only [coboundaryForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    simpa only [Finset.sum_mul, add_mul, mul_assoc, zero_mul] using
      congrArg (fun x => x * g t) (L.jacobi i j l t)

def e2 : Fin 2 → SL3 := ![mat 1 0 (-1) 0 0, mat 0 0 0 1 0]

def L2 : LieStruct ℚ 2 where
  c := ![![0, ![0,2]], ![![0,-2],0]]
  skew := by decide +kernel
  jacobi := by decide +kernel

theorem sub2 : IsSL3Subalgebra L2 e2 := by
  constructor
  · intro f h i
    fin_cases i
    · simpa [Fin.sum_univ_succ, e2, mat] using h 0 0
    · simpa [Fin.sum_univ_succ, e2, mat] using h 0 1
  · decide +kernel

def r2 : Fin 2 → Fin 2 → ℚ := ![![0,-1/2], ![1/2,0]]

end OMA.Aux_mo_234325

open OMA.Aux_mo_234325

theorem OMA.solution : type_of% @OMA.S_mo_234325.main := by
  refine ⟨fun L _ _ => OMA.Aux_mo_234325.equiv L, ?_, ?_, ?_⟩
  · intro k _ m L g
    exact ⟨cob L g, fun _ hr h =>
      (OMA.Aux_mo_234325.equiv L (cob L g).1 hr h).mp (cob L g)⟩
  · have hr : IsSkew r2 := by unfold IsSkew; decide +kernel
    have h : IsMatInv (coboundaryForm L2 ![0,1]) r2 := by
      unfold IsMatInv
      decide +kernel
    exact ⟨L2, e2, ![0,1], r2, sub2, hr, h,
      (OMA.Aux_mo_234325.equiv L2 (cob L2 _).1 hr h).mp (cob L2 _)⟩
  · have hr : IsSkew r4 := by unfold IsSkew; decide +kernel
    exact ⟨L4, e4, ![0,1,0,0], r4, sub4, hr, inv4,
      (OMA.Aux_mo_234325.equiv L4 (cob L4 _).1 hr inv4).mp (cob L4 _)⟩
