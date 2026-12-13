import OMAStatements.S_mo_267016
import Mathlib

-- Problem: mo-267016
-- Upstream: https://mathoverflow.net/questions/267016
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_267016

namespace OMA.Aux_mo_267016

lemma sf (n : ℕ) (f : Fin n → ℚ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

lemma sr (k : ℕ) (f : ℕ → ℚ) (h : ∀ i, i ≤ k → f i = 0) :
    sumRange k f = 0 := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => rw [sumRange, ih (fun i hi => h i (by omega)), h _ le_rfl, add_zero]

lemma shift (k : ℕ) (f : ℕ → ℚ) :
    sumRange (k+1) f = f 0 + sumRange k (fun i => f (i+1)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, sumRange, add_assoc]

lemma lead (f : FPS) (hf : f 0 = 0) (m : ℕ) :
    (∀ k, k < m → fpsPow f m k = 0) ∧ fpsPow f m m = f 1 ^ m := by
  induction m with
  | zero => simp [fpsPow]
  | succ m ih =>
    simp only [fpsPow, fpsMul]
    constructor
    · intro k hk
      apply sr
      intro i hi
      by_cases e : i = 0
      · simp [e, hf]
      rw [ih.1 _ (by omega), mul_zero]
    rw [shift, hf, zero_mul, zero_add, pow_succ']
    cases m with
    | zero => simp [sumRange, fpsPow]
    | succ m =>
      rw [shift, Nat.add_sub_add_right, Nat.sub_zero, ih.2]
      exact add_eq_left.mpr (sr _ _ (by
        intro i hi
        rw [ih.1 _ (by omega), mul_zero]))

lemma cusp (x y : FPS) (hx : x 0 = 0) (hy : y 0 = 0)
    (h : ∀ k, fpsMul y y k = fpsMul x (fpsMul x x) k) :
    x 1 = 0 ∧ y 1 = 0 := by
  have h2 := h 2
  norm_num [fpsMul, sumRange, hx, hy] at h2
  have e : y 1 = 0 := by grind
  have h3 := h 3
  norm_num [fpsMul, sumRange, hx, hy, e] at h3
  exact ⟨by grind, e⟩

lemma whit (g : Arc 3) (hg : IsSmoothArcAtOrigin g) (h : onWhitney g) :
    arcTangent g 0 = 0 := by
  have h2 := h 2
  norm_num [fpsMul, sumRange, hg.1] at h2
  unfold arcTangent
  grind

def t : FPS := fun k => if k = 1 then 1 else 0
def X : Arc 3 := ![t, 0, 0]
def Y : Arc 3 := ![0, t, 0]
def Z : Arc 3 := ![0, 0, t]
def D : Arc 3 := fun _ => t

lemma zl (f : FPS) : fpsMul 0 f = 0 := by
  funext k
  exact sr _ _ (by simp)

lemma zr (f : FPS) : fpsMul f 0 = 0 := by
  funext k
  exact sr _ _ (by simp)

lemma sx : IsSmoothArcAtOrigin X := by
  exact ⟨by intro i; fin_cases i <;> rfl, 0, by change (1 : ℚ) ≠ 0; exact one_ne_zero⟩
lemma sy : IsSmoothArcAtOrigin Y := by
  exact ⟨by intro i; fin_cases i <;> rfl, 1, by change (1 : ℚ) ≠ 0; exact one_ne_zero⟩
lemma sz : IsSmoothArcAtOrigin Z := by
  exact ⟨by intro i; fin_cases i <;> rfl, 2, by change (1 : ℚ) ≠ 0; exact one_ne_zero⟩

lemma coord {S : (Fin 3 → ℚ) → Prop} {u} (hu : InSpan S u)
    (h : ∀ v, S v → v 0 = 0) : u 0 = 0 := by
  obtain ⟨k,c,v,hv,e⟩ := hu
  rw [e, sf]
  exact Finset.sum_eq_zero fun j _ => by rw [h _ (hv j), mul_zero]

end OMA.Aux_mo_267016
open OMA.Aux_mo_267016

theorem OMA.solution : type_of% @OMA.S_mo_267016.main := by
  have lp {n : ℕ} (a : Fin n → ℚ) (g : Arc n) (hg : ∀ i, g i 0 = 0) :=
    lead (fpsLin a g) (by simp [fpsLin, linEval, sf, hg])
  refine ⟨⟨fun _ m a g hg => lp a g hg m, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro n m hm a R ⟨i,hi⟩ hr ⟨k,c,v,hv,e⟩
    have ker (j : Fin k) : linEval a (v j) = 0 := by
      obtain ⟨g,hg,h,rfl'⟩ := hv j
      have q := h m
      rw [fpsAdd, hr g m hg.1 le_rfl, add_zero, (lp a g hg.1 m).2] at q
      rw [← rfl']
      exact (pow_eq_zero_iff (by omega : m ≠ 0)).mp q
    have pos : 0 < ∑ l, a l * a l :=
      Finset.sum_pos' (fun l _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    apply pos.ne'
    calc
      _ = ∑ l, a l * ∑ j, c j * v j l := by
        apply Finset.sum_congr rfl
        intro l _
        exact congrArg (a l * ·) ((e l).trans (sf _ _))
      _ = ∑ j, c j * linEval a (v j) := by
        simp only [linEval, sf, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      _ = 0 := by simp [ker]
  · intro d a R hr v
    by_cases hz : ∀ i, v i = 0
    · refine ⟨0, 0, 0, by intro j; exact Fin.elim0 j, ?_⟩
      intro i
      simp [hz, linEval, sf]
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    let x : Arc d := fun i k => if k = 1 then v i else 0
    let y := fpsAdd (fpsLin a x) (R v)
    let g : Arc (d+1) := fun i => if h : i.val < d then x ⟨_,h⟩ else y
    have gx (i : Fin d) : g i.castSucc = x i := by simp [g]
    have gy : g (Fin.last d) = y := by simp [g]
    have y0 : y 0 = 0 := by simp [y, fpsAdd, fpsLin, linEval, sf, x, (hr v).1]
    have y1 : y 1 = linEval a v := by simp [y, fpsAdd, fpsLin, x, (hr v).2]
    refine ⟨1, fun _ => 1, fun _ => arcTangent g, fun _ =>
      ⟨g,v,⟨?_, j.castSucc, by rw [gx]; exact hj⟩, ?_, rfl⟩, ?_⟩
    · intro i
      unfold g
      split
      · rfl
      exact y0
    · intro k
      change g (Fin.last d) k = fpsAdd (fpsLin a (fun i => g i.castSucc)) (R v) k
      simp only [gy, gx, y]
    · intro i
      simp only [sf, Fin.sum_univ_one, one_mul, arcTangent, g]
      split
      · rfl
      exact y1.symm
  · intro u
    refine ⟨3, ![u 0 - u 2, u 1 - u 2, u 2],
      ![arcTangent X, arcTangent Y, arcTangent D], ?_, ?_⟩
    · intro j
      fin_cases j
      · exact ⟨X,sx,by intro k; simp [X, zr],rfl⟩
      · exact ⟨Y,sy,by intro k; simp [Y, zl],rfl⟩
      · exact ⟨D,⟨fun _ => rfl, 0, one_ne_zero⟩,fun _ => rfl,rfl⟩
    · intro i
      fin_cases i <;> norm_num [sf, Fin.sum_univ_succ, arcTangent, X, Y, D, t]
      rfl
  · rintro ⟨g,⟨h,i,hi⟩,he⟩
    have q := cusp _ _ (h 0) (h 1) he
    apply hi
    fin_cases i
    · exact q.1
    exact q.2
  · exact ⟨Z,sz,by intro k; simp [Z, zl],rfl,rfl,rfl⟩
  · intro g h he
    exact cusp _ _ (h.1 0) (h.1 1) he
  · intro h
    apply (one_ne_zero : (1 : ℚ) ≠ 0)
    refine coord h ?_
    rintro _ ⟨g,hg,he,rfl⟩
    exact (cusp _ _ (hg.1 0) (hg.1 1) he).1
  · intro u
    constructor
    · intro h
      refine coord h ?_
      rintro _ ⟨g,hg,he,rfl⟩
      exact whit g hg he
    · intro hu
      refine ⟨2, ![u 1, u 2], ![arcTangent Y, arcTangent Z], ?_, ?_⟩
      · intro j
        fin_cases j
        · exact ⟨Y,sy,by intro k; simp [Y, zr],rfl⟩
        exact ⟨Z,sz,by intro k; simp [Z, zl],rfl⟩
      · intro i
        fin_cases i <;> norm_num [sf, Fin.sum_univ_succ, arcTangent, Y, Z, t, hu]
        rfl
