import OMAStatements.S_mo_410121
import Mathlib

-- Problem: mo-410121
-- Upstream: https://mathoverflow.net/questions/410121
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_410121
namespace OMA.Aux_mo_410121

variable {n : ℕ} (L : FinLieAlg n)

lemma sums (f : Fin n → ℚ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]

lemma chain (a : Fin n → ℚ) (i j k : Fin n) : ceD2 L (ceD1 L a) i j k = 0 := by
  have hj := L.jacobi i j k
  simp only [sums] at hj
  simp only [ceD2, ceD1, dot, bracketVec, sums, neg_mul, ← neg_add, Finset.sum_neg_distrib,
    neg_neg, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← mul_zero (a l), ← hj l, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

def derivedSpace : Submodule ℚ (Fin n → ℚ) where
  carrier := {v | InDerived L v}
  zero_mem' := InDerived.zero
  add_mem' := by
    intro x y hx hy
    change InDerived L x at hx
    change InDerived L (x + y)
    induction hx with
    | zero => exact (zero_add y).symm ▸ (show InDerived L y from hy)
    | add_bracket i j r u _ ih =>
      change InDerived L (r • bracketVec L i j + u + y)
      rw [add_assoc]
      exact InDerived.add_bracket i j r _ ih
  smul_mem' := by
    intro s x hx
    change InDerived L x at hx
    change InDerived L (s • x)
    induction hx with
    | zero => change InDerived L (s • (0 : Fin n → ℚ)); rw [smul_zero]; exact .zero
    | add_bracket i j r u _ ih =>
      change InDerived L (s • (r • bracketVec L i j + u))
      rw [smul_add, smul_smul]
      exact InDerived.add_bracket i j (s * r) _ ih

lemma dual (L : FinLieAlg n) : IsPerfectLie L ↔
    ∀ a, IsAbelianLieHom L a → ∀ i, a i = 0 := by
  constructor
  · intro h a ha i
    have van (x) (hx : InDerived L x) : dot a x = 0 := by
      induction hx with
      | zero => simp [dot, sums]
      | add_bracket j k r u _ ih =>
        rw [show dot a _ = r * dot a (bracketVec L j k) + dot a u from by
          simp only [dot, sums, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          simp only [mul_left_comm r]]
        rw [ha, ih, mul_zero, add_zero]
    simpa [dot, sums, Pi.single_apply] using van _ (h (Pi.single i 1))
  · intro h x
    by_contra hx
    have ht : derivedSpace L < ⊤ := lt_top_iff_ne_top.mpr fun e =>
      hx (show x ∈ derivedSpace L by rw [e]; trivial)
    obtain ⟨f, hf, hk⟩ := (derivedSpace L).exists_le_ker_of_lt_top ht
    let b := Pi.basisFun ℚ (Fin n)
    have rep (v) : dot (fun i => f (b i)) v = f v := by
      have e := congrArg f (b.sum_repr v)
      simp only [map_sum, map_smul, smul_eq_mul] at e
      simpa [dot, sums, b, mul_comm] using e
    have hz := h (fun i => f (b i)) (by
      intro i j
      rw [rep]
      apply hk
      change InDerived L (bracketVec L i j)
      simpa using (show InDerived L ((1 : ℚ) • bracketVec L i j + 0) from
        InDerived.add_bracket i j 1 _ .zero))
    exact hf (b.ext fun i => hz i)

lemma equivCE : IsPerfectLie L ↔ IsPerfectCE L := by
  rw [dual]
  simp [IsPerfectCE, IsAbelianLieHom, ceD1]

def sl : FinLieAlg 3 where
  c := sl2Const
  antisymm := by decide +kernel
  jacobi := by decide +kernel

def he : FinLieAlg 3 where
  c := heis3Const
  antisymm := by decide +kernel
  jacobi := by decide +kernel

lemma slPerfect : IsPerfectLie sl := by
  apply (dual sl).mpr
  intro a h i
  have x := h 1 2
  have y := h 0 1
  have z := h 0 2
  change a 0 * 1 + (a 1 * 0 + (a 2 * 0 + 0)) = 0 at x
  change a 0 * 0 + (a 1 * 2 + (a 2 * 0 + 0)) = 0 at y
  change a 0 * 0 + (a 1 * 0 + (a 2 * (-2) + 0)) = 0 at z
  norm_num at x y z
  fin_cases i
  · exact x
  · exact y
  · exact z

lemma heImperfect : ¬IsPerfectLie he := by
  intro h
  have ha : IsAbelianLieHom he (fun i => if i = 0 then 1 else 0) := by
    unfold IsAbelianLieHom
    decide +kernel
  have := (dual he).mp h _ ha 0
  simp at this

lemma vanish (A : PosGradedAlg) (k) (x : A.carrier k) (hx : InGradedSq A k x)
    (low : ∀ i, i < k → ∀ y : A.carrier i, y = A.zero i) : x = A.zero k := by
  induction hx with
  | zero => rfl
  | @add_mul i j k e a b u _ ih =>
    subst k
    rw [ih low, A.add_zero, low i (by omega) a]
    exact A.mul_zero_left b

def cycles (A : AugCDGA) : AugCDGA where
  I := {x : A.I // A.d x = A.zero}
  zero := ⟨_, A.d_zero⟩
  add x y := ⟨A.add x y, by rw [A.d_add, x.property, y.property, A.add_zero]⟩
  mul x y := ⟨A.mul x y, by
    rw [A.d_mul, x.property, y.property, A.mul_zero_left, A.mul_zero_right, A.add_zero]⟩
  d _ := ⟨_, A.d_zero⟩
  add_zero x := Subtype.ext (A.add_zero x)
  mul_zero_left x := Subtype.ext (A.mul_zero_left x)
  mul_zero_right x := Subtype.ext (A.mul_zero_right x)
  d_zero := rfl
  d_add _ _ := Subtype.ext (A.add_zero _).symm
  d_mul x y := by
    apply Subtype.ext
    change A.zero = A.add (A.mul A.zero y.val) (A.mul x.val A.zero)
    rw [A.mul_zero_left, A.mul_zero_right, A.add_zero]

def inclusion (A : AugCDGA) : AugCDGAHom (cycles A) A where
  toFun x := x.val
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d x := x.property.symm

end OMA.Aux_mo_410121
open OMA.Aux_mo_410121

theorem OMA.solution : type_of% @OMA.S_mo_410121.main := by
  refine ⟨?_, fun _ L => ⟨chain L, dual L, equivCE L⟩, ?_,
    ⟨sl, rfl, slPerfect, (equivCE sl).mp slPerfect⟩,
    ⟨he, rfl, ⟨0, 1, 2, by decide +kernel⟩, heImperfect, mt (equivCE he).mpr heImperfect⟩⟩
  · intro A
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h k
      induction k using Nat.strong_induction_on with
      | h k ih => exact fun x => vanish A k x (h k x) ih
    · intro h k x
      rw [h k x]
      exact .zero _
    · intro M z add hz f k x hx
      induction hx with
      | zero => exact f.map_zero _
      | @add_mul i j k e a b u _ ih =>
        subst k
        rw [f.map_add, ih]
        change add _ (f.toFun _ (A.mul a b)) _ = _
        rw [f.map_mul, hz]
  · intro A
    constructor
    · intro h B hb f b
      apply h
      rw [← f.map_d, hb, f.map_zero]
    · intro h x hx
      exact h (cycles A) (fun _ => rfl) (inclusion A) ⟨x, hx⟩
