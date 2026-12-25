import OMAStatements.S_mo_279410
-- ID: mo-279410
-- UTC: 2026-12-25T21:55:17Z
-- SHA: 3d7c5de484fae44671b5c0e1d8278b9726e6f95e
-- Model: GPT-6
-- For Heisenberg-type lattice shears, even a nonhomogeneous descending
-- metric cannot have a uniform Euclidean lower bound in these coordinates.
-- The Einstein equation alone does not supply that bound.
open OMA.S_mo_279410

theorem OMA.partial_1 {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (φ : G ≃ₜ Point n) (Γ : Subgroup G) (g : Coefficients n)
    (hd : Descends φ Γ g) (i j : Fin n) (hne : i ≠ j)
    (hs : ∀ m : ℕ, ∃ γ ∈ Γ, ∃ b : ℝ, ∀ x : Point n,
      φ (φ.symm x * γ) j = x j + (m : ℝ) * x i + b) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x v : Point n, c * (∑ a, (v a)^2) ≤
      ∑ a, ∑ b, g x a b * v a * v b := by
  rintro ⟨c,hc,hl⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (g 0 i i / c)
  obtain ⟨γ,hγ,b,hb⟩ := hs m
  let R : Point n → Point n := fun x => φ (φ.symm x * γ)
  let v : Point n := fun a => partialAt (fun y => R y a) 0 i
  have vj : v j = (m : ℝ) := by
    have e : (fun y => R y j) = fun x : Point n => x j + (m : ℝ) * x i + b := funext hb
    change partialAt (fun y => R y j) 0 i = _
    rw [e, partialAt]
    have d := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) j (0 : Point n)).add
      ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i (0 : Point n)).const_mul (m : ℝ))).add_const b
    erw [d.fderiv]
    simp [Pi.single_apply, hne, Ne.symm hne]
  have eq : g 0 i i = ∑ a, ∑ k, g (R 0) a k * v a * v k := hd γ hγ 0 i i
  have bound := hl (R 0) v
  rw [← eq] at bound
  have hj : (v j)^2 ≤ ∑ a, (v a)^2 :=
    Finset.single_le_sum (f := fun a => (v a)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [vj] at hj
  have sq : (m : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left (sq.trans hj) hc.le).trans bound))
    ((div_lt_iff₀' hc).mp hm)

#print axioms OMA.partial_1
