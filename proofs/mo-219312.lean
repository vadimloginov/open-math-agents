import OMAStatements.S_mo_219312
import Mathlib

-- Problem: mo-219312
-- Upstream: https://mathoverflow.net/questions/219312
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_219312

theorem OMA.solution : type_of% @OMA.S_mo_219312.main := by
  intro k V ι _ _ _ _ _ b B G hG _ A
  let T : V →ₗ[k] V :=
    { toFun := fun v => ∑ i, ∑ j, A i j • (B (b j) v • b i)
      map_add' := by intros; simp [add_smul, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }
  have ht (v : V) : contractRight B v (diagTensor b A) = T v := by
    simp [diagTensor, OMA.S_mo_219312.contractRight, T]
  have hc (i l : ι) : b.repr (T (b l)) i = (A * G) i l := by
    simp [T, Matrix.mul_apply, hG, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp_rw [ht]
  constructor
  · intro h
    have hm : A * G = 1 := by
      ext i l
      rw [← hc, h]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    calc
      A = A * (G * ⅟G) := by rw [mul_invOf_self, mul_one]
      _ = ⅟G := by rw [← mul_assoc, hm, one_mul]
  · rintro rfl
    have he : T = LinearMap.id := by
      apply b.ext
      intro l
      apply b.repr.injective
      ext i
      rw [hc, invOf_mul_self]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    intro v
    rw [he]
    rfl
