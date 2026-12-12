import OMAStatements.S_mo_281853
import Mathlib

-- Problem: mo-281853
-- Upstream: https://mathoverflow.net/questions/281853
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_281853
open OMA.S_mo_281853

lemma triple (x y z : Fin 3 → ℝ) :
    cross3 x (cross3 y z) = dot3 x z • y - dot3 x y • z := by
  funext i
  fin_cases i <;> simp [cross3, dot3] <;> ring

lemma combine (a b : ℝ) (x y z : Fin 3 → ℝ) :
    dot3 (a • x + b • y) z = a * dot3 x z + b * dot3 y z := by
  simp [dot3]
  ring

lemma comm (x y : Fin 3 → ℝ) : dot3 x y = dot3 y x := by
  unfold dot3
  ring

lemma expand (T N v : Fin 3 → ℝ) (ht : dot3 T T = 1)
    (hn : dot3 N N = 1) (ho : dot3 T N = 0) (hv : dot3 T v = 0) :
    v = dot3 v N • N + dot3 v (cross3 T N) • cross3 T N := by
  have h : cross3 N (cross3 T N) = T := by
    rw [triple, hn, comm N T, ho, one_smul, zero_smul, sub_zero]
  have e : cross3 v T = dot3 v (cross3 T N) • N - dot3 v N • cross3 T N := by
    simpa only [h] using triple v N (cross3 T N)
  calc
    v = cross3 T (cross3 v T) := by rw [triple, ht, hv, one_smul, zero_smul, sub_zero]
    _ = dot3 v (cross3 T N) • cross3 T N - dot3 v N • cross3 T (cross3 T N) := by
      rw [e]
      generalize dot3 v (cross3 T N) = a
      generalize dot3 v N = b
      funext i
      fin_cases i <;> simp [cross3] <;> ring
    _ = _ := by rw [triple T T N, ho, ht, zero_smul, one_smul, zero_sub, smul_neg,
      sub_neg_eq_add, add_comm]

end OMA.Aux_mo_281853

open OMA.S_mo_281853 OMA.Aux_mo_281853

theorem OMA.solution : type_of% @OMA.S_mo_281853.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k L hk
    constructor
    · exact ⟨(LinearEquiv.refl ℝ L).arrowCongr
        (L.quotientEquivOfIsCompl Lᗮ L.isCompl_orthogonal)⟩
    · have h := L.finrank_add_finrank_orthogonal
      rw [hk, finrank_euclideanSpace_fin] at h
      rw [Module.finrank_linearMap ℝ ℝ, hk, show Module.finrank ℝ Lᗮ = n - k by omega]
  · intro K _ n t d x y hx hy
    have ex : x = (n : K) - t := eq_sub_iff_add_eq.mpr (by rw [add_comm, hx])
    have ey : y = (n : K) - t := eq_sub_iff_add_eq.mpr (by rw [add_comm, hy])
    rw [ex, ey, Nat.cast_succ]
    exact ⟨rfl, rfl, by ring⟩
  · intro T N ht hn ho B
    have hb : dot3 B B = 1 := by
      calc
        _ = dot3 T T * dot3 N N - dot3 T N ^ 2 := by simp [B, cross3, dot3]; ring
        _ = 1 := by rw [ht, hn, ho]; norm_num
    have htb : dot3 T B = 0 := by simp [B, cross3, dot3]; ring
    have hnb : dot3 N B = 0 := by simp [B, cross3, dot3]; ring
    refine ⟨hb, htb, hnb, fun v => expand T N v ht hn ho, ?_⟩
    let f : (Fin 2 → ℝ) →ₗ[ℝ] normalPlane T :=
      { toFun := fun a => a 0 • (⟨N, ho⟩ : normalPlane T) + a 1 • (⟨B, htb⟩ : normalPlane T)
        map_add' := by intros; simp only [Pi.add_apply, add_smul]; abel
        map_smul' := by intros; simp [smul_add, mul_smul] }
    refine ⟨(LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
    · intro a b hab
      have e : a 0 • N + a 1 • B = b 0 • N + b 1 • B := congrArg Subtype.val hab
      funext i
      fin_cases i
      · simpa [combine, hn, comm B N, hnb] using congrArg (fun x => dot3 x N) e
      · simpa [combine, hb, hnb] using congrArg (fun x => dot3 x B) e
    · intro v
      exact ⟨![dot3 v N, dot3 v B], Subtype.ext (expand T N v ht hn ho v.property).symm⟩
