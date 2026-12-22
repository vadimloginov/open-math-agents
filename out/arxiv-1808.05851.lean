import OMAStatements.S_arxiv_1808_05851
import Mathlib
-- ID: arxiv-1808.05851
-- UTC: 2026-12-22T16:04:06Z
-- Source: 96c7b76d2a025a2fcaa786c9a877ab4a843c6f5e
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05851.main := by
  intro K V _ _ _ _ p m _ hp hm ω hAlt hω
  let j : Fin m := ⟨0, hm⟩
  constructor
  · intro h hd
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hc : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).mpr hd
    have hz : (∑ _i : Fin m, v) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, hc, zero_smul]
    apply hv
    exact congrFun (h (fun _ => v) hz (by
      intro y hy
      rw [← map_sum, hy, map_zero])) j
  · intro hd x hx ho
    have hc : (m : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p m).mp hd
    have he (i : Fin m) : x i = x j := by
      apply sub_eq_zero.mp
      apply hω.1
      intro v
      have ht := ho (fun k => (if i = k then v else 0) - (if j = k then v else 0))
        (by simp [Finset.sum_sub_distrib])
      rw [map_sub, LinearMap.sub_apply]
      have aux (a k : Fin m) : ω (x k) (if a = k then v else 0) = (if a = k then ω (x k) v else 0) := by split <;> simp
      simpa only [map_sub, aux, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] using ht
    have hz : (m : K) • x j = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      rw [← Fintype.card_fin m, ← Finset.card_univ, ← Finset.sum_const]
      exact (Finset.sum_congr rfl (fun i _ => (he i).symm)).trans hx
    funext i
    exact (he i).trans ((smul_eq_zero.mp hz).resolve_left hc)
