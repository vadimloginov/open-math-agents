import OMAStatements.S_mo_326826
import Mathlib

-- Problem: mo-326826
-- Upstream: https://mathoverflow.net/questions/326826
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_326826

namespace OMA.Aux_mo_326826

lemma twice (b : Bool) (i : ℕ) {n : ℕ} (x : Fin n → ℚ) :
    signTwist b i (signTwist b i x) = x := by
  unfold signTwist
  split <;> simp

end OMA.Aux_mo_326826

theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro Obj Hom idM prodObj prodHom dim H G K hid gid inj hn gn he ht M N f i x
    obtain ⟨T, m, hm⟩ := ht
    have evenEq (j : ℕ) (hj : j % 2 = 0) {A B : Obj} (g : Hom A B)
        (z : Fin (dim B j) → ℚ) : G g j z = H g j z := by
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
      exact he g k z
    by_cases hi : i % 2 = 0
    · exact evenEq i hi f x
    let y : Fin (dim T (2 * m + 1)) → ℚ := fun _ => 1
    have h := evenEq (i + (2 * m + 1)) (by omega) (prodHom f (idM T))
      (K N T i (2 * m + 1) (pureTensor x y))
    rw [gn, hn, gid, hid] at h
    have htens := inj M T i (2 * m + 1) _ _ h
    funext a
    simpa [pureTensor, y] using congrFun (congrFun htens a) ⟨0, hm⟩
  · intro b
    refine ⟨by cases b <;> rfl, ?_⟩
    intro p q x y
    funext i
    have hi : 0 < torusDim (p + q) := Nat.zero_lt_of_lt i.isLt
    have bound : p + q < 3 := by
      by_contra! h
      obtain ⟨k, hk⟩ : ∃ k, p + q = k + 3 := ⟨p + q - 3, by omega⟩
      rw [hk] at hi
      exact Nat.not_lt_zero _ hi
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    interval_cases p <;> interval_cases q <;> cases b <;>
      simp [signTwist, torusCup]
  · intro Obj Hom idM comp dim H ε hid hc G
    refine ⟨?_, ?_, ?_⟩
    · intro M i x
      simp only [G, hid, OMA.Aux_mo_326826.twice]
    · intro M N P g f i x
      simp only [G, hc, OMA.Aux_mo_326826.twice]
    · intro M N f k x
      simp [G, signTwist]
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    norm_num [signTwist, e1Torus] at h0
