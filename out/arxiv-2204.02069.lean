import OMAStatements.S_arxiv_2204_02069
import Mathlib
-- ID: arxiv-2204.02069
-- UTC: 2026-12-22T16:40:58Z
-- SHA: 2aee92a587891f8c5750be2cf682144c084c9d58
-- Model: GPT-6

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_02069.main := by
  intro G S X _ _ φ _ a h
  have diag (ν : G) : Commute (inl ν) a ↔ φ a.right ν = ν := by
    constructor
    · intro hc
      have e := congrArg SemidirectProduct.left hc.eq
      simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] at e
      rw [mul_comm ν] at e
      exact (mul_left_cancel e).symm
    · intro he
      apply SemidirectProduct.ext <;> simp [he, mul_comm ν]
  have central (b : G ⋊[φ] S) : Commute b a ↔
      ∃ (ν : G) (m : ℤ), φ a.right ν = ν ∧ b = inl ν * a ^ m := by
    constructor
    · intro hb
      obtain ⟨m, hm⟩ := h b.right (hb.map rightHom)
      let c := b * (a ^ m)⁻¹
      have hc : c.right = 1 := by
        change rightHom (b * (a ^ m)⁻¹) = 1
        rw [map_mul, map_inv, map_zpow]
        exact mul_inv_eq_one.mpr hm
      have he : inl c.left = c := by
        apply SemidirectProduct.ext
        · rfl
        · exact hc.symm
      refine ⟨c.left, m, (diag _).mp ?_, ?_⟩
      · rw [he]
        exact hb.mul_left (((Commute.refl a).zpow_left m).inv_left)
      · rw [he]
        exact (inv_mul_cancel_right b (a ^ m)).symm
    · rintro ⟨ν, m, hn, rfl⟩
      exact ((diag ν).mpr hn).mul_left ((Commute.refl a).zpow_left m)
  refine ⟨central, ?_⟩
  intro x y hx
  constructor
  · rintro ⟨b, hb, hy⟩
    obtain ⟨ν, m, hn, rfl⟩ := (central b).mp hb
    refine ⟨ν, hn, ?_⟩
    have hp : a ^ m • x = x := (MulAction.stabilizer _ x).zpow_mem hx m
    rwa [mul_smul, hp] at hy
  · rintro ⟨ν, hn, hy⟩
    exact ⟨_, (diag ν).mpr hn, hy⟩
