import OMAStatements.S_mo_512906
import Mathlib

-- Problem: mo-512906
-- Upstream: https://mathoverflow.net/questions/512906
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA

theorem seg512906 {P : ℂ × ℂ × ℂ → Prop} (g : {p // P p} → ℤ) (hg : S_mo_512906.cocycle g)
    (c : ℂ → ℂ × ℂ × ℂ) (hc : Continuous c) (h : ∀ t, P (c t)) :
    g ⟨c 0, h 0⟩ = g ⟨c 1, h 1⟩ := by
  have := hg (fun t => ⟨c ((t : ℝ) : ℂ), h _⟩)
    ((hc.comp (Complex.continuous_ofReal.comp continuous_subtype_val)).subtype_mk _)
  simpa using this

theorem reg512906 (p : S_mo_512906.Regular) : p.val.1 = 0 ∨ p.val.1 = 1 := by
  obtain ⟨⟨x, y, z⟩, hxy, hs⟩ := p
  rcases mul_eq_zero.mp hxy with h | h
  · left; exact h
  · right; simp only at h hs ⊢; rw [h] at hs; simpa using hs

theorem path512906 (γ : unitInterval → S_mo_512906.Regular) (hγ : Continuous γ) :
    (γ 0).val.1 = (γ 1).val.1 := by
  by_contra hne
  have hpre := isPreconnected_range (f := fun t => ((γ t).val.1).re)
    (Complex.continuous_re.comp (continuous_fst.comp (continuous_subtype_val.comp hγ)))
  have hmem : (1/2 : ℝ) ∈ Set.range (fun t => ((γ t).val.1).re) := by
    rcases reg512906 (γ 0) with h0 | h0 <;> rcases reg512906 (γ 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact hpre.Icc_subset (a := 0) (b := 1) ⟨0, by simp [h0]⟩ ⟨1, by simp [h1]⟩
        ⟨by norm_num, by norm_num⟩
    · exact hpre.Icc_subset (a := 0) (b := 1) ⟨1, by simp [h1]⟩ ⟨0, by simp [h0]⟩
        ⟨by norm_num, by norm_num⟩
    · exact absurd (h0.trans h1.symm) hne
  obtain ⟨t, ht⟩ := hmem
  rcases reg512906 (γ t) with h | h <;> simp [h] at ht

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_512906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hxy hne
    have hs : x + y ≠ 0 := by
      rcases mul_eq_zero.mp hxy with h | h
      · subst h; simpa using hne
      · subst h; simpa using hne
    refine ⟨(x + y)⁻¹, ⟨inv_ne_zero hs, ⟨⟨_, ?_⟩, rfl⟩⟩, ?_⟩
    · exact ⟨by rw [mul_mul_mul_comm, hxy, mul_zero], by rw [← mul_add, inv_mul_cancel₀ hs]⟩
    · rintro r ⟨hr, p, hp⟩
      have := p.2.2
      rw [hp] at this
      exact eq_inv_of_mul_eq_one_left (by rw [mul_add]; exact this)
  · intro a b
    refine ⟨fun γ hγ => ?_, by simp [OMA.S_mo_512906.classes, OMA.S_mo_512906.left],
      by simp [OMA.S_mo_512906.classes, OMA.S_mo_512906.right]⟩
    simp only [OMA.S_mo_512906.classes, OMA.path512906 γ hγ]
  · intro f hf
    funext p
    obtain ⟨⟨x, y, z⟩, hxy, hs⟩ := p
    simp only [OMA.S_mo_512906.classes]
    split_ifs with h
    · subst h
      have hy : y = 1 := by simpa using hs
      subst hy
      have := OMA.seg512906 f hf (fun t => ((0:ℂ), (1:ℂ), t * z)) (by fun_prop) (fun t => by simp)
      simpa [OMA.S_mo_512906.right] using this.symm
    · have hy : y = 0 := by
        rcases mul_eq_zero.mp hxy with h' | h'
        · exact absurd h' h
        · exact h'
      subst hy
      have hx : x = 1 := by simpa using hs
      subst hx
      have := OMA.seg512906 f hf (fun t => ((1:ℂ), (0:ℂ), t * z)) (by fun_prop) (fun t => by simp)
      simpa [OMA.S_mo_512906.left] using this.symm
  · rintro ⟨g, hg, hgc⟩
    have s1 := OMA.seg512906 g hg (fun t => ((1:ℂ), (0:ℂ), t)) (by fun_prop) (fun t => by simp)
    have s2 := OMA.seg512906 g hg (fun t => (1 - t, (0:ℂ), (1:ℂ))) (by fun_prop) (fun t => by simp)
    have s3 := OMA.seg512906 g hg (fun t => ((0:ℂ), t, (1:ℂ))) (by fun_prop) (fun t => by simp)
    have s4 := OMA.seg512906 g hg (fun t => ((0:ℂ), (1:ℂ), 1 - t)) (by fun_prop) (fun t => by simp)
    have e1 := hgc (OMA.S_mo_512906.left 0) ⟨((1:ℂ), (0:ℂ), (0:ℂ)), by simp⟩ rfl
    have e2 := hgc (OMA.S_mo_512906.right 0) ⟨((0:ℂ), (1:ℂ), (0:ℂ)), by simp⟩ rfl
    simp [OMA.S_mo_512906.classes, OMA.S_mo_512906.left, OMA.S_mo_512906.right] at e1 e2
    simp only [sub_zero, sub_self] at s1 s2 s3 s4
    omega
