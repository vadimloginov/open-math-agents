import Mathlib

-- ID: mo-480766
-- UTC: 2026-12-26T09:18:01.123Z
-- SHA: 9a845704e3f38145661c09b724460d10d418177e
-- Model: GPT-6
-- For w = -y split the two coprime factors into Gaussian norms.
-- Missing: produce such pairs with square real part for unbounded w.
theorem OMA.partial_1 (w x : ℤ) (hw : 1 < w) :
    (∃ z : ℤ, x^4 + (-w)^3 + z^2 + 1 = 0) ↔
    ∃ a b : GaussianInt, (a*b).re = x^2 ∧
      ((a.norm = w-1 ∧ b.norm = w^2+w+1) ∨
       (a.norm = 3*(w-1) ∧ 3*b.norm = w^2+w+1)) := by
  constructor
  · rintro ⟨z, hz⟩
    let u : GaussianInt := ⟨x^2,z⟩
    have hu : u.norm = (w-1)*(w^2+w+1) := by
      simp only [u, Zsqrtd.norm]
      linear_combination hz
    have split (A B : ℤ) (ha : 0 < A) (hc : IsCoprime A B) (he : u.norm = A*B) :
        ∃ a b : GaussianInt, (a*b).re = x^2 ∧ a.norm = A ∧ b.norm = B := by
      have hd : u ∣ (A : GaussianInt) * (B : GaussianInt) := by
        rw [← Int.cast_mul, ← he, Zsqrtd.norm_eq_mul_conj]
        exact dvd_mul_right _ _
      obtain ⟨a,b,h1,h2,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      rw [hab, Zsqrtd.norm_mul] at he
      have nd (c : GaussianInt) (n : ℤ) (h : c ∣ (n : GaussianInt)) : c.norm ∣ n*n := by
        obtain ⟨d,hd⟩ := h
        rw [← Zsqrtd.norm_intCast (d := -1), hd, Zsqrtd.norm_mul]
        exact dvd_mul_right _ _
      have hA : a.norm = A := by
        apply Int.dvd_antisymm (GaussianInt.norm_nonneg a) ha.le
        · apply ((hc.mul_left hc).of_isCoprime_of_dvd_left (nd a A h1)).dvd_of_dvd_mul_right
          rw [← he]
          exact dvd_mul_right _ _
        · apply ((hc.mul_right hc).of_isCoprime_of_dvd_right (nd b B h2)).dvd_of_dvd_mul_right
          rw [he]
          exact dvd_mul_right _ _
      rw [hA] at he
      exact ⟨a,b,by rw [← hab],hA,mul_left_cancel₀ ha.ne' he⟩
    by_cases h : 3 ∣ w-1
    · obtain ⟨t,ht⟩ := h
      have ew : w = 3*t+1 := by omega
      let B := 3*t^2+3*t+1
      have hb : 3*B = w^2+w+1 := by rw [ew]; unfold B; ring
      have hc : IsCoprime (3*(w-1)) B := by
        refine ⟨t*(t+1)^2, 1-3*t*(t+1), ?_⟩
        rw [ew]; unfold B; ring
      obtain ⟨a,b,r,s,v⟩ := split _ _ (by omega) hc (by rw [hu, ← hb]; ring)
      exact ⟨a,b,r,Or.inr ⟨s,v.symm ▸ hb⟩⟩
    · have hc : IsCoprime (w-1) (w^2+w+1) := by
        obtain ⟨j,k,hk⟩ : ∃ j k : ℤ, j*(w-1)+k*3=1 := by
          by_cases h' : (w-1)%3 = 1
          · exact ⟨1,-((w-1)/3),by omega⟩
          · exact ⟨-1,(w-1)/3+1,by omega⟩
        exact ⟨j-k*(w+2),k,by linear_combination hk⟩
      obtain ⟨a,b,r,s,v⟩ := split _ _ (by omega) hc hu
      exact ⟨a,b,r,Or.inl ⟨s,v⟩⟩
  · rintro ⟨a,b,h,h'⟩
    refine ⟨(a*b).im, ?_⟩
    have hn : (a*b).norm = (w-1)*(w^2+w+1) := by
      rw [Zsqrtd.norm_mul]
      rcases h' with ⟨r,s⟩ | ⟨r,s⟩
      · rw [r,s]
      · rw [r,← s]; ring
    rw [Zsqrtd.norm, h] at hn
    linear_combination hn

#print axioms OMA.partial_1
