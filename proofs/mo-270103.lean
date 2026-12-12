import OMAStatements.S_mo_270103
import Mathlib

-- Problem: mo-270103
-- Upstream: https://mathoverflow.net/questions/270103
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_270103
open OMA.S_mo_270103

lemma swap (a b x : ℚ × ℚ) : qiMul a (qiMul b x) = qiMul b (qiMul a x) := by
  ext <;> simp [qiMul] <;> ring

lemma bij (a : ℚ × ℚ) (ha : a ≠ (0, 0)) : Function.Bijective (qiMul a) := by
  have hn : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := by
    intro h
    apply ha
    ext
    · nlinarith [sq_nonneg a.2]
    · nlinarith [sq_nonneg a.1]
  let b := (a.1 / (a.1 ^ 2 + a.2 ^ 2), -a.2 / (a.1 ^ 2 + a.2 ^ 2))
  have hr : Function.RightInverse (qiMul b) (qiMul a) := by
    intro x
    ext <;> simp only [qiMul, b] <;> field_simp <;> ring
  have hl : Function.LeftInverse (qiMul b) (qiMul a) := by
    intro x
    rw [swap]
    exact hr x
  exact ⟨hl.injective, hr.surjective⟩

lemma zeroMul (a : ℚ × ℚ) : qiMul a (0, 0) = (0, 0) := by simp [qiMul]

lemma subEq (a b : ℚ × ℚ) : qiSub a b = (0, 0) ↔ a = b := by
  simp [qiSub, sub_eq_zero, Prod.ext_iff]

lemma middle (a b : ℚ × ℚ) (ha : a ≠ (1, 0)) (p : (ℚ × ℚ) × (ℚ × ℚ)) :
    locD1 a b p = (0, 0) ↔ ∃ x, locD0 a b x = p := by
  have h := bij (qiSub a (1, 0)) (mt (subEq _ _).mp ha)
  unfold locD1
  rw [subEq]
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := h.2 p.1
    refine ⟨x, Prod.ext hx (h.1 ?_)⟩
    change qiMul _ (qiMul (qiSub b (1, 0)) x) = _
    rw [swap, hx, hp]
  · rintro ⟨x, rfl⟩
    exact swap _ _ _

lemma away (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : dbarEig (0, 0) m n ≠ (0, 0) := by
  simp [dbarEig]
  tauto

end OMA.Aux_mo_270103

open OMA.S_mo_270103 OMA.Aux_mo_270103

theorem OMA.solution : type_of% @OMA.S_mo_270103.main := by
  have atZero (f : ℤ × ℤ → ℚ × ℚ) : dbarOp (0, 0) f (0, 0) = (0, 0) := by
    simp [dbarOp, dbarEig, qiMul]
  refine ⟨?_, ?_, ?_, by norm_num [delEig0], ?_⟩
  · intro a b ha
    have h := bij (qiSub a (1, 0)) (mt (subEq _ _).mp ha)
    refine ⟨fun x => (middle a b ha _).2 ⟨x, rfl⟩, ?_, middle a b ha, ?_⟩
    · intro x hx
      apply h.1
      rw [zeroMul]
      exact congrArg Prod.fst hx
    · intro z
      obtain ⟨x, hx⟩ := h.2 z
      exact ⟨((0, 0), x), by simp only [locD1, zeroMul, hx]; simp [qiSub]⟩
  · intro t ht hu
    have he (m n : ℤ) : dbarEig t m n ≠ (0, 0) := by
      intro h
      simp [dbarEig] at h
      rw [show t.1 = -(m : ℚ) by linarith [h.1], show t.2 = (n : ℚ) by linarith [h.2],
        neg_mul_neg] at ht hu
      have lo : 0 < m * m + n * n := by exact_mod_cast ht
      have hi : m * m + n * n < 1 := by exact_mod_cast hu
      omega
    have inj : Function.Injective (dbarOp t) := by
      intro f g h
      funext p
      exact (bij _ (he p.1 p.2)).1 (congrFun h p)
    refine ⟨he, fun _ _ h => inj h, ?_, ?_⟩
    · intro g
      choose f hf using fun p : ℤ × ℤ => (bij _ (he p.1 p.2)).2 (g p)
      exact ⟨f, funext hf⟩
    · intro f hf
      apply inj
      rw [hf]
      exact funext fun _ => (zeroMul _).symm
  · refine ⟨by simp [dbarEig], away, ?_, ?_, ?_⟩
    · intro f
      constructor
      · intro hf m n h
        apply (bij _ (away m n h)).1
        rw [zeroMul]
        exact congrFun hf (m, n)
      · intro hf
        funext ⟨m, n⟩
        by_cases h : m ≠ 0 ∨ n ≠ 0
        · simp only [dbarOp, hf m n h, zeroMul]
        · push Not at h
          obtain ⟨rfl, rfl⟩ := h
          exact atZero f
    · intro g
      constructor
      · rintro ⟨f, rfl⟩
        exact atZero f
      · intro hg
        have ex (p : ℤ × ℤ) : ∃ x, qiMul (dbarEig (0, 0) p.1 p.2) x = g p := by
          obtain ⟨m, n⟩ := p
          by_cases h : m ≠ 0 ∨ n ≠ 0
          · exact (bij _ (away m n h)).2 _
          · push Not at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨(0, 0), (zeroMul _).trans hg.symm⟩
        choose f hf using ex
        exact ⟨f, funext hf⟩
    · refine ⟨fun p => if p = (0, 0) then (1, 0) else (0, 0), ?_, ?_⟩
      · intro h
        simpa using congrFun h (0, 0)
      · funext p
        by_cases hp : p = (0, 0)
        · subst p
          exact atZero _
        · simp [dbarOp, hp, zeroMul]
  · intro b
    refine ⟨fun p => (middle _ b (by norm_num) p).1, fun _ => (1, 0), ?_⟩
    intro f h
    have e := congrFun h (0, 0)
    rw [atZero] at e
    norm_num at e
