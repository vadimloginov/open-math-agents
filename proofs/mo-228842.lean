import OMAStatements.S_mo_228842
import Mathlib

-- Problem: mo-228842
-- Upstream: https://mathoverflow.net/questions/228842
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_228842 in
theorem OMA.aux_sheetS {n : ℕ} (s t r : ℝ) :
    (sheet s t : Coord n) + r • axis alongS = sheet (s + r) t := by
  funext i
  simp only [sheet, axis, alongS, alongT, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all <;> ring

open OMA.S_mo_228842 in
theorem OMA.aux_sheetT {n : ℕ} (s t r : ℝ) :
    (sheet s t : Coord n) + r • axis alongT = sheet s (t + r) := by
  funext i
  simp only [sheet, axis, alongS, alongT, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all <;> ring

theorem OMA.aux_shift (f : ℝ → ℝ) (u : ℝ) : deriv (fun r => f (u + r)) 0 = deriv f u := by
  rw [show (fun r => f (u + r)) = fun r => f (r + u) by funext r; rw [add_comm]]
  rw [deriv_comp_add_const]; simp

open OMA.S_mo_228842 in
theorem OMA.aux_LS {n : ℕ} (h : Coord n → ℝ) (c : ℝ → ℝ) (hc : ∀ u v, h (sheet u v) = c u)
    (s t : ℝ) : coordDeriv alongS h (sheet s t) = deriv c s := by
  unfold coordDeriv; simp_rw [OMA.aux_sheetS, hc]; exact OMA.aux_shift c s

open OMA.S_mo_228842 in
theorem OMA.aux_LT {n : ℕ} (h : Coord n → ℝ) (c : ℝ → ℝ) (hc : ∀ u v, h (sheet u v) = c u)
    (s t : ℝ) : coordDeriv alongT h (sheet s t) = 0 := by
  unfold coordDeriv; simp_rw [OMA.aux_sheetT, hc]; simp

open OMA.S_mo_228842 in
theorem OMA.aux_key {n : ℕ} (g : MetricCoeffs n) (w : ℝ → ℝ) (s t : ℝ)
    (hg : ∀ i j u v, g i j (sheet u v) = if i = j then diagonal (w u) i else 0)
    (hΓ : ∀ k : Fin n, christoffel g (sheet s t) alongS alongS (.inr k) = 0) :
    sectional g (sheet s t) (w s) = (-(deriv (deriv w) s) / 2 + (w s)⁻¹ * (deriv w s / 2) ^ 2
      + mixedNormSq g (sheet s t)) / w s := by
  have eSS : ∀ u v, g alongS alongS (sheet u v) = (fun _ => (1:ℝ)) u := by
    intro u v; rw [hg]; simp [diagonal, alongS, alongT]
  have eTT : ∀ u v, g alongT alongT (sheet u v) = w u := by
    intro u v; rw [hg]; simp [diagonal, alongS, alongT]
  have eST : ∀ u v, g alongS alongT (sheet u v) = (fun _ => (0:ℝ)) u := by
    intro u v; rw [hg]; simp [alongS, alongT]
  have eTS : ∀ u v, g alongT alongS (sheet u v) = (fun _ => (0:ℝ)) u := by
    intro u v; rw [hg]; simp [alongS, alongT]
  have c1 : christoffel g (sheet s t) alongS alongT alongS = 0 := by
    unfold christoffel
    rw [OMA.aux_LS _ _ eTS, OMA.aux_LT _ _ eSS, OMA.aux_LS _ _ eST]; simp
  have c2 : christoffel g (sheet s t) alongS alongS alongS = 0 := by
    unfold christoffel
    rw [OMA.aux_LS _ _ eSS]; simp
  have c3 : christoffel g (sheet s t) alongS alongT alongT = deriv w s / 2 := by
    unfold christoffel
    rw [OMA.aux_LS _ _ eTT, OMA.aux_LT _ _ eST]; simp
  have c4 : christoffel g (sheet s t) alongS alongS alongT = 0 := by
    unfold christoffel
    rw [OMA.aux_LS _ _ eST, OMA.aux_LT _ _ eSS]; simp
  have s1 : coordDeriv alongS (coordDeriv alongT (g alongS alongT)) (sheet s t) = 0 := by
    rw [OMA.aux_LS _ (fun _ => 0) (fun u v => OMA.aux_LT _ _ eST u v)]; simp
  have s2 : coordDeriv alongS (coordDeriv alongS (g alongT alongT)) (sheet s t)
      = deriv (deriv w) s :=
    OMA.aux_LS _ (deriv w) (fun u v => OMA.aux_LS _ _ eTT u v) s t
  have s3 : coordDeriv alongT (coordDeriv alongT (g alongS alongS)) (sheet s t) = 0 :=
    OMA.aux_LT _ (fun _ => 0) (fun u v => OMA.aux_LT _ _ eSS u v) s t
  unfold sectional mixedNormSq
  rw [s1, s2, s3, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [alongS, alongT] at c1 c2 c3 c4 hΓ ⊢
  simp only [c1, c2, c3, c4, hΓ, diagonal, alongT]
  simp
  ring

open OMA.S_mo_228842 in
theorem OMA.solution : type_of% @OMA.S_mo_228842.main := by
  intro n g w a b s t _ _ _ hws _ _ _ hg hΓ
  have k1 := OMA.aux_key (intrinsic w) w s t
    (fun i j u v => by simp [intrinsic, sheet, axis, alongS, alongT, Pi.single_apply])
    (fun k => k.elim0)
  have k2 := OMA.aux_key g w s t hg (fun k => hΓ _)
  have hm : mixedNormSq (intrinsic w) (sheet s t) = 0 := by simp [mixedNormSq]
  have hn : 0 ≤ mixedNormSq g (sheet s t) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw : w s ≠ 0 := hws.ne'
  unfold gaussian
  rw [k1, k2, hm]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · have : 0 ≤ mixedNormSq g (sheet s t) / w s := div_nonneg hn hws.le
    have e : (-(deriv (deriv w) s) / 2 + (w s)⁻¹ * (deriv w s / 2) ^ 2 + 0) / w s
      = (-(deriv (deriv w) s) / 2 + (w s)⁻¹ * (deriv w s / 2) ^ 2 + mixedNormSq g (sheet s t)) / w s
        - mixedNormSq g (sheet s t) / w s := by field_simp; ring
    linarith
