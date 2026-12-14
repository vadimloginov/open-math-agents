import OMAStatements.S_mo_256504
import Mathlib

-- Problem: mo-256504
-- Upstream: https://mathoverflow.net/questions/256504
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_256504
open OMA.S_mo_256504 Matrix

lemma direction (a b d : ℝ) (h : a + d = 1) (k : b ^ 2 = a * d) :
    ∃ c s : ℝ, c ^ 2 = a ∧ c * s = b ∧ s ^ 2 = d := by
  have ha : 0 ≤ a := by nlinarith [congrArg (a * ·) h]
  by_cases e : a = 0
  · exact ⟨0, 1, by simp [e], by nlinarith, by linarith⟩
  have u := Real.sq_sqrt ha
  have v : √a ≠ 0 := by intro w; simp [w] at u; exact e u.symm
  refine ⟨√a, b / √a, u, by field_simp, ?_⟩
  rw [div_pow, u, k]
  field_simp

lemma realize (F : Mat2 ℝ) (hs : F 0 1 = F 1 0) (hd : F.det = 1)
    (ht : 2 < F.trace) : ∃ c s t : ℝ, c ^ 2 + s ^ 2 = 1 ∧ t ≠ 0 ∧ flow c s t = F := by
  let z := √(F.trace ^ 2 - 4)
  have hz : 0 < z := Real.sqrt_pos.2 (by nlinarith)
  have hz2 : z ^ 2 = F.trace ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  let x := (F.trace + z) / 2
  let y := (F.trace - z) / 2
  have hx : 1 < x := by unfold x; linarith
  have hxy : x * y = 1 := by unfold x y; nlinarith
  have hsum : x + y = F 0 0 + F 1 1 := by unfold x y; rw [trace_fin_two]; ring
  have hn : x - y ≠ 0 := by unfold x y; linarith
  rw [det_fin_two, ← hs] at hd
  obtain ⟨c,s,hc,hb,hsq⟩ := direction ((F 0 0 - y)/(x-y)) (F 0 1/(x-y))
    ((F 1 1 - y)/(x-y)) (by field_simp; linarith) (by
      field_simp
      linear_combination -hd - y * hsum + hxy)
  rw [eq_div_iff hn] at hc hb hsq
  refine ⟨c,s,Real.log x, ?_, (Real.log_pos hx).ne', ?_⟩
  · apply mul_right_cancel₀ hn
    linarith
  have hy : x⁻¹ = y := inv_eq_of_mul_eq_one_right hxy
  unfold flow
  rw [Real.exp_neg, Real.exp_log (by linarith : 0 < x), hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stretch] <;> linarith

lemma gram (B M : Mat2 ℝ) :
    (B * M * B.adjugate) 0 1 = (B * M * B.adjugate) 1 0 ↔
    M 0 1 * (Bᵀ * B) 0 0 + (M 1 1 - M 0 0) * (Bᵀ * B) 0 1 -
      M 1 0 * (Bᵀ * B) 1 1 = 0 := by
  simp [adjugate_fin_two, mul_apply, Fin.sum_univ_two]
  constructor <;> intro h <;> linear_combination h

lemma invariants (B M : Mat2 ℝ) (h : B.det = 1) :
    (B * M * B.adjugate).det = M.det ∧ (B * M * B.adjugate).trace = M.trace := by
  constructor
  · simp [det_mul, det_adjugate, h]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, adjugate_mul, h, one_smul, one_mul]


def realMatrix (M : Mat2 ℤ) : Mat2 ℝ := M.map (Int.castRingHom ℝ)

lemma integral (B F : Mat2 ℝ) (h : B.det = 1)
    (hf : (fun v => F *ᵥ v) '' lattice B = lattice B) :
    ∃ M : Mat2 ℤ, B * realMatrix M * B.adjugate = F := by
  have cols (j : Fin 2) : ∃ z : Fin 2 → ℤ, B *ᵥ (fun i => (z i : ℝ)) = (F * B).col j := by
    change (F * B).col j ∈ lattice B
    rw [← hf, ← mulVec_single_one, ← mulVec_mulVec]
    refine ⟨_, ⟨Pi.single j 1, ?_⟩, rfl⟩
    funext i
    fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
  choose z hz using cols
  let M : Mat2 ℤ := Matrix.of fun i j => z j i
  have eq : B * realMatrix M = F * B := by
    ext i j
    exact congrFun (hz j) i
  exact ⟨M, by rw [eq, Matrix.mul_assoc, mul_adjugate, h, one_smul, mul_one]⟩

lemma preserve (B : Mat2 ℝ) (M : Mat2 ℤ) (h : B.det = 1) (hm : M.det = 1) :
    (fun v => (B * realMatrix M * B.adjugate) *ᵥ v) '' lattice B = lattice B := by
  have act (z : Fin 2 → ℤ) :
      (B * realMatrix M * B.adjugate) *ᵥ (B *ᵥ fun i => (z i : ℝ)) =
      B *ᵥ fun i => ((M *ᵥ z) i : ℝ) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, h, one_smul, mul_one, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct, realMatrix]
  ext v
  constructor
  · rintro ⟨_, ⟨z,rfl⟩, rfl⟩
    exact ⟨M *ᵥ z, (act z).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨_, ⟨M.adjugate *ᵥ z,rfl⟩, ?_⟩
    dsimp only
    rw [act, mulVec_mulVec, mul_adjugate, hm, one_smul, one_mulVec]

lemma flowFacts (c s t : ℝ) (hu : c ^ 2 + s ^ 2 = 1) (ht : t ≠ 0) :
    (flow c s t).det = 1 ∧ 2 < (flow c s t).trace := by
  have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e : Real.exp t ≠ 1 := mt (Real.exp_eq_one_iff _).mp ht
  have pos : 2 < Real.exp t + Real.exp (-t) := by
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos t).le
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]
  constructor
  · simp [flow, stretch, det_fin_two]
    linear_combination Real.exp (-t) * (Real.exp t - Real.exp (-t)) * hu + h
  · convert pos using 1
    simp [flow, stretch, trace_fin_two]
    linear_combination (Real.exp t - Real.exp (-t)) * hu

lemma nonsq (n : ℤ) (hn : 2 < n) : ¬ IsSquare (n ^ 2 - 4) := by
  rintro ⟨m,hm⟩
  have h : n ^ 2 - 4 = (↑m.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq, sq m]; exact hm
  by_cases k : n ≤ (↑m.natAbs : ℤ)
  · nlinarith
  · have l : (↑m.natAbs : ℤ) ≤ n - 1 := by omega
    nlinarith [Int.natCast_nonneg m.natAbs]


lemma castFacts (M : Mat2 ℤ) :
    (realMatrix M).det = (M.det : ℝ) ∧ (realMatrix M).trace = (M.trace : ℝ) := by
  simp [realMatrix, det_fin_two, trace_fin_two]

end OMA.Aux_mo_256504

open OMA.S_mo_256504 OMA.Aux_mo_256504 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_256504.main := by
  intro B h
  constructor
  · rintro ⟨c,s,t,hu,ht,hf⟩
    obtain ⟨M,eq⟩ := integral B _ h hf
    obtain ⟨hd,htr⟩ := invariants B (realMatrix M) h
    obtain ⟨fd,ft⟩ := flowFacts c s t hu ht
    rw [eq, fd, (castFacts M).1] at hd
    rw [eq, (castFacts M).2] at htr
    rw [htr] at ft
    have hm : M.det = 1 := by exact_mod_cast hd.symm
    have hn : 2 < M.trace := by exact_mod_cast ft
    have disc : (M 1 1 - M 0 0) ^ 2 - 4 * (-M 1 0) * M 0 1 = M.trace ^ 2 - 4 := by
      rw [trace_fin_two]
      rw [det_fin_two] at hm
      linear_combination -4 * hm
    refine ⟨-M 1 0, M 1 1 - M 0 0, M 0 1, by rw [disc]; nlinarith,
      by rw [disc]; exact nonsq _ hn, ?_⟩
    have g := (gram B (realMatrix M)).mp (by rw [eq]; rfl)
    simp [realMatrix] at g
    dsimp only
    push_cast
    linear_combination g
  · rintro ⟨p,q,r,hpos,hns,hg⟩
    obtain ⟨a,ha,_⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hpos hns
    let M : Mat2 ℤ := !![a.x - q * a.y, 2 * r * a.y; -2 * p * a.y, a.x + q * a.y]
    have hm : M.det = 1 := by
      simp [M, det_fin_two]
      linear_combination a.prop
    have hn : 2 < M.trace := by
      simp [M, trace_fin_two]
      linarith
    have hs := (gram B (realMatrix M)).mpr (by
      dsimp only at hg
      simp [M, realMatrix]
      linear_combination 2 * (a.y : ℝ) * hg)
    obtain ⟨hd,htr⟩ := invariants B (realMatrix M) h
    rw [(castFacts M).1, hm, Int.cast_one] at hd
    have ht : 2 < (B * realMatrix M * B.adjugate).trace := by
      rw [htr, (castFacts M).2]
      exact_mod_cast hn
    obtain ⟨c,s,t,hu,ht',eq⟩ := realize _ hs hd ht
    refine ⟨c,s,t,hu,ht',?_⟩
    rw [eq]
    exact preserve B M h hm
