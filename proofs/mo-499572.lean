import OMAStatements.S_mo_499572
import Mathlib

-- Problem: mo-499572
-- Upstream: https://mathoverflow.net/questions/499572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_499572
namespace OMA.Aux_mo_499572

lemma gl (A : Matrix (Fin 2) (Fin 2) ℤ) :
    IsGL2Z A ↔ A.det = 1 ∨ A.det = -1 := by
  rw [← Int.isUnit_iff, ← Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists_inv']
  exact ⟨fun ⟨B, _, h⟩ => ⟨B, h⟩, fun ⟨B, h⟩ => ⟨B, mul_eq_one_comm.mp h, h⟩⟩

lemma entries (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨a,b,c,d⟩
    ext i j
    fin_cases i <;> fin_cases j
    exact a
    exact b
    exact c
    exact d

lemma prod (a b : ℤ) (h : a*b = 1 ∨ a*b = -1) :
    (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
  rw [← Int.isUnit_iff, IsUnit.mul_iff, Int.isUnit_iff, Int.isUnit_iff] at h
  exact h

lemma bounds (a b : ℤ) (h : a*a + b*b ≤ 2) :
    -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra! e
  · have : a ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ a := by omega
    nlinarith
  · have : b ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ b := by omega
    nlinarith

lemma part0 : (rot2 * rot2 = 1 ∧
      rot4 * rot4 = rot2 ∧ rot4 ^ 4 = 1 ∧
      rot3 ^ 3 = 1 ∧ rot6 ^ 6 = 1 ∧ rot6 * rot6 = rot3 ∧
      reflRect * reflRect = 1 ∧ reflRhomb * reflRhomb = 1 ∧
      reflRect * rot4 * reflRect = -rot4 ∧
      reflRhomb * rot3 * reflRhomb = rot3 * rot3 ∧
      reflRhomb * rot6 * reflRhomb = -rot3) := by
  decide
lemma part1 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ, IsGL2Z A → A * rot2 = rot2 * A) := by
  intros
  simp [rot2]
lemma part2 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot4 = rot4 * A) ↔
          A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = -b := by omega
    have hd : d = a := by omega
    subst c d
    clear e
    obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part3 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot3 = rot3 * A) ↔
          A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3)) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = -b := by omega
    have hd : d = a+b := by omega
    subst c d
    clear e
    obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part4 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot6 = rot6 * A) ↔
          A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3)) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = -b := by omega
    have hd : d = a+b := by omega
    subst c d
    clear e
    obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part5 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * reflRect = reflRect * A) ↔
          A = 1 ∨ A = -1 ∨ A = reflRect ∨ A = -reflRect) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst b c
    simp only [zero_mul, sub_zero] at h
    have := prod a d h
    omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part6 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * reflRhomb = reflRhomb * A) ↔
          A = 1 ∨ A = -1 ∨ A = reflRhomb ∨ A = -reflRhomb) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = b := by omega
    have hd : d = a := by omega
    subst c d
    have := prod (a+b) (a-b) (by rcases h with h|h <;> [left; right] <;> linarith)
    omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part7 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot4 = rot4 * A ∧ A * reflRect = reflRect * A) ↔
          A = 1 ∨ A = -1) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = -b := by omega
    have hd : d = a := by omega
    subst c d
    have hb : b = 0 := by omega
    obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part8 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot3 = rot3 * A ∧ A * reflRhomb = reflRhomb * A) ↔
          A = 1 ∨ A = -1) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = -b := by omega
    have hd : d = a+b := by omega
    subst c d
    have hb : b = 0 := by omega
    obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part9 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot6 = rot6 * A ∧ A * reflRhomb = reflRhomb * A) ↔
          A = 1 ∨ A = -1) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    have hc : c = -b := by omega
    have hd : d = a+b := by omega
    subst c d
    have hb : b = 0 := by omega
    obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part10 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ (A * rot4 = rot4 * A ∨ A * rot4 = (-rot4) * A)) ↔
          A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 ∨
          A = reflRect ∨ A = -reflRect ∨ A = reflRhomb ∨ A = -reflRhomb) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    rcases e with e | e
    · have hc : c = -b := by omega
      have hd : d = a := by omega
      subst c d
      clear e
      obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
      interval_cases a <;> interval_cases b <;> norm_num at *
    · have hc : c = b := by omega
      have hd : d = -a := by omega
      subst c d
      clear e
      obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
      interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma part11 : (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ (A * rot3 = rot3 * A ∨ A * rot3 = (rot3 * rot3) * A)) ↔
          A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) ∨
          A = reflRhomb ∨ A = -reflRhomb ∨ A = rot3 * reflRhomb ∨ A = -(rot3 * reflRhomb) ∨
          A = rot3 * rot3 * reflRhomb ∨ A = -(rot3 * rot3 * reflRhomb)) := by
  intro A
  norm_num [gl, Matrix.det_fin_two, entries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply, rot4, rot3, rot6, reflRect, reflRhomb]
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  constructor
  · rintro ⟨h, e⟩
    rcases e with e | e
    · have hc : c = -b := by omega
      have hd : d = a+b := by omega
      subst c d
      clear e
      obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
      interval_cases a <;> interval_cases b <;> norm_num at *
    · have hc : c = a+b := by omega
      have hd : d = -a := by omega
      subst c d
      clear e
      obtain ⟨al,au,bl,bu⟩ := bounds a b (by rcases h with h|h <;> nlinarith [sq_nonneg (a+b)])
      interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num

lemma small (z : ℤ) (lo : -2 < (z : ℚ)) (hi : (z : ℚ) < 1) :
    z = 0 ∨ z = -1 := by
  have : -2 < z := by exact_mod_cast lo
  have : z < 1 := by exact_mod_cast hi
  omega

lemma part12 : (∀ t1 t2 : ℚ, 0 ≤ t1 → t1 < 1 → 0 ≤ t2 → t2 < 1 →
      ((∃ z1 z2 : ℤ, -2 * t1 = z1 ∧ -2 * t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 0) ∨
        (t1 = 0 ∧ t2 = 1 / 2) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - 2 * t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 3 ∧ t2 = 2 / 3) ∨ (t1 = 2 / 3 ∧ t2 = 1 / 3)) ∧
      ((∃ z1 z2 : ℤ, -t2 = z1 ∧ t1 - t2 = z2) ↔ (t1 = 0 ∧ t2 = 0)) ∧
      ((∃ z2 : ℤ, -2 * t2 = z2) ↔ (t2 = 0 ∨ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, t2 - t1 = z1 ∧ t1 - t2 = z2) ↔ t1 = t2)) := by
  intro x y hx ux hy uy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨u,v,h,k⟩
      rcases small u (by linarith) (by linarith) with rfl | rfl <;>
        rcases small v (by linarith) (by linarith) with rfl | rfl
      all_goals norm_num at h k
      · left; constructor <;> linarith
      · right; right; left; constructor <;> linarith
      · right; left; constructor <;> linarith
      · right; right; right; constructor <;> linarith
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨0,0, by norm_num⟩
      · exact ⟨-1,0, by norm_num⟩
      · exact ⟨0,-1, by norm_num⟩
      · exact ⟨-1,-1, by norm_num⟩
  · constructor
    · rintro ⟨u,v,h,k⟩
      rcases small u (by linarith) (by linarith) with rfl | rfl <;>
        rcases small v (by linarith) (by linarith) with rfl | rfl
      all_goals norm_num at h k
      · left; constructor <;> linarith
      · linarith
      · right; constructor <;> linarith
      · linarith
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨0,0, by norm_num⟩
      · exact ⟨-1,0, by norm_num⟩
  · constructor
    · rintro ⟨u,v,h,k⟩
      rcases small u (by linarith) (by linarith) with rfl | rfl <;>
        rcases small v (by linarith) (by linarith) with rfl | rfl
      all_goals norm_num at h k
      · left; constructor <;> linarith
      · linarith
      · right; right; constructor <;> linarith
      · right; left; constructor <;> linarith
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨0,0, by norm_num⟩
      · exact ⟨-1,-1, by norm_num⟩
      · exact ⟨-1,0, by norm_num⟩
  · constructor
    · rintro ⟨u,v,h,k⟩
      rcases small u (by linarith) (by linarith) with rfl | rfl <;>
        rcases small v (by linarith) (by linarith) with rfl | rfl
      all_goals norm_num at h k
      · constructor <;> linarith
      · linarith
      · linarith
      · linarith
    · rintro (⟨rfl,rfl⟩)
      · exact ⟨0,0, by norm_num⟩
  · constructor
    · rintro ⟨u,h⟩
      rcases small u (by linarith) (by linarith) with rfl | rfl
      · left
        norm_num at h
        linarith
      · right
        norm_num at h
        linarith
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
  · constructor
    · rintro ⟨u,v,h,k⟩
      rcases small u (by linarith) (by linarith) with rfl | rfl <;>
        norm_num at h <;> linarith
    · rintro rfl
      exact ⟨0,0, by norm_num⟩

end OMA.Aux_mo_499572

open OMA.Aux_mo_499572

theorem OMA.solution : type_of% @OMA.S_mo_499572.main := by
  exact ⟨part0, ⟨part1, part2, part3, part4, part5, part6, part7, part8, part9⟩,
    ⟨part10, part11⟩, part12⟩
