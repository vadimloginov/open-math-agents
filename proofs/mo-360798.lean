import OMAStatements.S_mo_360798
import Mathlib

-- Problem: mo-360798
-- Upstream: https://mathoverflow.net/questions/360798
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_360798
namespace OMA.Aux_mo_360798

lemma coord (m : ℚ) (D : DivClass) :
    InCone classF (ray m) D ↔ 0 ≤ D.1 ∧ m * D.1 ≤ D.2 := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    simp [classAdd,classScale,classF,ray,hb]
    linarith
  · rintro ⟨h,k⟩
    refine ⟨D.2 - m * D.1,D.1,sub_nonneg.mpr k,h,?_⟩
    ext <;> simp [classAdd,classScale,classF,ray]; ring

lemma strictCoord (m : ℚ) (D : DivClass) :
    InStrictCone classF (ray m) D ↔ 0 < D.1 ∧ m * D.1 < D.2 := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    simp [classAdd,classScale,classF,ray,hb]
    linarith
  · rintro ⟨h,k⟩
    refine ⟨D.2 - m * D.1,D.1,sub_pos.mpr k,h,?_⟩
    ext <;> simp [classAdd,classScale,classF,ray]; ring

lemma scaled (E : DivClass) (h : 0 < E.1) (m : ℚ) (k : E.2 = E.1*m) :
    InCone classF E = InCone classF (ray m) := by
  funext D
  apply propext
  rw [coord]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    simp only [classAdd,classScale,classF,k,mul_zero,zero_add,mul_one]
    exact ⟨mul_nonneg hb h.le, by linarith⟩
  · rintro ⟨u,v⟩
    refine ⟨D.2-m*D.1,D.1/E.1,sub_nonneg.mpr v,div_nonneg u h.le,?_⟩
    ext <;> simp [classAdd,classScale,classF,k,← mul_assoc,div_mul_cancel₀ _ h.ne']; ring

lemma tests (d : ℚ) (E D : DivClass) :
    DualCone d (InCone classF E) D ↔ 0 ≤ D.1 ∧ 0 ≤ inter d D E := by
  constructor
  · intro H
    have u := H classF ⟨1,0,by norm_num,le_rfl,by simp [classAdd,classScale]⟩
    simp [inter,classF] at u
    exact ⟨by linarith,H E ⟨0,1,le_rfl,by norm_num,by simp [classAdd,classScale]⟩⟩
  · rintro ⟨u,v⟩ _ ⟨a,b,ha,hb,rfl⟩
    simp only [inter,classAdd,classScale,classF] at *
    linarith [mul_nonneg ha u,mul_nonneg hb v]

lemma strictTests (d : ℚ) (E D : DivClass) (h : 0 < E.1) :
    StrictDualCone d (InCone classF E) D ↔ 0 < D.1 ∧ 0 < inter d D E := by
  constructor
  · intro H
    have u := H classF ⟨1,0,by norm_num,le_rfl,by simp [classAdd,classScale]⟩ (by simp [classF])
    simp [inter,classF] at u
    exact ⟨by linarith,H E ⟨0,1,le_rfl,by norm_num,by simp [classAdd,classScale]⟩
      (fun e => h.ne' (congrArg Prod.fst e))⟩
  · rintro ⟨u,v⟩ _ ⟨a,b,ha,hb,rfl⟩ hn
    simp only [inter,classAdd,classScale,classF] at *
    rcases ha.eq_or_lt with rfl|ha'
    · rcases hb.eq_or_lt with rfl|hb'
      · simp at hn
      · linarith [mul_pos hb' v]
    · linarith [mul_pos ha' u,mul_nonneg hb v.le]

lemma dual (d m : ℚ) (D : DivClass) :
    DualCone d (InCone classF (ray m)) D ↔ InCone classF (ray (dualSlope d m)) D := by
  rw [tests,coord]
  simp only [inter,ray,dualSlope]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by linarith⟩

lemma pos (d : ℚ) (D : DivClass) :
    PosCone d D ↔ InCone classF (ray (-(d/4))) D := by
  rw [coord]
  simp only [PosCone,selfInter,inter,classF,ray]
  constructor
  · rintro ⟨a,b,c⟩
    have h : 0 ≤ D.1 := by linarith
    refine ⟨h,?_⟩
    rcases h.eq_or_lt with e|e
    · rw [← e] at b ⊢
      linarith
    · apply le_of_mul_le_mul_left _ e
      linarith
  · rintro ⟨h,k⟩
    exact ⟨by linarith, by linarith, by linarith [mul_le_mul_of_nonneg_left k h]⟩

lemma mono {a b : ℚ} (h : a ≤ b) {D : DivClass} (k : InCone classF (ray b) D) :
    InCone classF (ray a) D := by
  rw [coord] at *
  exact ⟨k.1,(mul_le_mul_of_nonneg_right h k.1).trans k.2⟩

lemma horiz {d : ℚ} {D : DivClass} (h : 0 < inter d D classF) : 0 < D.1 := by
  simp [inter,classF] at h
  linarith

lemma neg {d : ℚ} {D : DivClass} (h : 0 < D.1) (k : selfInter d D < 0) :
    D.2 < -(d/4)*D.1 := by
  apply lt_of_mul_lt_mul_left _ h.le
  unfold selfInter inter at k
  linarith

lemma light (d : ℚ) :
    PosCone d = InCone classF (ray (-(d/4))) := funext fun D => propext (pos d D)

lemma fixed (d : ℚ) : dualSlope d (-(d/4)) = -(d/4) := by
  unfold dualSlope
  ring

lemma lightDual (d : ℚ) (E D : DivClass) (h : 0 < E.1) (k : E.2 = E.1 * (-(d/4))) :
    DualCone d (InCone classF E) D ↔ InCone classF E D := by
  rw [scaled E h _ k,dual,fixed]

end OMA.Aux_mo_360798

open OMA.Aux_mo_360798

theorem OMA.solution : type_of% @OMA.S_mo_360798.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro d m
    refine ⟨by simp only [inter,ray,dualSlope]; ring, dual d m,?_⟩
    intro D
    rw [strictTests _ _ _ (by simp [ray]),strictCoord]
    simp only [inter,ray,dualSlope]
    constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by linarith⟩
  · intro d
    constructor
    · intro A B ha hb sa sb
      have a := horiz ha
      have b := horiz hb
      unfold inter
      linarith [mul_lt_mul_of_pos_right (neg a sa) b,mul_lt_mul_of_pos_left (neg b sb) a]
    · intro A ha sa
      dsimp only
      have a := horiz ha
      have m := (div_lt_iff₀ a).mpr (neg a sa)
      have n : -(d/4) < dualSlope d (A.2/A.1) := by unfold dualSlope; linarith
      refine ⟨m,n,?_,?_⟩
      · simp only [selfInter,inter,ray]
        linarith
      · intro B hb k
        have u : InCone classF (ray (dualSlope d (A.2/A.1))) B := by
          rw [← dual,← scaled A a _ (by field_simp), tests]
          exact ⟨(horiz hb).le,k⟩
        exact ⟨u,mono (m.trans n).le u⟩
  · intro d
    refine ⟨pos d,?_,?_⟩
    · intro D
      rw [light,dual,fixed]
    · intro A h s
      have a := horiz h
      have k : A.2 = A.1 * (-(d/4)) := by
        apply mul_left_cancel₀ a.ne'
        unfold selfInter inter at s
        linarith
      rw [scaled A a _ k,light]
      refine ⟨?_,fun _ => Iff.rfl,?_⟩
      · ext <;> simp [classScale,ray,k]
      · intro D
        rw [dual,fixed]
  · intro d m
    have H (h : -(d/4) ≤ m) (D : DivClass) (k : InCone classF (ray m) D) :
        PosCone d D := (pos d D).mpr (mono h k)
    refine ⟨⟨?_, fun h D k => (H h D k).2.2⟩,fun h => ⟨H h,?_⟩⟩
    · intro t
      have k := t (ray m) ((coord _ _).mpr (by simp [ray]))
      simp only [selfInter,inter,ray] at k
      linarith
    · intro D k
      rw [dual]
      exact mono (by unfold dualSlope; linarith) ((pos d D).mp k)
  · intro d m
    rw [tests,strictTests _ _ _ (by simp [ray])]
    simp [classAntiK,inter,ray]
    constructor
    · constructor <;> intro <;> linarith
    · constructor
      · constructor <;> intro <;> linarith
      · intros
        linarith
  · intro e
    dsimp only
    have a : 0 < (hirzebruchSection e).1 := by norm_num [hirzebruchSection]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · norm_num [inter,hirzebruchSection,classF]
    · simp only [selfInter,inter,hirzebruchSection]; ring
    · simp only [inter,hirzebruchSection,classAntiK]; ring
    · intro D
      rw [scaled _ a (-2-e) (by simp only [hirzebruchSection]; ring),dual,
        scaled (classAdd (hirzebruchSection e) (classScale e classF)) (by norm_num [classAdd,classScale,classF,hirzebruchSection])
          (dualSlope 8 (-2-e)) (by simp only [classAdd,classScale,classF,hirzebruchSection,dualSlope]; ring)]
    · rw [tests]
      norm_num [inter,classAntiK,hirzebruchSection]
      constructor
      · intro h
        exact_mod_cast (show (e : ℚ) ≤ 2 by linarith)
      · intro h
        linarith [show (e : ℚ) ≤ 2 by exact_mod_cast h]
    · rw [strictTests _ _ _ a]
      norm_num [inter,classAntiK,hirzebruchSection]
      constructor
      · intro h
        have : e < 2 := by exact_mod_cast (show (e : ℚ) < 2 by linarith)
        omega
      · intro h
        linarith [show (e : ℚ) ≤ 1 by exact_mod_cast h]
  · rintro p (rfl|rfl|rfl)
    all_goals
      dsimp only
      refine ⟨?_,?_,?_,?_,?_⟩
      · norm_num [selfInter,inter]
      · norm_num [inter,classAntiK]
      · norm_num [inter,classF]
      · intro D
        apply lightDual <;> norm_num
      · rw [strictTests _ _ _ (by norm_num)]
        norm_num [inter,classAntiK]
