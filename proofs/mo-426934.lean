import OMAStatements.S_mo_426934
import Mathlib

-- Problem: mo-426934
-- Upstream: https://mathoverflow.net/questions/426934
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_426934
open OMA.S_mo_426934

def term (d k t : Nat) : Nat :=
  if 2 * (t + 1) ≤ k then projBetti d (k - 2 * (t + 1)) else 0

theorem term_eq (d k t : Nat) :
    term d k t = if k % 2 = 0 ∧ t + 1 ≤ k / 2 ∧ k / 2 ≤ t + 1 + d then 1 else 0 := by
  unfold term projBetti
  split <;> split <;> simp_all <;> omega

theorem betti_sum (n d k : Nat) :
    blowupSeqBetti n [d] k = projBetti n k +
      ∑ t ∈ Finset.range (n - d - 1), term d k t := by
  change projBetti n k + (List.range (n - d - 1)).foldl
      (fun acc t => acc + term d k t) 0 = _
  congr 1
  rw [← List.foldl_map, ← List.sum_eq_foldl, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]

theorem betti (n d k : Nat) (hn : 3 ≤ n) (hd : d ≤ n - 2) :
    blowupSeqBetti n [d] k = blowupSeqBetti n [n - 2 - d] k := by
  simp only [betti_sum, term_eq]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun t _ => k / 2 - 1 - t)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  · intro a ha b hb he
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨k / 2 - 1 - b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · omega
  · intros
    rfl

abbrev ringOf (R : IntDomainS) : CommRing R.R :=
  letI : Add R.R := ⟨R.add⟩
  letI : Mul R.R := ⟨R.mul⟩
  letI : Neg R.R := ⟨R.neg⟩
  letI : Zero R.R := ⟨R.zero⟩
  letI : One R.R := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc
    (fun a => (R.add_comm ..).trans (R.add_zero a))
    (fun a => (R.add_comm ..).trans (R.add_neg a))
    R.mul_assoc R.mul_comm
    (fun a => (R.mul_comm ..).trans (R.mul_one a)) R.left_distrib

local instance (R : IntDomainS) : CommRing R.R := ringOf R

theorem add_eq (R : IntDomainS) (a b : R.R) : a + b = R.add a b := rfl
theorem mul_eq (R : IntDomainS) (a b : R.R) : a * b = R.mul a b := rfl
theorem neg_eq (R : IntDomainS) (a : R.R) : -a = R.neg a := rfl
theorem zero_eq (R : IntDomainS) : (0 : R.R) = R.zero := rfl
theorem one_eq (R : IntDomainS) : (1 : R.R) = R.one := rfl

theorem pt_assoc (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlPt R (mulBlPt R x y) z = mulBlPt R x (mulBlPt R y z) := by
  cases x; cases y; cases z
  simp only [mulBlPt, Graded6.mk.injEq, ← add_eq, ← mul_eq]
  repeat' apply And.intro
  all_goals ring

theorem line_assoc (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlLine R (mulBlLine R x y) z = mulBlLine R x (mulBlLine R y z) := by
  cases x; cases y; cases z
  simp only [mulBlLine, Graded6.mk.injEq, ← add_eq, ← mul_eq, ← neg_eq]
  repeat' apply And.intro
  all_goals ring

theorem pt_comm (R : IntDomainS) (x y : Graded6 R.R) :
    mulBlPt R x y = mulBlPt R y x := by
  cases x; cases y
  simp only [mulBlPt, Graded6.mk.injEq, ← add_eq, ← mul_eq]
  repeat' apply And.intro
  all_goals ring

theorem line_comm (R : IntDomainS) (x y : Graded6 R.R) :
    mulBlLine R x y = mulBlLine R y x := by
  cases x; cases y
  simp only [mulBlLine, Graded6.mk.injEq, ← add_eq, ← mul_eq, ← neg_eq]
  repeat' apply And.intro
  all_goals ring

theorem pt_one (R : IntDomainS) (x : Graded6 R.R) :
    mulBlPt R x (one6 R) = x := by
  cases x
  simp [mulBlPt, one6, ← add_eq, ← mul_eq, ← zero_eq, ← one_eq]

theorem line_one (R : IntDomainS) (x : Graded6 R.R) :
    mulBlLine R x (one6 R) = x := by
  cases x
  simp [mulBlLine, one6, ← add_eq, ← mul_eq, ← neg_eq, ← zero_eq, ← one_eq]

theorem pt_distrib (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlPt R x (add6 R y z) = add6 R (mulBlPt R x y) (mulBlPt R x z) := by
  cases x; cases y; cases z
  simp only [mulBlPt, add6, Graded6.mk.injEq, ← add_eq, ← mul_eq]
  repeat' apply And.intro
  all_goals ring

theorem line_distrib (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlLine R x (add6 R y z) = add6 R (mulBlLine R x y) (mulBlLine R x z) := by
  cases x; cases y; cases z
  simp only [mulBlLine, add6, Graded6.mk.injEq, ← add_eq, ← mul_eq, ← neg_eq]
  repeat' apply And.intro
  all_goals ring

theorem pt_pair (R : IntDomainS) (x : Graded6 R.R) (hx : IsDeg2 R x)
    (h : ∀ y, IsDeg4 R y → (mulBlPt R x y).c6 = R.zero) : x = zero6 R := by
  have ha := h ⟨R.zero, R.zero, R.zero, R.one, R.zero, R.zero⟩ (by simp [IsDeg4])
  have hb := h ⟨R.zero, R.zero, R.zero, R.zero, R.one, R.zero⟩ (by simp [IsDeg4])
  simp [mulBlPt, ← add_eq, ← mul_eq, ← zero_eq, ← one_eq] at ha hb
  cases x
  simp only [IsDeg2] at hx
  obtain ⟨h0,h4a,h4b,h6⟩ := hx
  simp_all [zero6, ← zero_eq]

theorem line_pair (R : IntDomainS) (x : Graded6 R.R) (hx : IsDeg2 R x)
    (h : ∀ y, IsDeg4 R y → (mulBlLine R x y).c6 = R.zero) : x = zero6 R := by
  have ha := h ⟨R.zero, R.zero, R.zero, R.one, R.zero, R.zero⟩ (by simp [IsDeg4])
  have hb := h ⟨R.zero, R.zero, R.zero, R.zero, R.one, R.zero⟩ (by simp [IsDeg4])
  simp [mulBlLine, ← add_eq, ← mul_eq, ← neg_eq, ← zero_eq, ← one_eq] at ha hb
  cases x
  simp only [IsDeg2] at hx
  obtain ⟨h0,h4a,h4b,h6⟩ := hx
  simp_all [zero6, ← zero_eq]

theorem cubics (R : IntDomainS) (a b : R.R) :
      (mulBlPt R (deg2 R a b) (mulBlPt R (deg2 R a b) (deg2 R a b))).c6 =
        R.add (cube R a) (cube R b) ∧
      (mulBlLine R (deg2 R a b) (mulBlLine R (deg2 R a b) (deg2 R a b))).c6 =
        R.mul (R.mul (R.add a b) (R.add a b)) (R.add a (R.neg (R.add b b))) := by
  constructor <;>
    simp only [mulBlPt, mulBlLine, deg2, cube, ← add_eq, ← mul_eq, ← neg_eq, ← zero_eq] <;>
    ring

theorem line_nil (R : IntDomainS) :
    ∃ u, IsDeg2 R u ∧ u ≠ zero6 R ∧ mulBlLine R u u = zero6 R := by
  refine ⟨deg2 R R.one (R.neg R.one), ?_, ?_, ?_⟩
  · simp [deg2, IsDeg2]
  · intro h
    exact R.one_ne_zero (congrArg Graded6.c2a h)
  · simp only [deg2, mulBlLine, zero6, Graded6.mk.injEq, ← add_eq, ← mul_eq,
      ← neg_eq, ← zero_eq, ← one_eq]
    repeat' apply And.intro
    all_goals ring

theorem pt_nil (R : IntDomainS) (u : Graded6 R.R) (hu : IsDeg2 R u)
    (h : mulBlPt R u u = zero6 R) : u = zero6 R := by
  cases u with
  | mk a b c d e f =>
    obtain ⟨ha,hd,he,hf⟩ := hu
    dsimp at ha hd he hf
    subst a d e f
    have h1 := congrArg Graded6.c4a h
    have h2 := congrArg Graded6.c4b h
    simp [mulBlPt, zero6, ← add_eq, ← mul_eq, ← zero_eq] at h1 h2
    have hb : b = R.zero := (R.eq_zero_or_eq_zero b b h1).elim id id
    have hc : c = R.zero := (R.eq_zero_or_eq_zero c c h2).elim id id
    subst b c
    rfl

theorem no_iso (R : IntDomainS) : IsEmpty (GradedCohomIso R) := by
  constructor
  intro iso
  obtain ⟨u,hu,hn,hs⟩ := line_nil R
  have hprod : mulBlPt R (iso.invFun u) (iso.invFun u) = zero6 R := by
    have h := iso.map_mul (iso.invFun u) (iso.invFun u)
    rw [iso.right_inv, hs, ← iso.map_zero] at h
    exact congrArg iso.invFun h |>.trans (iso.left_inv _ ) |> fun hh =>
      (iso.left_inv _).symm.trans hh
  have hz := pt_nil R _ (iso.inv_deg2 _ hu) hprod
  apply hn
  rw [← iso.right_inv u, hz, iso.map_zero]

def intExample : IntDomainS where
  R := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  left_distrib := mul_add
  one_ne_zero := one_ne_zero
  eq_zero_or_eq_zero := fun _ _ h => mul_eq_zero.mp h

end OMA.Aux_mo_426934

open OMA.S_mo_426934 OMA.Aux_mo_426934 in
theorem OMA.solution : type_of% @OMA.S_mo_426934.main := by
  refine ⟨betti, ⟨by decide, by decide, by decide, by decide, ?_⟩, ?_, cubics, ?_, ?_⟩
  · intro k
    exact betti 3 0 k (by decide) (by decide)
  · intro R
    exact ⟨pt_assoc R, pt_comm R, pt_one R, pt_distrib R, line_assoc R, line_comm R,
      line_one R, line_distrib R, pt_pair R, line_pair R⟩
  · intro R
    exact ⟨line_nil R, pt_nil R, no_iso R⟩
  · exact ⟨intExample, no_iso intExample⟩
