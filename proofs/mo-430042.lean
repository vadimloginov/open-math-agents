import OMAStatements.S_mo_430042
import Mathlib

-- Problem: mo-430042
-- Upstream: https://mathoverflow.net/questions/430042
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_430042

theorem fs_nonneg : ∀ {r : Nat} (f : Fin r → Int), (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => Int.le_refl 0
  | _ + 1, f, h => Int.add_nonneg (fs_nonneg (fun i => f i.castSucc) (fun i => h _)) (h _)

theorem fs_add_nonneg : ∀ {r : Nat} (f g : Fin r → Int), (∀ i, 0 ≤ f i + g i) →
    0 ≤ finSum f + finSum g
  | 0, _, _, _ => Int.le_refl 0
  | r + 1, f, g, h => by
    have h1 := fs_add_nonneg (fun i : Fin r => f i.castSucc) (fun i => g i.castSucc) (fun i => h _)
    have h2 := h ⟨r, Nat.lt_succ_self r⟩
    simp only [finSum]
    omega

theorem fs_neg : ∀ {r : Nat} (f : Fin r → Int), finSum (fun i => - f i) = - finSum f
  | 0, _ => rfl
  | r + 1, f => by
    have h1 := fs_neg (fun i : Fin r => f i.castSucc)
    simp only [finSum]
    omega

theorem negativity {r : Nat} (E : ExceptionalIntersection r) (v : Fin r → Int)
    (h : ∀ i, matVec E.M v i ≤ 0) (i : Fin r) : 0 ≤ v i := by
  have key : 0 ≤ bilinForm E.M (fun i => if 0 ≤ v i then 0 else - v i)
      (fun i => if 0 ≤ v i then 0 else - v i) := by
    apply fs_nonneg
    intro i
    by_cases hi : 0 ≤ v i
    · simp [hi]
    · have h1 : 0 ≤ matVec E.M (fun i => if 0 ≤ v i then 0 else - v i) i + matVec E.M v i := by
        apply fs_add_nonneg
        intro j
        rw [← Int.mul_add]
        by_cases hj : j = i
        · subst hj
          simp only [hi, if_false]
          exact Int.le_of_eq (by rw [Int.add_left_neg, Int.mul_zero])
        · apply Int.mul_nonneg (E.off_diag_nonneg i j (fun e => hj e.symm))
          dsimp only
          split <;> omega
      have h2 := h i
      apply Int.mul_nonneg
      · dsimp only
        split <;> omega
      · omega
  have h0 := E.neg_def _ (Int.le_antisymm (E.neg_semidef _) key) i
  split at h0 <;> omega

theorem ab_eq (G : AbGroupData) (a b : G.El) (h : abSub G a b = G.zero) : a = b := by
  have h1 : G.add (G.add a (G.neg b)) b = b := by
    rw [show G.add a (G.neg b) = G.zero from h, G.zero_add]
  rw [G.add_assoc, G.add_left_neg, G.add_comm, G.zero_add] at h1
  exact h1

theorem disc_comp (B : BirationalSystem) {V W Y : B.Model} (q : B.Mor W Y) (p : B.Mor V W)
    (D : B.Divs Y) (F : B.Val) (h : B.IsDivisorOn F W) :
    discrepVia B (B.compMor q p) D F = discrepVia B q D F := by
  unfold discrepVia
  rw [B.pb_comp, B.coeff_pb_on_strict p F _ h, ab_eq _ _ _ (B.ramif_zero_on_strict p F h),
    B.coeff_pb_on_strict p F _ h]

theorem bil_matW (v : Fin 2 → Int) :
    bilinForm matW v v = -(v 0 * v 0) - (v 0 - v 1) * (v 0 - v 1) := by
  have : bilinForm matW v v = (0 + v 0 * (0 + -2 * v 0 + 1 * v 1))
      + v 1 * (0 + 1 * v 0 + -1 * v 1) := rfl
  rw [this]
  grind

theorem sq_nn (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem matW_ok : ∃ E : ExceptionalIntersection 2, E.M = matW := by
  refine ⟨⟨matW, by decide, by decide, ?_, ?_⟩, rfl⟩
  · intro v
    rw [bil_matW]
    have := sq_nn (v 0)
    have := sq_nn (v 0 - v 1)
    omega
  · intro v h
    rw [bil_matW] at h
    have h1 := sq_nn (v 0)
    have h2 := sq_nn (v 0 - v 1)
    have h3 : v 0 * v 0 = 0 := by omega
    have h4 : (v 0 - v 1) * (v 0 - v 1) = 0 := by omega
    have h5 : v 0 = 0 := by
      rcases Int.mul_eq_zero.mp h3 with h | h <;> exact h
    have h6 : v 0 - v 1 = 0 := by
      rcases Int.mul_eq_zero.mp h4 with h | h <;> exact h
    have h7 : v 1 = 0 := by omega
    intro i
    match i with
    | ⟨0, _⟩ => exact h5
    | ⟨1, _⟩ => exact h7


end OMA.S_mo_430042

open OMA.S_mo_430042 in
theorem OMA.solution : type_of% @OMA.S_mo_430042.main := by
  refine ⟨fun r E v => ⟨negativity E v, fun h i => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, matW_ok,
    by decide, by decide, by decide, by decide⟩
  · have h1 := negativity E v (fun i => Int.le_of_eq (h i)) i
    have h2 := negativity E (fun i => - v i) (fun i => by
      have h3 := h i
      unfold matVec at h3 ⊢
      simp only [Int.mul_neg]
      rw [fs_neg, h3]
      decide) i
    omega
  · intro B Y W1 W2 q1 q2 D F h1 h2
    obtain ⟨W, p1, p2, e⟩ := B.commonDom q1 q2
    rw [← disc_comp B q1 p1 D F h1, e, disc_comp B q2 p2 D F h2]
  · intro B X Y Z f g DY DX F h hF
    obtain ⟨W, p, q, e⟩ := B.commonDom g f
    refine ⟨W, p, q, e, B.lift_divisor p F hF, ?_, disc_comp B g p DX F hF⟩
    rw [e]
    unfold discrepVia
    rw [h, B.pb_comp]
  · exact fun h => absurd (h (1, 1) (by decide)) (by decide)
  · exact fun h => absurd (h (1, 2) (by decide)) (by decide)
  · intro r h
    simp only [fanY, fanW, List.mem_cons] at h ⊢
    grind
  · intro r h
    simp only [fanZ, fanW, List.mem_cons] at h ⊢
    grind
