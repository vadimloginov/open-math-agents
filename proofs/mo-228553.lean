import OMAStatements.S_mo_228553
import Mathlib

-- Problem: mo-228553
-- Upstream: https://mathoverflow.net/questions/228553
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_228553

theorem OMA.solution : type_of% @OMA.S_mo_228553.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J J' _ _ s f b h
    obtain ⟨⟨hs, hi⟩, hf, hb, hbf, hfs, hsb⟩ := h
    have anti : ∀ z, InPrym s z → s z = -z := by
      rintro _ ⟨x, rfl⟩
      rw [show s (x - s x) = s x - s (s x) from
        map_sub (AddMonoidHom.mk' s hs) x (s x), hi, neg_sub]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      refine ⟨?_, anti z hz⟩
      obtain ⟨x, rfl⟩ := hz
      rw [show f (x - s x) = f x - f (s x) from
        map_sub (AddMonoidHom.mk' f hf) x (s x), hfs, sub_self]
    · intro y hy
      have e := hbf y
      rw [hy, show b 0 = 0 from map_zero (AddMonoidHom.mk' b hb)] at e
      have a : s y = -y := eq_neg_of_add_eq_zero_right e.symm
      exact ⟨a, y, by rw [a, sub_neg_eq_add]⟩
    · rintro _ ⟨w, rfl⟩ hz
      have e := anti _ hz
      rw [hsb] at e
      exact add_eq_zero_iff_eq_neg.mpr e
    · intro x
      rw [hbf]
      abel
  · intro R _ g a T ha ht
    obtain ⟨htadd, hts, hi⟩ := ht
    let L : (Fin g → R) →ₗ[R] (Fin g → R) :=
      { toFun := T
        map_add' := htadd
        map_smul' := hts }
    have dbl (x : R) : a * (x + x) = x := by
      rw [← two_mul, ← mul_assoc, mul_comm a 2, ha, one_mul]
    have fix (w : Fin g → R) (hw : T w = fun i => -w i) :
        projMinus a T w = w := by
      funext i
      unfold projMinus
      rw [hw]
      exact (congrArg (a * ·) (sub_neg_eq_add (w i) (w i))).trans (dbl _)
    constructor
    · intro u
      have hp : T (projPlus a T u) = projPlus a T u := by
        change L (a • (u + L u)) = a • (u + L u)
        rw [map_smul, map_add, show L (L u) = u from hi u, add_comm]
      have hm : T (projMinus a T u) = fun i => -projMinus a T u i := by
        change L (a • (u - L u)) = -(a • (u - L u))
        rw [map_smul, map_sub, show L (L u) = u from hi u, ← smul_neg, neg_sub]
      refine ⟨?_, hp, hm, ?_, fix _ hm, ?_, ?_⟩
      · intro i
        unfold projPlus projMinus
        rw [← mul_add, add_add_sub_cancel, dbl]
      · funext i
        change a * (projPlus a T u i + T (projPlus a T u) i) = _
        rw [hp, dbl]
      · funext i
        simp [projPlus, hm]
      · funext i
        simp [projMinus, hp]
    · intro v hv w hw
      obtain ⟨c, hc⟩ := hv w
      let M : (Fin g → R) →ₗ[R] (Fin g → R) := a • (LinearMap.id - L)
      have e : ∑ j, c j • v j = w := by
        funext i
        simpa [Finset.sum_apply, linComb] using congrFun hc i
      have h := congrArg M e
      rw [map_sum, show M w = w from fix w hw] at h
      simp only [map_smul] at h
      refine ⟨c, ?_⟩
      funext i
      change linComb c (fun j => M (v j)) i = w i
      simpa [linComb, Finset.sum_apply] using congrFun h i
  · intro C J _ f s d hs
    have e (p : Fin d → C) : abelPrymSum f s p =
        (∑ i, f (p i)) - s (∑ i, f (p i)) := by
      unfold abelPrymSum
      rw [Finset.sum_sub_distrib]
      exact congrArg ((∑ i, f (p i)) - ·)
        (map_sum (AddMonoidHom.mk' s hs.1) (fun i => f (p i)) Finset.univ).symm
    refine ⟨?_, fun p => ⟨_, e p⟩, ?_⟩
    · intro π ρ hl hr p
      exact Equiv.sum_comp (⟨π, ρ, hl, hr⟩ : Equiv.Perm (Fin d))
        (fun i => f (p i) - s (f (p i)))
    · rintro h _ ⟨x, rfl⟩
      obtain ⟨p, hp⟩ := h x
      exact ⟨p, by rw [e, hp]⟩
  · intro C P Q _ d N q G hq he hk hn
    choose r hr using hq
    let chi := fun y => N • r y
    have eq (x : P) : chi (q x) = N • x := by
      apply sub_eq_zero.mp
      change N • r (q x) - N • x = 0
      rw [← smul_sub]
      exact hk _ ((he _ _).mp (hr _))
    have surj (z : P) : ∃ y, chi y = z := by
      obtain ⟨x, hx⟩ := hn z
      exact ⟨q x, (eq x).trans hx⟩
    refine ⟨chi, eq, ?_, ?_, surj, ?_⟩
    · intro k h
      funext y
      exact (congrArg k (hr y)).symm.trans (h (r y))
    · intro x y
      rw [eq, eq, eq, smul_add]
    · intro psi sym onto
      constructor
      · intro π ρ hl hr p
        exact congrArg chi (sym π ρ hl hr p)
      · intro z
        obtain ⟨y, hy⟩ := surj z
        obtain ⟨p, hp⟩ := onto y
        exact ⟨p, (congrArg chi hp).trans hy⟩
