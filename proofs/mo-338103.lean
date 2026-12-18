import OMAStatements.S_mo_338103
import Mathlib

-- Problem: mo-338103
-- Upstream: https://mathoverflow.net/questions/338103
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol338103
open OMA.S_mo_338103

theorem pz {X Y : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    (S : Step X Y) (n : ℕ) (hX : ∀ i, i < n → ∀ x : X i, x = 0) :
    ∀ i, i < n → ∀ p : S.P i, @Eq (S.P i) p (@OfNat.ofNat (S.P i) 0 (@Zero.toOfNat0 (S.P i) (S.addP i).toZero)) := by
  letI := S.addP
  intro i
  induction i with
  | zero =>
    intro hi p
    exact S.first p (hX 0 hi _)
  | succ k ih =>
    intro hi p
    obtain ⟨u, v, huv⟩ := S.radical k p (hX (k+1) hi _)
    rw [huv, ih (by omega) u, ih (by omega) v, map_zero, map_zero, add_zero]

theorem yz {X Y : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    (S : Step X Y) (n : ℕ) (hX : ∀ i, i < n → ∀ x : X i, x = 0) :
    ∀ i, i < n + 1 → ∀ y : Y i, y = 0 := by
  letI := S.addP
  intro i hi y
  apply S.inj i
  rw [map_zero]
  cases i with
  | zero => exact S.first _ (S.zero 0 y)
  | succ k =>
    obtain ⟨u, v, huv⟩ := S.radical k _ (S.zero (k+1) y)
    rw [huv, pz S n hX k (by omega) u, pz S n hX k (by omega) v, map_zero, map_zero, add_zero]

end OMA.Sol338103

open OMA.S_mo_338103 in
theorem OMA.solution : type_of% @OMA.S_mo_338103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [A, a], by simp [B, b], by simp [A, B, a, b], by simp [A, b], ?_⟩
    intro V W _ _ _ _ f g u v hu hv hfg
    refine ⟨((LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v,
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [a]
    · simp [b]
    · intro x; simp [A, hu]
    · intro x; simp [B, hv, hfg]
    · rintro ⟨h1, h2⟩ ⟨ha, hb, hA, hB⟩
      have e1 : h1 = (LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v := by
        apply LinearMap.ext; rintro ⟨x, y⟩
        have : ((x, y) : ℂ × ℂ) = x • a + y • b := by simp [a, b]
        rw [this, map_add, map_smul, map_smul, ha, hb]; simp [a, b]
      have e2 : h2 = (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v) := by
        apply LinearMap.ext; intro z
        have h := hA (0, z)
        simp [A] at h
        rw [← h, e1]; simp
      rw [e1, e2]
  · intro t
    have hc : ∀ t : ℂ, Cover t := by
      intro t
      refine ⟨by simp [row, a, A, B], by simp [row, b, A, B], ?_, ?_, ?_, ?_⟩
      · intro z; exact ⟨(z, 0), by simp [row, A, B]⟩
      · intro x y h; simp [col] at h; exact h.2
      · rintro ⟨x, y⟩
        have hr : row t (x, y) = x + t * y := by simp [row, A, B]
        have hcl : ∀ z, col t z = (-t * z, z) := fun z => by simp [col]
        rw [hr]
        constructor
        · intro h
          refine ⟨y, ?_⟩
          rw [hcl]
          have hx : x = -t * y := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h
          rw [hx]
        · rintro ⟨z, hz⟩
          rw [hcl] at hz
          simp only [Prod.mk.injEq] at hz
          rw [← hz.1, ← hz.2, neg_mul, neg_add_cancel]
      · intro z
        have hcl : col t z = (-t * z, z) := by simp [col]
        rw [hcl]
        exact ⟨rfl, rfl⟩
    exact ⟨hc t, hc (-t), neg_neg t⟩
  · intro s t h j ⟨h1, h2⟩
    have hj : j = h := LinearMap.ext h1
    subst hj
    have hx : ∀ x, j x = x * j 1 := fun x => by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    by_cases hc : j 1 = 0
    · left
      have : j = 0 := by
        apply LinearMap.ext; intro x
        simp [hx x, hc]
      exact ⟨this, this⟩
    · right
      have h3 := h2 1
      rw [hx (s*1), hx 1] at h3
      refine ⟨?_, j 1, hc, fun x => ⟨hx x, hx x⟩⟩
      have h4 : s * j 1 = t * j 1 := by simpa using h3
      exact mul_right_cancel₀ hc h4
  · intro X Y Z W _ _ _ _ _ _ S1 S2 S3
    have hY := OMA.Sol338103.yz S1 0 (fun i hi => absurd hi (by omega))
    have hZ := OMA.Sol338103.yz S2 1 hY
    have hW := OMA.Sol338103.yz S3 2 hZ
    refine ⟨fun i hi => ⟨fun x y => by rw [hW i hi x, hW i hi y]⟩, ⟨?_⟩⟩
    exact (Module.finBasis ℂ (W 3)).equivFun
