import OMAStatements.S_mo_318966
import Mathlib

-- Problem: mo-318966
-- Upstream: https://mathoverflow.net/questions/318966
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_318966.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I hc f hf
    have hd : ∀ n : ℕ, ∀ a ∈ I ^ n, f a - a ∈ I ^ (n + 1) := by
      intro n
      induction n with
      | zero => intro a _; exact Ideal.pow_le_pow_right (by norm_num) (hf a)
      | succ k ih =>
        intro a ha
        rw [pow_succ] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro x hx y hy
          have e : f (x * y) - x * y = (f x - x) * f y + x * (f y - y) := by
            rw [map_mul]; ring
          rw [e]
          have hfy : f y ∈ I := by
            have h2 : f y - y ∈ I := Ideal.pow_le_self (by norm_num) (hf y)
            simpa using I.add_mem h2 hy
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul (ih x hx) hfy
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul hx (hf y)
        · intro x y hx hy
          have e : f (x + y) - (x + y) = (f x - x) + (f y - y) := by
            rw [map_add]; ring
          rw [e]; exact Ideal.add_mem _ hx hy
    have hpres : ∀ n : ℕ, ∀ a ∈ I ^ n, f a ∈ I ^ n := by
      intro n a ha
      have := Ideal.pow_le_pow_right (Nat.le_succ n) (hd n a ha)
      simpa using (I ^ n).add_mem this ha
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have : ∀ n, x - y ∈ I ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          have := hd k _ ih
          rw [h0] at this
          simpa using (I ^ (k + 1)).neg_mem this
      exact sub_eq_zero.mp (hc.1 _ this)
    · intro y
      let u : ℕ → R := fun n => Nat.rec 0 (fun _ v => v + (y - f v)) n
      have hu : ∀ n, u (n + 1) = u n + (y - f (u n)) := fun n => rfl
      have hr : ∀ n, y - f (u n) ∈ I ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          have e : y - f (u (k + 1)) = -(f (y - f (u k)) - (y - f (u k))) := by
            rw [hu, map_add]; ring
          rw [e]; exact (I ^ (k + 1)).neg_mem (hd k _ ih)
      have hcau : ∀ m n : ℕ, m ≤ n → u n - u m ∈ I ^ m := by
        intro m n hmn
        induction n, hmn using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have e : u (k + 1) - u m = (u k - u m) + (y - f (u k)) := by rw [hu]; ring
          rw [e]
          exact (I ^ m).add_mem ih (Ideal.pow_le_pow_right hk (hr k))
      obtain ⟨x, hx⟩ := hc.2 u hcau
      refine ⟨x, ?_⟩
      have : ∀ m, y - f x ∈ I ^ m := by
        intro m
        have e : y - f x = (y - f (u m)) - f (x - u m) := by rw [map_sub]; ring
        rw [e]
        exact (I ^ m).sub_mem (hr m) (hpres m _ (hx m))
      exact (sub_eq_zero.mp (hc.1 _ this)).symm
  · intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M h
    have hb : L.inv ≫ (F.map a ≫ M.hom) = G.map b := by
      rw [← h]; simp
    let e1 : F.obj (image a) ≅ image (F.map a) := (PreservesImage.iso F a).symm
    let e2 : image (F.map a) ≅ image (G.map b) :=
      image.compIso (F.map a) M.hom ≪≫
        (asIso (image.preComp L.inv (F.map a ≫ M.hom))).symm ≪≫ image.eqToIso hb
    let e3 : image (G.map b) ≅ G.obj (image b) := PreservesImage.iso G b
    refine ⟨e1 ≪≫ e2 ≪≫ e3, ?_⟩
    intro W _ stalk φ
    exact (φ.naturality (e1 ≪≫ e2 ≪≫ e3).hom).symm
