import OMAStatements.S_mo_262667
import Mathlib

-- Problem: mo-262667
-- Upstream: https://mathoverflow.net/questions/262667
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_262667
open OMA.S_mo_262667

theorem detect {A : Type*} [AddCommGroup A] {p : ℕ}
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    {τ : ∀ n, H (n + 1) →+ H n} {κ : ∀ n, A →+ H n}
    (hp : 2 ≤ p) (hc : HasTorsionFreeCoords A) (hs : IsKummerSystem p H τ κ)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) :
    ∃ n : ℕ, m • κ n x ≠ 0 := by
  obtain ⟨f, hf⟩ := hc x hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (m * f x).natAbs (show 1 < p by omega)
  refine ⟨n, fun h => ?_⟩
  rw [← map_zsmul] at h
  obtain ⟨b, hb⟩ := (hs.1 n _).mp h
  have he := congrArg f hb
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at he
  simp only [Int.cast_id] at he
  have hd : p ^ n ∣ (m * f x).natAbs := by
    rw [← he, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hm hf)) hd)

end OMA.Aux_mo_262667

open OMA.Aux_mo_262667 OMA.S_mo_262667 in
theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A i p H j τ κ hp hc hs
    exact detect hp hc hs
  · intro A i p H G j l τ σ κ ψ hp hc hs _ ht x hx m hm
    by_contra! h
    obtain ⟨k, hk, hz⟩ := ht (fun n => m • κ n x)
      (fun n => by rw [map_zsmul, hs.2]) (fun n => by rw [map_zsmul, h])
    obtain ⟨n, hn⟩ := detect hp hc hs x hx (k * m) (mul_ne_zero hk hm)
    exact hn (by rw [mul_smul]; exact hz n)
  · intro p hp
    let H := fun n : ℕ => ZMod (p ^ n)
    let τ : ∀ n, H (n + 1) →+ H n := fun n =>
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
    let κ : ∀ n, ℤ →+ H n := fun n => (Int.castRingHom (H n)).toAddMonoidHom
    have hc : HasTorsionFreeCoords ℤ := by
      intro x hx
      exact ⟨AddMonoidHom.id ℤ, by simpa using hx 1 one_ne_zero⟩
    have hx : IsNonTorsion (1 : ℤ) := by
      intro m hm
      simpa using hm
    have hs : IsKummerSystem p H τ κ := by
      constructor
      · intro n a
        change (a : ZMod (p ^ n)) = 0 ↔ _
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [dvd_def, zsmul_eq_mul, Int.cast_id, eq_comm]
      · intro n a
        exact map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) a
    exact ⟨ℤ, inferInstance, 1, H, H, inferInstance, inferInstance, τ, τ, κ,
      fun _ => 0, hc, hx, hs, fun n _ => map_zero (τ n), detect hp hc hs 1 hx,
      fun _ => rfl⟩
