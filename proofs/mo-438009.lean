import OMAStatements.S_mo_438009
import Mathlib

-- Problem: mo-438009
-- Upstream: https://mathoverflow.net/questions/438009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped UpperHalfPlane Topology
open Complex Filter OMA.S_mo_438009

namespace OMA.Aux_mo_438009
noncomputable def reg (y : ℍ) (z : ℂ) :=
  z ^ 2 * (periods y).weierstrassPExcept 0 z + 1

lemma rc (y : ℍ) : ContinuousAt (reg y) 0 :=
  (continuousAt_id.pow 2 |>.mul ((periods y).analyticAt_weierstrassPExcept 0).continuousAt).add
    continuousAt_const

lemma re (y : ℍ) (z : ℂ) (h : z ≠ 0) : reg y z = z^2 * wp y z := by
  simpa [reg, wp, h] using
    ((periods y).ite_eq_one_sub_sq_mul_weierstrassP 0 (periods y).lattice.zero_mem z).symm

lemma avoid (u w x : ℍ) : ∀ᶠ z : ℂ in 𝓝 0,
    reg w z + reg x (2*z) ≠ reg u z := by
  have hc : ContinuousAt (fun z : ℂ => reg w z + reg x (2*z) - reg u z) 0 := by
    refine ((rc w).add ?_).sub (rc u)
    exact ContinuousAt.comp (f := fun z : ℂ => 2*z) (g := reg x)
      (by simpa using rc x) (continuousAt_const.mul continuousAt_id)
  filter_upwards [hc.eventually_ne (by simp [reg] : reg w 0 + reg x (2*0) - reg u 0 ≠ 0)]
    with z hz using sub_ne_zero.mp hz


lemma near (L : PeriodPair) : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → L.weierstrassP z ≠ 0 := by
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1) 0 :=
    (continuousAt_id.pow 2 |>.mul (L.analyticAt_weierstrassPExcept 0).continuousAt).add
      continuousAt_const
  filter_upwards [hc.eventually_ne (show (0 : ℂ) ^ 2 * L.weierstrassPExcept 0 0 + 1 ≠ 0 by simp)]
    with z hz hn he
  have e := L.ite_eq_one_sub_sq_mul_weierstrassP 0 (L.lattice.zero_mem) z
  exact hz (by simpa [hn, he] using e.symm)

lemma shift (x y : ℍ) (k : ℤ) (h : (y : ℂ) = x + (k : ℂ)) (z : ℂ) :
    wp y z = wp x z := by
  have eq : (periods y).lattice = (periods x).lattice := by
    ext w
    simp only [PeriodPair.mem_lattice, periods, h, mul_one]
    constructor
    · rintro ⟨m,n,rfl⟩
      exact ⟨m, n + m*k, by push_cast; ring⟩
    · rintro ⟨m,n,rfl⟩
      exact ⟨m, n - m*k, by push_cast; ring⟩
  unfold wp PeriodPair.weierstrassP
  rw [eq]

end OMA.Aux_mo_438009

open OMA.Aux_mo_438009

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438009.main) := by
  intro H
  obtain ⟨F, hF⟩ := H 2 Nat.prime_two
  let τ := UpperHalfPlane.I
  let x := scale 2 Nat.prime_two.pos τ
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  let u := upper 2 Nat.prime_two.pos 0 τ
  let w := upper 2 Nat.prime_two.pos 1 τ
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((ht.eventually (near (periods τ))).and (ht.eventually (avoid u w x)))
  let N := 2*M+1
  have hN : 0 < N := by unfold N; omega
  have ho : ¬ 2 ∣ N := by unfold N; omega
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨ha,hb⟩ := hM N (by unfold N; omega)
  have non : 1 / (N : ℂ) ∉ (periods τ).lattice := by
    intro h
    exact ha (div_ne_zero one_ne_zero hn) ((periods τ).weierstrassP_coe ⟨_,h⟩)
  have pt (y : ℍ) : torsionPoint N 0 1 y = 1 / (N : ℂ) := by simp [torsionPoint]
  have qt (y : ℍ) : torsionPoint (2*N) 0 2 y = 1 / (N : ℂ) := by
    simp [torsionPoint]
    field_simp
  have a := hF N 0 1 τ hN (by rw [pt]; exact non)
  have b := hF (2*N) 0 2 τ (by positivity) (by rw [qt]; exact non)
  rw [pt] at a
  rw [qt] at b
  have e := a.symm.trans b
  simp only [heckeValue, pt, qt, if_neg ho, if_pos (dvd_mul_right 2 N), add_zero] at e
  have sh : wp (upper 2 Nat.prime_two.pos N τ) (1 / (N : ℂ)) = wp w (1 / (N : ℂ)) := by
    apply shift _ _ (M : ℤ)
    simp [upper, N, w]
    ring
  have sh' : wp (upper 2 Nat.prime_two.pos (2*N) τ) (1 / (N : ℂ)) = wp u (1 / (N : ℂ)) := by
    apply shift _ _ (N : ℤ)
    simp [upper, u]
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_mul, mul_zero, mul_one, zero_add, sh, sh'] at e
  let v := -Nat.gcdB 2 (N^2)
  have l : (v : ℂ) * (x : ℂ) ∈ (periods x).lattice :=
    PeriodPair.mem_lattice.mpr ⟨v, 0, by simp [periods]⟩
  have ep : torsionPoint N (0 * Nat.gcdA 2 (N^2) + 1 * N * v) (0 * N + 1 * 2) x =
      2 * (1 / (N : ℂ)) + (v : ℂ) * (x : ℂ) := by
    simp [torsionPoint]
    field_simp
    ring
  rw [ep] at e
  have per : wp x (2 * (1 / (N : ℂ)) + (v : ℂ) * (x : ℂ)) = wp x (2 * (1 / (N : ℂ))) :=
    (periods x).weierstrassP_add_coe _ ⟨_,l⟩
  rw [per] at e
  have nz := div_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0) hn
  apply hb
  rw [re _ _ nz, re _ _ (mul_ne_zero (by norm_num) nz), re _ _ nz]
  linear_combination 2 * (1 / (N : ℂ))^2 * e
