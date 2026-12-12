import OMAStatements.S_mo_164460
import Mathlib

-- Problem: mo-164460
-- Upstream: https://mathoverflow.net/questions/164460
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_164460

namespace OMA.Aux_mo_164460

variable {n M : ℕ}

lemma expand (v : Fin n → ℚ) :
    v = ∑ i, v i • (Pi.single i 1 : Fin n → ℚ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma lattice_sum_mem (f : Fin n → Fin n → ℚ) (hf : ∀ i, f i ∈ scaledLattice n M) :
    ∑ i, f i ∈ scaledLattice n M := by
  intro j
  choose z hz using fun i => hf i j
  exact ⟨∑ i, z i, by simp [Finset.sum_apply, hz, Finset.mul_sum]⟩

lemma scale (hM : 0 < M) (v : Fin n → ℚ) :
    v ∈ scaledLattice n M ↔ (M : ℚ)⁻¹ • v ∈ scaledLattice n 1 := by
  have hm : (M : ℚ) ≠ 0 := by positivity
  simp only [scaledLattice, Set.mem_ofPred, Pi.smul_apply, smul_eq_mul,
    Nat.cast_one, one_mul, inv_mul_eq_iff_eq_mul₀ hm]

end OMA.Aux_mo_164460

open OMA.Aux_mo_164460

theorem OMA.solution : type_of% @OMA.S_mo_164460.main := by
  intro n br _ _ A hA D hD
  let e (i : Fin n) : Fin n → ℚ := Pi.single i 1
  let c (t : Fin n × Fin n × Fin n) := br (e t.1) (e t.2.1) t.2.2
  let B := ∏ t, (c t).den
  let M := D * B
  have hM : 0 < M := Nat.mul_pos hD (Finset.prod_pos fun t _ => (c t).den_pos)
  have closed : ∀ u ∈ scaledLattice n M, ∀ v ∈ scaledLattice n M,
      ∀ (p : ℤ) (q : ℕ), q ∣ D → ((p : ℚ) / (q : ℚ)) • br u v ∈ scaledLattice n M := by
    intro u hu v hv p q hq
    have hqn : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hq hD).ne'
    obtain ⟨a, ha⟩ := hq
    rw [expand u, expand v, map_sum br, LinearMap.sum_apply, Finset.smul_sum]
    apply lattice_sum_mem
    intro i
    rw [map_sum, Finset.smul_sum]
    apply lattice_sum_mem
    intro j k
    obtain ⟨x, hx⟩ := hu i
    obtain ⟨y, hy⟩ := hv j
    let r := c (i,j,k)
    have hd : r.den ∣ B := Finset.dvd_prod_of_mem (fun t => (c t).den) (Finset.mem_univ (i,j,k))
    obtain ⟨b, hb⟩ := hd
    refine ⟨p * x * y * a * b * r.num, ?_⟩
    rw [map_smul br, LinearMap.smul_apply, map_smul, hx, hy]
    simp only [Pi.smul_apply, smul_eq_mul]
    change (p : ℚ) / q * (M * (x : ℚ) * (M * (y : ℚ) * r)) = _
    push_cast
    rw [← r.mul_den_eq_num]
    unfold M
    rw [ha, hb]
    push_cast
    field_simp
  refine ⟨M, hM, ?_, ?_, ?_, ?_, ?_, closed⟩
  · intro i
    exact ⟨0, by simp⟩
  · intro u hu v hv i
    obtain ⟨x, hx⟩ := hu i
    obtain ⟨y, hy⟩ := hv i
    exact ⟨x + y, by simp [hx, hy, mul_add]⟩
  · intro u hu i
    obtain ⟨x, hx⟩ := hu i
    exact ⟨-x, by simp [hx]⟩
  · intro u hu v hv
    simpa using closed u hu v hv 1 1 (one_dvd D)
  · intro v
    rw [scale hM, scale hM, hA, map_smul]
