import OMAStatements.S_mo_457572
import Mathlib

-- Problem: mo-457572
-- Upstream: https://mathoverflow.net/questions/457572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_457572

namespace OMA.Aux_mo_457572

lemma removePrime {R : Type*} [CommRing R] {p N q : ℕ} (F : HidaEigenform R p N)
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    ∃ G : HidaEigenform R p (N * q),
      (∀ n : ℕ, q ∣ n → G.coeff n = 0) ∧ (HasCM G ↔ HasCM F) := by
  have hqp : ¬ q ∣ p := by simp [Nat.dvd_prime hp, hq.ne_one, hne]
  let G : HidaEigenform R p (N * q) := {
    coeff := fun n => if q ∣ n then 0 else F.coeff n
    nebentypus := F.nebentypus
    coeff_one := by simp [hq.ne_one, F.coeff_one]
    coeff_mul_coprime := by
      intro m n h
      by_cases hm : q ∣ m <;> by_cases hn : q ∣ n <;>
        simp [hq.dvd_mul, hm, hn, F.coeff_mul_coprime h]
    hecke_prime_pow := by
      intro l hl h r
      simp only [hl.dvd_mul, not_or] at h
      have hn : ¬ q ∣ l := by
        intro hd
        have e := ((Nat.dvd_prime hl).mp hd).resolve_left hq.ne_one
        exact h.1.2 (e ▸ dvd_refl q)
      have hd (k : ℕ) : ¬ q ∣ l ^ k := fun d => hn (hq.dvd_of_dvd_pow d)
      simpa only [if_neg hn, if_neg (hd _)] using
        F.hecke_prime_pow hl (by simp [hl.dvd_mul, h.1.1, h.2]) r
    p_ordinary := by simpa only [if_neg hqp] using F.p_ordinary
  }
  refine ⟨G, fun n h => by simp [G, h], ?_⟩
  constructor
  · rintro ⟨D, η, ⟨h1, hm, hz, hs, hi⟩, hc⟩
    refine ⟨D * q, fun n => if q ∣ n then 0 else η n, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [hq.ne_one, h1]
    · intro m n
      by_cases a : q ∣ m <;> by_cases b : q ∣ n <;> simp [hq.dvd_mul, a, b, hm]
    · intro n h
      dsimp only
      split
      · rfl
      · next hn =>
          exact hz n fun hD => h (Nat.coprime_mul_iff_right.mpr
            ⟨hD, (hq.coprime_iff_not_dvd.mpr hn).symm⟩)
    · intro n h
      obtain ⟨a,b⟩ := Nat.coprime_mul_iff_right.mp h
      simpa only [if_neg (hq.coprime_iff_not_dvd.mp b.symm)] using hs n a
    · intro M
      obtain ⟨l, hlt, hl, hd, he⟩ := hi (max M q)
      have hn : ¬ q ∣ l := by simp [Nat.dvd_prime hl, hq.ne_one, show q ≠ l by omega]
      exact ⟨l, by omega, hl, by simp [hl.dvd_mul, hd, Nat.dvd_prime hq, hl.ne_one,
        show l ≠ q by omega], by simp [hn, he]⟩
    · intro l hl hd
      simp only [hl.dvd_mul, not_or] at hd
      have hn : ¬ q ∣ l := fun d =>
        hd.2 (dvd_of_eq (((Nat.dvd_prime hl).mp d).resolve_left hq.ne_one).symm)
      simpa [G, hn] using hc l hl hd.1
  · rintro ⟨D, η, hη, hc⟩
    refine ⟨D, η, hη, ?_⟩
    intro l hl hd
    by_cases h : q ∣ l
    · simp [G, h]
    · simpa [G, h] using hc l hl hd

end OMA.Aux_mo_457572

theorem OMA.solution : type_of% @OMA.S_mo_457572.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p N D F η h2 hc l hl hd he
    apply h2
    have h := hc l hl hd
    rw [he, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h
  · intro R _ p N q F hp hq _ hne
    exact OMA.Aux_mo_457572.removePrime F hp hq hne
  · intro p hp
    let F : HidaEigenform ℤ p 1 := {
      coeff := fun _ => 1
      nebentypus := fun _ => 0
      coeff_one := rfl
      coeff_mul_coprime := by intros; simp
      hecke_prime_pow := by intros; simp
      p_ordinary := isUnit_one
    }
    obtain ⟨q, hlt, hq⟩ := Nat.exists_infinite_primes (p + 1)
    obtain ⟨G, hz, hc⟩ := OMA.Aux_mo_457572.removePrime F hp hq (by omega)
    refine ⟨_, G, ⟨q, hq.pos, hz q (dvd_refl q)⟩, ?_⟩
    intro h
    obtain ⟨D, η, hη, hF⟩ := hc.mp h
    obtain ⟨l, _, hl, hd, he⟩ := hη.2.2.2.2 0
    have hh := hF l hl hd
    norm_num [F, he] at hh
