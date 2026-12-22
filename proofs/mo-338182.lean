import OMAStatements.S_mo_338182
import Mathlib

-- ID: mo-338182
-- UTC: 2026-12-22T16:49:14Z
-- SHA: 5413a6b90328c81e9323d1c5dd3fb9419b835e47
-- Local statement: a5cbfcb8f87038fd72f8701f02ec5a4c797dde09
-- Model: GPT-6

open OMA.S_mo_338182 Finset UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n odd perf
  have pos := perf.2
  have hn : 1 < n := by
    by_contra! h
    obtain rfl : n = 1 := by omega
    simpa [Nat.properDivisors_one] using perf.1
  let p := greatestPrimeFactor n
  have hp : p ∈ n.primeFactors := by
    obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr hn) id
    exact (show p = i from he).symm ▸ hi
  have prime := (Nat.mem_primeFactors.mp hp).1
  have pd := Nat.dvd_of_mem_primeFactors hp
  have rd : squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  have rl : squarefreeRadical n < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd pos rd) ?_
    intro eq
    have sf : Squarefree n := by
      have e : radical n = n := (Nat.radical_eq_prod_primeFactors.trans eq)
      exact e ▸ (squarefree_radical (a := n))
    have sum : ∏ q ∈ n.primeFactors, (q + 1) = 2 * n := by
      rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mp perf,
        ← Nat.divisors_filter_squarefree_of_squarefree sf,
        Nat.sum_divisors_filter_squarefree pos.ne', prod_add_one]
      have he : (normalizedFactors n).toFinset = n.primeFactors :=
        by rw [Nat.factors_eq, Nat.primeFactors]; convert! List.toFinset_coe _
      simp only [he, Finset.prod_val, id_eq]
    have div : p ∣ ∏ q ∈ n.primeFactors, (q + 1) := sum.symm ▸ dvd_mul_of_dvd_right pd 2
    obtain ⟨q,hq,dq⟩ := (prime.prime.dvd_finsetProd_iff _).mp div
    have le : q ≤ p := le_sup (f := id) hq
    have ge := Nat.le_of_dvd (Nat.succ_pos q) dq
    obtain ⟨a,ha⟩ := odd.of_dvd_nat pd
    obtain ⟨b,hb⟩ := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have h1 := prime.one_lt
    have h3 : q + 1 = p + 1 := by omega
    rw [h3, Nat.dvd_add_right (dvd_refl p)] at dq
    exact prime.not_dvd_one dq
  have pl : p < n := lt_of_le_of_lt (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos rd pos) (Finset.dvd_prod_of_mem (fun i => i) hp)) rl
  have upper (b : ℕ) (db : b ∣ n) (lb : b < n) : sumBelow n b ≤ n - b := by
    let s := n.divisors.filter (· < b)
    have sub : insert b s ⊆ n.properDivisors := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact Nat.mem_properDivisors.mpr ⟨db,lb⟩
      obtain ⟨di,li⟩ := mem_filter.mp hi
      exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp di).1,li.trans lb⟩
    have hh := sum_le_sum_of_subset (f := fun i : ℕ => i) sub
    rw [sum_insert (by simp [s]), perf.1] at hh
    change b + sumBelow n b ≤ n at hh
    omega
  refine ⟨?_,upper p pd pl,?_,upper _ rd rl⟩
  · let t := n.primeFactors.filter (· < p)
    have one : 1 ∉ t := fun h => Nat.not_prime_one
      (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
    have sub : insert 1 t ⊆ n.divisors.filter (· < p) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,pos.ne'⟩,prime.one_lt⟩
      obtain ⟨di,li⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors di,pos.ne'⟩,li⟩
    have hh := sum_le_sum_of_subset (f := fun i : ℕ => i) sub
    rw [sum_insert one] at hh
    exact hh
  · apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨di,li⟩ := Nat.mem_properDivisors.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨di.trans rd,pos.ne'⟩,li⟩
