import OMAStatements.S_mo_486496
import Mathlib

-- Problem: mo-486496
-- Upstream: https://mathoverflow.net/questions/486496
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_486496
open OMA.S_mo_486496

lemma qr {p : ℕ} [Fact p.Prime] (a : ℤ) :
    isQuadResMod a p ↔ IsSquare (a : ZMod p) := by
  unfold isQuadResMod
  simp only [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, hx.symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.val, x.val_lt⟩, by simpa using hx.symm⟩

lemma part0 : (∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) →
      (L.filter (fun p => p % 4 == 1)).length = omegaQuad (-1) L - omegaQ L ∧
      (L.filter (fun p => p % 4 == 3)).length = 2 * omegaQ L - omegaQuad (-1) L) := by
  intro L h
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons p L ih =>
    obtain ⟨hp, hn⟩ := h p (by simp)
    have : Fact p.Prime := ⟨hp⟩
    specialize ih fun r hr => h r (by simp [hr])
    have ho := hp.eq_two_or_odd.resolve_left hn
    simp [omegaQ, omegaQuad] at ih
    have bounds : L.length ≤ (L.map (quadSplitCount (-1))).sum ∧ (L.map (quadSplitCount (-1))).sum ≤ 2 * L.length := by
      clear ih h
      induction L with
      | nil => simp
      | cons x xs hi =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        unfold quadSplitCount at *
        split <;> omega
    rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with e | e <;>
      simp [omegaQ, omegaQuad, quadSplitCount, qr,
        ZMod.exists_sq_eq_neg_one_iff, e] <;> omega

lemma part1 : (∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) →
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 1)).length : ℤ) =
        (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) + (omegaQuad (-2) L : ℤ) -
          4 * (omegaQ L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 3)).length : ℤ) =
        2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) +
          (omegaQuad (-2) L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 5)).length : ℤ) =
        2 * (omegaQ L : ℤ) + (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) -
          (omegaQuad (-2) L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 7)).length : ℤ) =
        2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) -
          (omegaQuad (-2) L : ℤ)) := by
  intro L h
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons p L ih =>
    obtain ⟨hp, hn⟩ := h p (by simp)
    have : Fact p.Prime := ⟨hp⟩
    specialize ih fun r hr => h r (by simp [hr])
    have ho := hp.eq_two_or_odd.resolve_left hn
    simp [omegaQ, omegaQuad] at ih
    rcases show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega with e | e | e | e
    all_goals
      have e4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases e4 with f | f <;> try omega
      all_goals
        simp [omegaQ, omegaQuad, quadSplitCount, qr,
          ZMod.exists_sq_eq_neg_one_iff, ZMod.exists_sq_eq_two_iff hn,
          ZMod.exists_sq_eq_neg_two_iff hn, e, f] ; omega

lemma lsprod {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (d : ι → ℤ) :
    legendreSym p (∏ i ∈ s, d i) = ∏ i ∈ s, legendreSym p (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [legendreSym.at_one]
  | @insert a s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, legendreSym.mul, ih]

lemma signLS {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    quadCharSign a p = legendreSym p a := by
  unfold quadCharSign
  by_cases h : isQuadResMod a p
  · rw [if_pos h, (legendreSym.eq_one_iff p ha).mpr ((qr a).mp h)]
  · rw [if_neg h, (legendreSym.eq_neg_one_iff p).mpr (mt (qr a).mpr h)]

lemma part2 : (∀ (p ℓ : ℕ), Nat.Prime p → p ≠ 2 → Nat.Prime ℓ → ℓ ≠ 2 → p ≠ ℓ →
        (quadSplitCount (primeDisc ℓ) p = 2 ↔ isQuadResMod (p : ℤ) ℓ)) := by
  intro p l hp hn hl hm h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact l.Prime := ⟨hl⟩
  have a : ((l : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
    exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hl).mpr h))
  have b : ((p : ℤ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
    exact (hl.coprime_iff_not_dvd.mp ((Nat.coprime_primes hl hp).mpr h.symm))
  have c : ((primeDisc l : ℤ) : ZMod p) ≠ 0 := by simp [primeDisc]; simpa using a
  have powLS (n : ℕ) : legendreSym p ((-1 : ℤ)^n) = legendreSym p (-1) ^ n := by
    induction n with
    | zero => simp [legendreSym.at_one]
    | succ n ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
  simp only [quadSplitCount, qr, ← legendreSym.eq_one_iff p c,
    ← legendreSym.eq_one_iff l b]
  rw [primeDisc, legendreSym.mul, powLS, legendreSym.at_neg_one hn,
    ZMod.χ₄_eq_neg_one_pow ((hp.mod_two_eq_one_iff_ne_two).mpr hn),
    ← pow_mul, ← legendreSym.quadratic_reciprocity' hn hm]
  split <;> simp_all

lemma step (a : ℤ) (p : ℕ) (L : List ℕ) :
    2 * (omegaQuad a (p :: L) : ℤ) - 3 * (omegaQ (p :: L) : ℤ) =
    quadCharSign a p + (2 * (omegaQuad a L : ℤ) - 3 * (omegaQ L : ℤ)) := by
  simp only [omegaQuad, omegaQ, List.map_cons, List.sum_cons, List.length_cons,
    quadSplitCount, quadCharSign]
  split <;> omega

lemma walsh : (∀ (k : ℕ) (d ε : Fin k → ℤ) (L : List ℕ),
        (∀ j, ε j = 1 ∨ ε j = -1) →
        (∀ p ∈ L, Nat.Prime p ∧ ∀ j, ¬ ((p : ℤ) ∣ d j)) →
        (2 : ℤ) ^ k * ((L.filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length : ℤ) =
          ∑ S : Finset (Fin k),
            (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) L : ℤ) - 3 * (omegaQ L : ℤ))) := by
  intro k d ε L he h
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons p L ih =>
    obtain ⟨hp, hd⟩ := h p (by simp)
    have : Fact p.Prime := ⟨hp⟩
    specialize ih fun r hr => h r (by simp [hr])
    have nz (i) : (d i : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hd i)
    have mult (s : Finset (Fin k)) :
        quadCharSign (∏ i ∈ s, d i) p = ∏ i ∈ s, quadCharSign (d i) p := by
      have ne : ((∏ i ∈ s, d i : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => nz i
      rw [signLS ne, lsprod]
      exact Finset.prod_congr rfl fun i _ => (signLS (nz i)).symm
    simp only [step, mult, mul_add, Finset.sum_add_distrib, ← ih]
    have expand := Finset.prod_one_add (f := fun i => ε i * quadCharSign (d i) p) Finset.univ
    simp only [Finset.powerset_univ, Finset.prod_mul_distrib] at expand
    rw [← expand]
    by_cases hm : ∀ i, quadCharSign (d i) p = ε i
    · have eq (i) : 1 + ε i * quadCharSign (d i) p = 2 := by
        rw [hm]; rcases he i with e | e <;> rw [e] <;> norm_num
      simp only [eq]
      simp [hm, mul_add, add_comm]
    · have bad := hm
      push Not at bad
      obtain ⟨i, hi⟩ := bad
      have z : 1 + ε i * quadCharSign (d i) p = 0 := by
        unfold quadCharSign at hi ⊢
        rcases he i with e | e <;> rw [e] at hi ⊢ <;> split <;> simp_all
      rw [Finset.prod_eq_zero (Finset.mem_univ i) z]
      simp [hm]

lemma crt {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q)
    (u : ZMod p) (v : ZMod q) : ∃ x : ℤ, (x : ZMod p) = u ∧ (x : ZMod q) = v := by
  obtain ⟨x, h, g⟩ := Nat.chineseRemainder co u.val v.val
  exact ⟨x, by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h,
    by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr g⟩

lemma both {p q : ℕ} (co : p.Coprime q) (x : ℤ)
    (h : (x : ZMod p) = 0) (g : (x : ZMod q) = 0) : ((p*q : ℕ) : ℤ) ∣ x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h g
  exact Int.natCast_dvd.mpr (co.mul_dvd_of_dvd_of_dvd h g)

lemma recover {p q : ℕ} (hq : q.Prime) (x : ℤ)
    (h : (x : ZMod p) = 0) (g : (x : ZMod q) ≠ 0) :
    ¬ ((p*q : ℕ) : ℤ) ∣ x ∧ Int.gcd x ((p*q : ℕ) : ℤ) = p := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at g
  constructor
  · rw [Int.natCast_dvd]
    exact fun e => g (dvd_trans (dvd_mul_left _ _) e)
  · change Nat.gcd x.natAbs (Int.natAbs _) = p
    rw [Int.natAbs_natCast, Nat.gcd_comm, Nat.mul_comm,
      (hq.coprime_iff_not_dvd.mpr g).gcd_mul_left_cancel, Nat.gcd_eq_left h]

lemma twice {p : ℕ} [Fact p.Prime] (hn : p ≠ 2) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    {u : ZMod p} (hu : (a : ZMod p) = u * u) : u + u ≠ 0 := by
  have nz : u ≠ 0 := by
    intro e
    apply ha
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hu, e, zero_mul]
  have two : (2 : ZMod p) ≠ 0 := by
    have hp : p.Prime := Fact.out
    have c := (Nat.coprime_primes hp Nat.prime_two).mpr hn
    simpa using (show ((2 : ℤ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hp.coprime_iff_not_dvd.mp c)
  rw [← two_mul]
  exact mul_ne_zero two nz

lemma part3 : (∀ (p q : ℕ), Nat.Prime p → p ≠ 2 → Nat.Prime q → q ≠ 2 → p ≠ q →
      (∃ d : ℤ, ¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ omegaQuad d [p, q] = 3) ∧
      (∀ a : ℤ, ¬ ((p : ℤ) ∣ a) → ¬ ((q : ℤ) ∣ a) → omegaQuad a [p, q] = 4 →
        ∃ x y : ℤ,
          ((p * q : ℕ) : ℤ) ∣ (x * x - a) ∧
          ((p * q : ℕ) : ℤ) ∣ (y * y - a) ∧
          ¬ (((p * q : ℕ) : ℤ) ∣ (x - y)) ∧
          ¬ (((p * q : ℕ) : ℤ) ∣ (x + y)) ∧
          Int.gcd (x - y) ((p * q : ℕ) : ℤ) = p ∧
          Int.gcd (x + y) ((p * q : ℕ) : ℤ) = q)) := by
  intro p q hp hn hq hm h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have co := (Nat.coprime_primes hp hq).mpr h
  constructor
  · obtain ⟨v, hv⟩ := FiniteField.exists_nonsquare (F := ZMod q)
      (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨d, a, b⟩ := crt co 1 v
    refine ⟨d, ?_, ?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, a]
      exact one_ne_zero
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, b]
      exact fun e => hv ⟨0, by simp [e]⟩
    · simp [omegaQuad, quadSplitCount, qr, a, b, hv]
  · intro a ha hb hs
    have sq : IsSquare (a : ZMod p) ∧ IsSquare (a : ZMod q) := by
      simp only [omegaQuad, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        quadSplitCount, qr] at hs
      split_ifs at hs <;> simp_all
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := sq
    obtain ⟨x, xp, xq⟩ := crt co u v
    obtain ⟨y, yp, yq⟩ := crt co u (-v)
    have sub := recover (p := p) hq (x-y) (by simp [xp, yp])
      (by simpa [xq, yq, sub_neg_eq_add] using twice hm hb hv)
    have add := recover (p := q) hp (x+y) (by simp [xq, yq])
      (by simpa [xp, yp] using twice hn ha hu)
    rw [Nat.mul_comm q p] at add
    exact ⟨x, y, both co _ (by simp [xp, hu]) (by simp [xq, hv]),
      both co _ (by simp [yp, hu]) (by simp [yq, hv]), sub.1, add.1, sub.2, add.2⟩

end OMA.Aux_mo_486496

open OMA.Aux_mo_486496 in
theorem OMA.solution : type_of% @OMA.S_mo_486496.main := by
  exact ⟨part0, part1, ⟨walsh, part2⟩, part3⟩
