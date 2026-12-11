import OMAReductions.R_oeis_a256224_R1
import Mathlib

-- Step oeis-a256224.R1.H1: hypothesis H1 of reduction oeis-a256224.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a256224


namespace OMA.AuxStep

open OMA.S_oeis_a256224

def ppb (g : ℕ) : Bool :=
  decide (2 ≤ g) && (List.range (g + 1)).any (fun k => Nat.minFac g ^ k == g)

theorem ppb_iff (g : ℕ) : ppb g = true ↔ IsPrimePow g := by
  unfold ppb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h2, k, hk, hkg⟩
    have hp : (Nat.minFac g).Prime := Nat.minFac_prime (by omega)
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hkg
      omega
    exact ⟨Nat.minFac g, k, hp.prime, Nat.pos_of_ne_zero hk0, hkg⟩
  · intro h
    obtain ⟨p, k, hp, hk, rfl⟩ := h
    have hpp : Nat.Prime p := hp.nat_prime
    have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hpp.one_lt
    have hmp : (Nat.minFac (p ^ k)).Prime := Nat.minFac_prime (by omega)
    have hd : Nat.minFac (p ^ k) ∣ p :=
      hmp.dvd_of_dvd_pow (Nat.minFac_dvd _)
    have heq : Nat.minFac (p ^ k) = p := (Nat.prime_dvd_prime_iff_eq hmp hpp).mp hd
    have h3 : k < p ^ k := Nat.lt_pow_self hpp.one_lt
    exact ⟨h1, k, by omega, by rw [heq]⟩

def pb (L : List ℕ) (m : ℕ) : Bool :=
  decide (m ∉ L) && ppb (Nat.gcd (L.getD 1 0) m) && decide (Nat.gcd (L.getD 0 0) m = 1)

theorem pb_iff (L : List ℕ) (m : ℕ) : pb L m = true ↔
    (m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧ Nat.gcd (L.getD 0 0) m = 1) := by
  unfold pb
  simp [ppb_iff, and_assoc]

def step (L : List ℕ) : Option ℕ := (List.range 100000).find? (pb L)

theorem step_sInf (L : List ℕ) (m : ℕ) (h : step L = some m) :
    sInf {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
        Nat.gcd (L.getD 0 0) m = 1} = m := by
  unfold step at h
  have h1 := List.find?_some h
  obtain ⟨i, hi, hmi, hbefore⟩ := (List.find?_eq_some_iff_getElem.mp h).2
  have hi' : i = m := by simpa using hmi
  subst hi'
  apply le_antisymm
  · exact Nat.sInf_le ((pb_iff L _).mp h1)
  · apply le_csInf ⟨i, (pb_iff L _).mp h1⟩
    intro s hs
    by_contra hlt
    push Not at hlt
    have hsl : s < 100000 := by simp at hi; omega
    have := hbefore s hlt
    have e : (List.range 100000)[s]'(by simpa using hsl) = s := by simp
    rw [e, (pb_iff L s).mpr hs] at this
    simp at this

def run : ℕ → List ℕ → Option (List ℕ)
  | 0, L => some L
  | n + 1, L => (step L).bind fun m => run n (m :: L)

theorem run_f (n : ℕ) : ∀ (k : ℕ) (L : List ℕ), OMA.S_oeis_a256224.f k = L →
    ∀ L', run n L = some L' → OMA.S_oeis_a256224.f (k + n) = L' := by
  induction n with
  | zero =>
    intro k L hL L' h
    simp [run] at h
    subst h; simpa using hL
  | succ n ih =>
    intro k L hL L' h
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    have := ih (k + 1) (m :: L) (by
      rw [OMA.R_oeis_a256224_R1.f_succ, hL, step_sInf L m hm]) L' h
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact this

def chk (L : List ℕ) : Bool := (List.range 101).all fun m => decide (m = 0) || decide (m ∈ L)

theorem run_ok : ((run 210 [3, 2, 1]).map chk) = some true := by decide +kernel

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a256224_R1.H1 := by
  unfold OMA.R_oeis_a256224_R1.H1
  intro m hm1 hm2
  obtain ⟨L, hL⟩ : ∃ L, OMA.AuxStep.run 210 [3, 2, 1] = some L := by
    cases h : OMA.AuxStep.run 210 [3, 2, 1] with
    | none => have := OMA.AuxStep.run_ok; rw [h] at this; simp at this
    | some L => exact ⟨L, rfl⟩
  have hf : OMA.S_oeis_a256224.f 210 = L := by
    simpa using OMA.AuxStep.run_f 210 0 [3, 2, 1] rfl L hL
  have hc := OMA.AuxStep.run_ok
  rw [hL] at hc
  simp only [Option.map_some, Option.some.injEq, OMA.AuxStep.chk, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hmem : m ∈ L := by
    rcases hc m (by omega) with h | h
    · omega
    · exact h
  rw [← hf] at hmem
  have hmem' : m ∈ (OMA.S_oeis_a256224.f 210).reverse := List.mem_reverse.mpr hmem
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmem'
  have hlen : (OMA.S_oeis_a256224.f 210).reverse.length = 213 := by
    rw [List.length_reverse, (OMA.R_oeis_a256224_R1.inv 210).2.2.2.1]
  refine ⟨i + 1, by omega, ?_⟩
  rw [OMA.R_oeis_a256224_R1.a_eq (i + 1) (max (i + 1) 210) (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [OMA.R_oeis_a256224_R1.rev_getD_le 210 (max (i + 1) 210) i (by omega) (by omega)]
  rw [List.getD_eq_getElem _ _ hi, hgi]
