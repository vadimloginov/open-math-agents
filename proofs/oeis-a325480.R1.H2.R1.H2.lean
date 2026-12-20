import OMAReductions.R_oeis_a325480_R1_H2_R1
import Mathlib

-- Step oeis-a325480.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a325480.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a325480
open Finset
open scoped BigOperators


namespace OMA.AuxStep
open Finset

lemma bounded {n x L : ℕ} {Q : Finset ℕ} (hL : 0 < L)
    (tab : ∀ p : Fin n, p.val.Prime → p.val ^ (L.factorization p.val + 1) ∈ Q)
    (hx : x ∈ n.smoothNumbers) (avoid : ∀ q ∈ Q, ¬ q ∣ x) : x ∣ L := by
  apply (Nat.factorization_le_iff_dvd hx.1 hL.ne').mp
  intro p
  by_contra! h
  have hp : p.Prime := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_prime x hn] at h
    omega
  have d := (hp.pow_dvd_iff_le_factorization hx.1).mpr h
  exact avoid _ (tab ⟨p, Nat.mem_smoothNumbers'.mp hx p hp
    ((dvd_pow_self p (Nat.succ_ne_zero _)).trans d)⟩ hp) d

lemma selectPow {n m k L p : ℕ} {Q : Finset ℕ} (hL : 0 < L)
    (tab : ∀ r : Fin n, r.val.Prime → r.val ^ (L.factorization r.val + 1) ∈ Q)
    (hs : ∀ j < k, m+3*j ∈ n.smoothNumbers)
    (hp : p.Prime) (hc : (Q.erase (p^(L.factorization p+1))).card < k)
    (sep : ∀ q ∈ Q, ∀ i j : Fin k, q ∣ 3*i.val - 3*j.val → i.val ≤ j.val)
    (hm : 0 < m) :
    ∃ i : Fin k, ∃ d e : ℕ, d ∣ L ∧ ¬ p ∣ d ∧ m+3*i.val = p^e*d := by
  let T := Q.erase (p^(L.factorization p+1))
  have ex : ∃ i : Fin k, ∀ q ∈ T, ¬ q ∣ m+3*i.val := by
    by_contra! h
    choose f hf hd using h
    have le := card_le_card_of_injOn (s:=univ) (t:=T) f (fun i _ => hf i) (by
      intro i _ j _ eq
      have a := hd i
      rw [eq] at a
      have b := hd j
      have s := sep _ (mem_of_mem_erase (hf j))
      apply Fin.ext
      apply le_antisymm
      · apply s i j
        simpa only [Nat.add_sub_add_left] using Nat.dvd_sub a b
      · apply s j i
        simpa only [Nat.add_sub_add_left] using Nat.dvd_sub b a)
    rw [card_univ, Fintype.card_fin] at le
    exact hc.not_ge le
  obtain ⟨i,hi⟩ := ex
  let x := m+3*i.val
  have nd := Nat.not_dvd_ordCompl hp (show x ≠ 0 by unfold x; omega)
  have dv := Nat.ordCompl_dvd x p
  refine ⟨i,_,_,?_,nd,(Nat.ordProj_mul_ordCompl_eq_self x p).symm⟩
  apply bounded hL tab
  · exact Nat.mem_smoothNumbers'.mpr fun r pr dr =>
      Nat.mem_smoothNumbers'.mp (hs i i.isLt) r pr (dr.trans dv)
  intro q hq dq
  by_cases eq : q = p^(L.factorization p+1)
  · subst q
    exact nd ((dvd_pow_self p (Nat.succ_ne_zero _)).trans dq)
  exact hi q (mem_erase.mpr ⟨eq,hq⟩) (dq.trans dv)

lemma reducePow {p M a t : ℕ} (ht : 0 < t)
    (period : p^(a+t) ≡ p^a [MOD M]) (e : ℕ) :
    ∃ b : Fin (a+t), p^e ≡ p^b.val [MOD M] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases small : e < a+t
    · exact ⟨⟨e,small⟩,Nat.ModEq.rfl⟩
    obtain ⟨b,hb⟩ := ih (e-t) (by omega)
    refine ⟨b, Nat.ModEq.trans ?_ hb⟩
    have H := period.mul_right (p^(e-(a+t)))
    rw [← pow_add, ← pow_add, show a+t+(e-(a+t))=e by omega,
      show a+(e-(a+t))=e-t by omega] at H
    exact H

abbrev covered (k : ℕ) (Q : Finset ℕ) (r : ℕ) :=
  ∀ j : Fin k, ∃ q ∈ Q, q ∣ r+3*j.val

lemma sieve {n m k L p M a t : ℕ} {Q : Finset ℕ} (hL : 0 < L)
    (tab : ∀ r : Fin n, r.val.Prime → r.val ^ (L.factorization r.val + 1) ∈ Q)
    (hs : ∀ j < k, m+3*j ∈ n.smoothNumbers)
    (hp : p.Prime) (hc : (Q.erase (p^(L.factorization p+1))).card < k)
    (sep : ∀ q ∈ Q, ∀ i j : Fin k, q ∣ 3*i.val - 3*j.val → i.val ≤ j.val)
    (hm : L < m) (big : 3*k ≤ M) (mult : ∀ q ∈ Q, q ∣ M)
    (ht : 0 < t) (period : p^(a+t) ≡ p^a [MOD M]) :
    ∃ d : Fin (L+1), d.val ∣ L ∧ ¬ p ∣ d.val ∧
    ∃ b : Fin (a+t), ∃ i : Fin k,
      covered k Q (p^b.val*d.val+M-3*i.val) ∧ m ≡ p^b.val*d.val+M-3*i.val [MOD M] := by
  obtain ⟨i,d,e,dv,nd,eq⟩ := selectPow hL tab hs hp hc sep (by omega)
  obtain ⟨b,hb⟩ := reducePow ht period e
  have hi := i.isLt
  have he : m ≡ p^b.val*d+M-3*i.val [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (3*i.val)
    rw [eq, Nat.sub_add_cancel (by omega)]
    exact (hb.mul_right d).trans (by simp [Nat.ModEq])
  refine ⟨⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd hL dv)⟩,dv,nd,b,i,?_,he⟩
  intro j
  by_contra! no
  have dvd := bounded hL tab (hs j j.isLt) (by
    intro q hq dq
    exact no q hq (((he.add_right (3*j.val)).dvd_iff (mult q hq)).mp dq))
  have := Nat.le_of_dvd (by omega) dvd
  omega

abbrev Q4 : Finset ℕ := {16,27,5,7}
abbrev Q6 : Finset ℕ := {8,27,25,7,11,13}

lemma test6 : ∀ d : Fin 181, d.val ∣ 180 → ¬ 3 ∣ d.val →
    ∀ b : Fin 63, ∀ i : Fin 6, ¬ covered 6 Q6 (3^b.val*d.val+5405400-3*i.val) := by
  decide +kernel

lemma test2 : ∀ d : Fin 73, d.val ∣ 72 → ¬ 2 ∣ d.val →
    ∀ b : Fin 40, ∀ i : Fin 4, covered 4 Q4 (2^b.val*d.val+15120-3*i.val) →
      (2^b.val*d.val+15120-3*i.val)%80 ≠ 45 := by
  decide +kernel

lemma test3 : ∀ d : Fin 73, d.val ∣ 72 → ¬ 3 ∣ d.val →
    ∀ b : Fin 15, ∀ i : Fin 4, covered 4 Q4 (3^b.val*d.val+15120-3*i.val) →
      (3^b.val*d.val+15120-3*i.val)%80 = 45 := by
  decide +kernel

lemma four {m : ℕ} (hs : ∀ j < 4, m+3*j ∈ Nat.smoothNumbers 11) : m ≤ 120 := by
  by_contra! h
  have tab : ∀ r : Fin 11, r.val.Prime → r.val ^ (Nat.factorization 72 r.val + 1) ∈ Q4 := by
    decide +kernel
  have sep : ∀ q ∈ Q4, ∀ i j : Fin 4, q ∣ 3*i.val - 3*j.val → i.val ≤ j.val := by
    decide +kernel
  obtain ⟨d,hd,nd,b,i,c,e⟩ := sieve (M:=15120) (a:=4) (t:=36) (by decide : 0 < 72)
    tab hs Nat.prime_two (by decide +kernel) sep (by omega) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have no := test2 d hd nd b i c
  obtain ⟨f,hf,nf,g,j,u,v⟩ := sieve (M:=15120) (a:=3) (t:=12) (by decide : 0 < 72)
    tab hs Nat.prime_three (by decide +kernel) sep (by omega) (by decide) (by decide)
    (by decide) (by decide +kernel)
  exact no (Eq.trans ((e.symm.trans v).of_dvd (by decide : 80 ∣ 15120)) (test3 f hf nf g j u))

lemma six {m : ℕ} (hs : ∀ j < 6, m+3*j ∈ Nat.smoothNumbers 17) : m ≤ 350 := by
  by_contra! h
  have tab : ∀ r : Fin 17, r.val.Prime → r.val ^ (Nat.factorization 180 r.val + 1) ∈ Q6 := by
    decide +kernel
  have sep : ∀ q ∈ Q6, ∀ i j : Fin 6, q ∣ 3*i.val - 3*j.val → i.val ≤ j.val := by
    decide +kernel
  obtain ⟨d,hd,nd,b,i,c,_⟩ := sieve (M:=5405400) (a:=3) (t:=60) (by decide : 0 < 180)
    tab hs Nat.prime_three (by decide +kernel) sep (by omega) (by decide) (by decide)
    (by decide) (by decide +kernel)
  exact test6 d hd nd b i c

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a325480_R1_H2_R1.H2 := by
  intro i m hi _ hs
  rcases hi with rfl | rfl
  · apply OMA.AuxStep.four
    intro j hj
    exact (hs (3*j) (by omega)).mpr (by omega)
  · apply OMA.AuxStep.six
    intro j hj
    exact (hs (3*j) (by omega)).mpr (by omega)
