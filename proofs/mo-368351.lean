import OMAStatements.S_mo_368351
import Mathlib

-- Problem: mo-368351
-- Upstream: https://mathoverflow.net/questions/368351
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_368351
open OMA.S_mo_368351

theorem mk_eq_zero {A : Type} [CommRing A] (FA : DescFiltration A) (n : ℕ)
    (x : (FA.F n).toAddSubgroup) :
    (QuotientAddGroup.mk x : grPiece FA n) = 0 ↔ x.1 ∈ FA.F (n + 1) := by
  rw [QuotientAddGroup.eq_zero_iff]; rfl

theorem grMap_mk {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B) (f : A →+* B)
    (hf : IsFilteredHom FA FB f) (n : ℕ) (x : (FA.F n).toAddSubgroup) :
    grMap FA FB f hf n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨f x.1, hf n x.1 x.2⟩ := rfl

theorem g_inj {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B) (f : A →+* B)
    (hf : IsFilteredHom FA FB f) (n : ℕ) :
    Function.Injective (grMap FA FB f hf n) ↔
      ∀ x, x ∈ FA.F n → f x ∈ FB.F (n + 1) → x ∈ FA.F (n + 1) := by
  constructor
  · intro hinj x hx hfx
    have h0 : grMap FA FB f hf n (QuotientAddGroup.mk ⟨x, hx⟩) = 0 := by
      rw [grMap_mk, mk_eq_zero]; exact hfx
    have := hinj (h0.trans (map_zero _).symm)
    exact (mk_eq_zero FA n ⟨x, hx⟩).1 this
  · intro h
    rw [injective_iff_map_eq_zero]
    intro q
    refine QuotientAddGroup.induction_on q ?_
    intro x hq
    rw [grMap_mk, mk_eq_zero] at hq
    rw [mk_eq_zero]
    exact h x.1 x.2 hq

theorem g_surj {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B) (f : A →+* B)
    (hf : IsFilteredHom FA FB f) (n : ℕ) :
    Function.Surjective (grMap FA FB f hf n) ↔
      ∀ y, y ∈ FB.F n → ∃ x, x ∈ FA.F n ∧ y - f x ∈ FB.F (n + 1) := by
  constructor
  · intro hs y hy
    obtain ⟨q, hq⟩ := hs (QuotientAddGroup.mk ⟨y, hy⟩)
    revert hq
    refine QuotientAddGroup.induction_on q ?_
    intro x hq
    rw [grMap_mk] at hq
    refine ⟨x.1, x.2, ?_⟩
    have h0 : (QuotientAddGroup.mk ((⟨y, hy⟩ : (FB.F n).toAddSubgroup) - ⟨f x.1, hf n x.1 x.2⟩) :
        grPiece FB n) = 0 := by
      rw [QuotientAddGroup.mk_sub, hq, sub_self]
    exact (mk_eq_zero FB n _).1 h0
  · intro h q
    refine QuotientAddGroup.induction_on q ?_
    intro y
    obtain ⟨x, hx, hxy⟩ := h y.1 y.2
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, ?_⟩
    rw [grMap_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, mk_eq_zero]
    show f x - y.1 ∈ FB.F (n + 1)
    have e : f x - y.1 = -(y.1 - f x) := by ring
    rw [e]; exact neg_mem hxy

theorem dep_choice {α : Type} (P : ℕ → α → Prop) (Q : ℕ → α → α → Prop) (a0 : α) (h0 : P 0 a0)
    (step : ∀ n u, P n u → ∃ u', P (n + 1) u' ∧ Q n u u') :
    ∃ u : ℕ → α, ∀ n, P n (u n) ∧ Q n (u n) (u (n + 1)) := by
  choose g hg using step
  let s : ∀ n, {u // P n u} := fun n =>
    Nat.rec (motive := fun n => {u // P n u}) ⟨a0, h0⟩
      (fun n p => ⟨g n p.1 p.2, (hg n p.1 p.2).1⟩) n
  exact ⟨fun n => (s n).1, fun n => ⟨(s n).2, (hg n (s n).1 (s n).2).2⟩⟩

end OMA.Aux_mo_368351

open OMA.S_mo_368351 OMA.Aux_mo_368351 in
theorem OMA.solution : type_of% @OMA.S_mo_368351.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B _ _ FA FB f hf hstrict hbij n
    refine ⟨(g_inj FA FB f hf n).2 ?_, (g_surj FA FB f hf n).2 ?_⟩
    · intro x hx hfx
      obtain ⟨a', ha', hfa⟩ := hstrict (n + 1) x hfx
      have := hbij.1 hfa
      rw [← this]; exact ha'
    · intro y hy
      obtain ⟨a, rfl⟩ := hbij.2 y
      obtain ⟨a', ha', hfa⟩ := hstrict n a hy
      refine ⟨a', ha', ?_⟩
      rw [hfa, sub_self]; exact zero_mem _
  · intro A B _ _ FA FB f hf hsep hinj
    have key := fun n => (g_inj FA FB f hf n).1 (hinj n)
    have anti : Antitone FB.F := antitone_nat_of_succ_le FB.antitone
    have lift : ∀ (a : A) (n : ℕ), f a ∈ FB.F n → a ∈ FA.F n := by
      intro a n h
      have aux : ∀ k, k ≤ n → a ∈ FA.F k := by
        intro k
        induction k with
        | zero => intro _; rw [FA.top_zero]; trivial
        | succ k ih =>
          intro hk
          exact key k a (ih (by omega)) (anti hk h)
      exact aux n le_rfl
    refine ⟨?_, fun n a h => ⟨a, lift a n h, rfl⟩⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hsep
    intro n
    apply lift
    rw [ha]; exact zero_mem _
  · intro A B _ _ FA FB f hf hcomp hsep hsurj b
    have step : ∀ (n : ℕ) (u : A), b - f u ∈ FB.F n →
        ∃ u', b - f u' ∈ FB.F (n + 1) ∧ u' - u ∈ FA.F n := by
      intro n u hu
      obtain ⟨x, hx, hxy⟩ := (g_surj FA FB f hf n).1 (hsurj n) _ hu
      refine ⟨u + x, ?_, by simpa using hx⟩
      have e : b - f (u + x) = b - f u - f x := by rw [map_add]; ring
      rw [e]; exact hxy
    have h0 : b - f 0 ∈ FB.F 0 := by rw [FB.top_zero]; trivial
    obtain ⟨u, hu⟩ := dep_choice (fun n u => b - f u ∈ FB.F n) (fun n u u' => u' - u ∈ FA.F n)
      0 h0 step
    obtain ⟨a, ha⟩ := hcomp u (fun n => (hu n).2)
    refine ⟨a, ?_⟩
    have h1 : b - f a = 0 := by
      apply hsep
      intro n
      have e : b - f a = (b - f (u n)) - f (a - u n) := by rw [map_sub]; ring
      rw [e]
      exact sub_mem (hu n).1 (hf n _ (ha n))
    exact (sub_eq_zero.1 h1).symm
  · unfold part4_polynomial_power_series_obstruction
    have hfil : IsFilteredHom polyXAdicFiltration powerSeriesXAdicFiltration
        (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) := by
      intro n p hp k hk
      show PowerSeries.coeff k (p : PowerSeries ℤ) = 0
      rw [Polynomial.coeff_coe]; exact hp k hk
    refine ⟨hfil, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact Polynomial.ext fun k => by simpa using hp (k + 1) k (Nat.lt_succ_self k)
    · intro p hp
      exact PowerSeries.ext fun k => by simpa using hp (k + 1) k (Nat.lt_succ_self k)
    · intro n
      refine ⟨(g_inj _ _ _ hfil n).2 ?_, (g_surj _ _ _ hfil n).2 ?_⟩
      · intro p hp hfp k hk
        by_cases h : k < n
        · exact hp k h
        · have hkn : k = n := by omega
          subst hkn
          have := hfp k (Nat.lt_succ_self k)
          have h2 : PowerSeries.coeff k (p : PowerSeries ℤ) = 0 := this
          rwa [Polynomial.coeff_coe] at h2
      · intro φ hφ
        refine ⟨Polynomial.monomial n (PowerSeries.coeff n φ), ?_, ?_⟩
        · intro k hk
          rw [Polynomial.coeff_monomial, if_neg (by omega)]
        · intro k hk
          show PowerSeries.coeff k (φ - ((Polynomial.monomial n (PowerSeries.coeff n φ) :
            Polynomial ℤ) : PowerSeries ℤ)) = 0
          rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_monomial]
          by_cases h : k < n
          · rw [if_neg (by omega), hφ k h, sub_zero]
          · have hkn : n = k := by omega
            rw [if_pos hkn, hkn, sub_self]
    · intro h
      obtain ⟨p, hp⟩ := h (PowerSeries.mk fun _ => 1)
      have h2 : PowerSeries.coeff (p.natDegree + 1) (p : PowerSeries ℤ) =
          PowerSeries.coeff (p.natDegree + 1) (PowerSeries.mk fun _ => (1 : ℤ)) :=
        congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mk,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h2
      exact zero_ne_one h2
