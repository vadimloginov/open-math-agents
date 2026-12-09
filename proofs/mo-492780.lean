import OMAStatements.S_mo_492780
import Mathlib

-- Problem: mo-492780
-- Upstream: https://mathoverflow.net/questions/492780
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux492780

theorem facts {G : Type} [Group G] (a b c : G) (hab : a * b * a = b * a * b)
    (hac : a * c * a = c * a * c) (hbc : b * c * b = c * b * c) (habc : a * b * c = 1) :
    c = b⁻¹ * a⁻¹ ∧ a * b * b * a = b ∧ b * a * a * b = a ∧ a * a * a = b * b * b ∧
      a ^ 6 = 1 := by
  have hc : c = b⁻¹ * a⁻¹ := by
    calc c = (a * b)⁻¹ * (a * b * c) := by group
      _ = b⁻¹ * a⁻¹ := by rw [habc]; group
  subst hc
  have e1 : a * b⁻¹ = b⁻¹ * b⁻¹ * a⁻¹ := by
    calc a * b⁻¹ = a * (b⁻¹ * a⁻¹) * a := by group
      _ = (b⁻¹ * a⁻¹) * a * (b⁻¹ * a⁻¹) := hac
      _ = b⁻¹ * b⁻¹ * a⁻¹ := by group
  have e2 : a⁻¹ * b = b⁻¹ * a⁻¹ * a⁻¹ := by
    calc a⁻¹ * b = b * (b⁻¹ * a⁻¹) * b := by group
      _ = (b⁻¹ * a⁻¹) * b * (b⁻¹ * a⁻¹) := hbc
      _ = b⁻¹ * a⁻¹ * a⁻¹ := by group
  have h2 : a * b * b * a = b := by
    calc a * b * b * a = a * (b * b * (a * b⁻¹)) * b := by group
      _ = a * (b * b * (b⁻¹ * b⁻¹ * a⁻¹)) * b := by rw [e1]
      _ = b := by group
  have h3 : b * a * a * b = a := by
    calc b * a * a * b = b * (b⁻¹ * a⁻¹ * a⁻¹)⁻¹ := by simp [mul_assoc]
      _ = b * (a⁻¹ * b)⁻¹ := by rw [← e2]
      _ = a := by group
  have stepA : a * b * (a * b) * (a * b) = a * a * a := by
    calc a * b * (a * b) * (a * b) = a * (b * a * b) * (a * b) := by group
      _ = a * (a * b * a) * (a * b) := by rw [hab]
      _ = a * a * (b * a * a * b) := by group
      _ = a * a * a := by rw [h3]
  have stepB : b * a * (b * a) * (b * a) = b * b * b := by
    calc b * a * (b * a) * (b * a) = b * (a * b * a) * (b * a) := by group
      _ = b * (b * a * b) * (b * a) := by rw [hab]
      _ = b * b * (a * b * b * a) := by group
      _ = b * b * b := by rw [h2]
  have hconj : a * a * a = a * (b * b * b) * a⁻¹ := by
    calc a * a * a = a * b * (a * b) * (a * b) := stepA.symm
      _ = a * (b * a * (b * a) * (b * a)) * a⁻¹ := by group
      _ = a * (b * b * b) * a⁻¹ := by rw [stepB]
  have hcube : a * a * a = b * b * b := by
    symm
    calc b * b * b = a⁻¹ * (a * (b * b * b) * a⁻¹) * a := by group
      _ = a⁻¹ * (a * a * a) * a := by rw [← hconj]
      _ = a * a * a := by group
  have h2' : a * b⁻¹ * a = b⁻¹ * b⁻¹ := by rw [e1]; group
  have cube1 : (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) = (a * a * a)⁻¹ := by
    rw [← stepA]; group
  have hcj : b⁻¹ * a⁻¹ = (a * b⁻¹ * a) * b * a⁻¹ := by rw [h2']; group
  have cube2 : (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) = a * a * a := by
    calc (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹)
        = ((a * b⁻¹ * a) * b * a⁻¹) * ((a * b⁻¹ * a) * b * a⁻¹) * ((a * b⁻¹ * a) * b * a⁻¹) := by
          rw [← hcj]
      _ = a * b⁻¹ * (a * a * a) * b * a⁻¹ := by group
      _ = a * b⁻¹ * (b * b * b) * b * a⁻¹ := by rw [hcube]
      _ = a * (b * b * b) * a⁻¹ := by group
      _ = a * (a * a * a) * a⁻¹ := by rw [hcube]
      _ = a * a * a := by group
  have hinv : (a * a * a)⁻¹ = a * a * a := cube1.symm.trans cube2
  have h6 : a ^ 6 = 1 := by
    calc a ^ 6 = (a * a * a) * (a * a * a) := by simp [pow_succ, mul_assoc]
      _ = (a * a * a)⁻¹ * (a * a * a) := by rw [hinv]
      _ = 1 := by group
  exact ⟨rfl, h2, h3, hcube, h6⟩

def W {G : Type} [Group G] (a b : G) : Set G :=
  {g | ∃ i : ℕ, g = a ^ i ∨ g = b * a ^ i ∨ g = b * b * a ^ i ∨ g = a * b * a ^ i}

theorem step {G : Type} [Group G] (a s t t' : G) (k i : ℕ) (key : s * t = t' * a ^ k) :
    s * (t * a ^ i) = t' * a ^ (k + i) := by
  rw [← mul_assoc, key, mul_assoc, ← pow_add]

theorem closA {G : Type} [Group G] (a b : G)
    (h2 : a * b * b * a = b) (h3 : b * a * a * b = a) (hcube : a * a * a = b * b * b)
    (h6 : a ^ 6 = 1) : ∀ w ∈ W a b, a * w ∈ W a b := by
  have ainv : a⁻¹ = a ^ 5 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', h6]
  have key3 : a * (b * b) = b * a ^ 5 := by
    calc a * (b * b) = (a * b * b * a) * a⁻¹ := by group
      _ = b * a⁻¹ := by rw [h2]
      _ = b * a ^ 5 := by rw [ainv]
  have key4 : a * (a * b) = b * b * a ^ 4 := by
    calc a * (a * b) = b⁻¹ * (b * a * a * b) := by group
      _ = b⁻¹ * a := by rw [h3]
      _ = b * b * (b * b * b)⁻¹ * a := by group
      _ = b * b * (a * a * a)⁻¹ * a := by rw [hcube]
      _ = b * b * (a ^ 4 * (a ^ 6)⁻¹) := by group
      _ = b * b * a ^ 4 := by rw [h6]; simp
  rintro w ⟨i, rfl | rfl | rfl | rfl⟩
  · exact ⟨i + 1, Or.inl (pow_succ' a i).symm⟩
  · exact ⟨i, Or.inr (Or.inr (Or.inr (mul_assoc a b (a ^ i)).symm))⟩
  · exact ⟨5 + i, Or.inr (Or.inl (step a a (b * b) b 5 i key3))⟩
  · exact ⟨4 + i, Or.inr (Or.inr (Or.inl (step a a (a * b) (b * b) 4 i key4)))⟩

theorem closB {G : Type} [Group G] (a b : G) (hab : a * b * a = b * a * b)
    (hcube : a * a * a = b * b * b) : ∀ w ∈ W a b, b * w ∈ W a b := by
  have key3 : b * (b * b) = a ^ 3 := by
    calc b * (b * b) = b * b * b := by group
      _ = a * a * a := hcube.symm
      _ = a ^ 3 := by simp [pow_succ]
  have key4 : b * (a * b) = a * b * a ^ 1 := by
    rw [pow_one, ← mul_assoc]; exact hab.symm
  rintro w ⟨i, rfl | rfl | rfl | rfl⟩
  · exact ⟨i, Or.inr (Or.inl rfl)⟩
  · exact ⟨i, Or.inr (Or.inr (Or.inl (mul_assoc b b (a ^ i)).symm))⟩
  · refine ⟨3 + i, Or.inl ?_⟩
    rw [← mul_assoc, key3, ← pow_add]
  · exact ⟨1 + i, Or.inr (Or.inr (Or.inr (step a b (a * b) (a * b) 1 i key4)))⟩

def Fgen {H : Type} [Group H] (a b : H) : Fin 4 × Fin 6 → H :=
  fun p => ![1, b, b * b, a * b] p.1 * a ^ (p.2 : ℕ)

theorem map_Fgen {H K : Type} [Group H] [Group K] (f : H →* K) (a b : H) (p : Fin 4 × Fin 6) :
    f (Fgen a b p) = Fgen (f a) (f b) p := by
  obtain ⟨j, i⟩ := p
  fin_cases j <;> simp [Fgen]

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def mA : SL := ⟨!![2, 2; 0, 2], by decide⟩
def mB : SL := ⟨!![2, 0; 1, 2], by decide⟩
def mC : SL := ⟨!![1, 2; 1, 0], by decide⟩

theorem mrel : ∀ i j : Fin 3, ![mA, mB, mC] i * ![mA, mB, mC] j * ![mA, mB, mC] i =
    ![mA, mB, mC] j * ![mA, mB, mC] i * ![mA, mB, mC] j := by
  decide +kernel

theorem mrel1 : mA * mB * mC = 1 := by decide +kernel

theorem minj : Function.Injective (Fgen mA mB) := by decide +kernel

end OMA.Aux492780

open OMA.Aux492780 OMA.S_mo_492780 in
theorem OMA.solution : type_of% @OMA.S_mo_492780.main := by
  have hbr : ∀ i j : Fin 3, (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : G) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
    intro i j
    have h : (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∈ relations :=
      Or.inl ⟨i, j, rfl⟩
    have h1 := PresentedGroup.one_of_mem h
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    simpa [PresentedGroup.of] using h1
  have h1 : (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2 : G) = 1 := by
    have h : (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) ∈ relations := Or.inr rfl
    have h1 := PresentedGroup.one_of_mem h
    simpa [PresentedGroup.of] using h1
  set a : G := PresentedGroup.of 0 with ha
  set b : G := PresentedGroup.of 1 with hb
  set c : G := PresentedGroup.of 2 with hc
  obtain ⟨hceq, h2, h3, hcube, h6⟩ := facts a b c (hbr 0 1) (hbr 0 2) (hbr 1 2) h1
  -- the word
  have key : a⁻¹ * b * a⁻¹ = b * b := by
    calc a⁻¹ * b * a⁻¹ = a⁻¹ * (a * b * b * a) * a⁻¹ := by rw [h2]
      _ = b * b := by group
  refine ⟨?_, ?_⟩
  swap
  · rw [hceq]
    calc b⁻¹ * a⁻¹ * b * b * (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹ * a) = b⁻¹ * (a⁻¹ * b * a⁻¹) * b⁻¹ := by group
      _ = b⁻¹ * (b * b) * b⁻¹ := by rw [key]
      _ = 1 := by group
  -- cardinality
  have hb6 : b ^ 6 = 1 := by
    calc b ^ 6 = (b * b * b) * (b * b * b) := by simp [pow_succ, mul_assoc]
      _ = (a * a * a) * (a * a * a) := by rw [hcube]
      _ = a ^ 6 := by simp [pow_succ, mul_assoc]
      _ = 1 := h6
  have ainv : a⁻¹ = a * a * a * a * a := by
    apply inv_eq_of_mul_eq_one_right
    rw [← h6]; simp [pow_succ, mul_assoc]
  have binv : b⁻¹ = b * b * b * b * b := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hb6]; simp [pow_succ, mul_assoc]
  have PA := closA a b h2 h3 hcube h6
  have PB := closB a b (hbr 0 1) hcube
  have Pmul : ∀ g h : G, (∀ w ∈ W a b, g * w ∈ W a b) → (∀ w ∈ W a b, h * w ∈ W a b) →
      ∀ w ∈ W a b, g * h * w ∈ W a b := by
    intro g h hg hh w hw
    rw [mul_assoc]
    exact hg _ (hh _ hw)
  have PAi : ∀ w ∈ W a b, a⁻¹ * w ∈ W a b := by
    rw [ainv]
    exact Pmul _ _ (Pmul _ _ (Pmul _ _ (Pmul _ _ PA PA) PA) PA) PA
  have PBi : ∀ w ∈ W a b, b⁻¹ * w ∈ W a b := by
    rw [binv]
    exact Pmul _ _ (Pmul _ _ (Pmul _ _ (Pmul _ _ PB PB) PB) PB) PB
  let S : Subgroup G :=
    { carrier := {g | (∀ w ∈ W a b, g * w ∈ W a b) ∧ (∀ w ∈ W a b, g⁻¹ * w ∈ W a b)}
      mul_mem' := by
        intro g h hg hh
        refine ⟨Pmul _ _ hg.1 hh.1, ?_⟩
        rw [mul_inv_rev]
        exact Pmul _ _ hh.2 hg.2
      one_mem' := by
        constructor <;> intro w hw <;> simpa using hw
      inv_mem' := by
        intro g hg
        refine ⟨hg.2, ?_⟩
        rw [inv_inv]
        exact hg.1 }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨PA, PAi⟩
    · exact ⟨PB, PBi⟩
    · change (∀ w ∈ W a b, c * w ∈ W a b) ∧ (∀ w ∈ W a b, c⁻¹ * w ∈ W a b)
      rw [hceq]
      refine ⟨Pmul _ _ PBi PAi, ?_⟩
      have : (b⁻¹ * a⁻¹)⁻¹ = a * b := by group
      rw [this]
      exact Pmul _ _ PA PB
  have hall : ∀ g : G, g ∈ W a b := by
    intro g
    have hg : g ∈ S := by rw [hS]; trivial
    have := hg.1 1 ⟨0, Or.inl (pow_zero a).symm⟩
    simpa using this
  have hsurj : Function.Surjective (Fgen a b) := by
    intro g
    obtain ⟨i, h | h | h | h⟩ := hall g
    · exact ⟨(0, ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩), by
        rw [h, pow_eq_pow_mod i h6]; simp [Fgen]⟩
    · exact ⟨(1, ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩), by
        rw [h, pow_eq_pow_mod i h6]; simp [Fgen]⟩
    · exact ⟨(2, ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩), by
        rw [h, pow_eq_pow_mod i h6]; simp [Fgen]⟩
    · exact ⟨(3, ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩), by
        rw [h, pow_eq_pow_mod i h6]; simp [Fgen]⟩
  have hrel : ∀ r ∈ relations, FreeGroup.lift ![mA, mB, mC] r = 1 := by
    rintro r (⟨i, j, rfl⟩ | rfl)
    · rw [map_mul, map_inv, mul_inv_eq_one]
      simpa using mrel i j
    · simpa using mrel1
  let ψ : G →* SL := PresentedGroup.toGroup hrel
  have hinj : Function.Injective (Fgen a b) := by
    intro p q hpq
    apply minj
    have h := congrArg ψ hpq
    rw [map_Fgen, map_Fgen] at h
    have e0 : ψ a = mA := PresentedGroup.toGroup.of hrel
    have e1 : ψ b = mB := PresentedGroup.toGroup.of hrel
    rw [e0, e1] at h
    exact h
  have hcard := Nat.card_congr (Equiv.ofBijective (Fgen a b) ⟨hinj, hsurj⟩)
  rw [← hcard]
  simp
