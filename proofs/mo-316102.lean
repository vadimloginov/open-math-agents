import OMAStatements.S_mo_316102
import Mathlib

-- Problem: mo-316102
-- Upstream: https://mathoverflow.net/questions/316102
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux316102
open OMA.S_mo_316102

lemma act_e {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (a : Fin m ⊕ Fin n) :
    act w (e a) = e (Equiv.sumCongr w.1 w.2 a) := by
  funext x
  simp only [act, e, Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

lemma act_sub {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (u v : Wt m n) :
    act w (u - v) = act w u - act w v := rfl

lemma e_sub_inj {m n : ℕ} {a b c d : Fin m ⊕ Fin n} (hab : a ≠ b)
    (h : (e a - e b : Wt m n) = e c - e d) : a = c ∧ b = d := by
  have h1 := congrFun h a
  have h2 := congrFun h b
  simp only [e, Pi.sub_apply, Pi.single_apply] at h1 h2
  have hba : ¬ b = a := fun h => hab h.symm
  simp only [if_true, if_neg hab, if_neg hba] at h1 h2
  by_cases hc : a = c
  · by_cases hd : b = d
    · exact ⟨hc, hd⟩
    · rw [if_neg hd] at h2
      split_ifs at h2 <;> omega
  · rw [if_neg hc] at h1
    split_ifs at h1 <;> omega

lemma key {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (H : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (a b : Fin m ⊕ Fin n)
    (hab : a.isLeft ≠ b.isLeft) (h : r a < r b) :
    r (Equiv.sumCongr w.1 w.2 a) < r (Equiv.sumCongr w.1 w.2 b) := by
  rcases a with i | j <;> rcases b with i' | j' <;> simp at hab
  · rcases H with H | H
    · exact H _ _
    · exact absurd h (lt_asymm (H i j'))
  · rcases H with H | H
    · exact absurd h (lt_asymm (H i' j))
    · exact H _ _

lemma isLeft_sumCongr {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n))
    (a : Fin m ⊕ Fin n) : (Equiv.sumCongr w.1 w.2 a).isLeft = a.isLeft := by
  cases a <;> rfl

lemma key_iff {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (H : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (a b : Fin m ⊕ Fin n)
    (hab : a.isLeft ≠ b.isLeft) :
    r (Equiv.sumCongr w.1 w.2 a) < r (Equiv.sumCongr w.1 w.2 b) ↔ r a < r b := by
  refine ⟨fun h => ?_, key r H w a b hab⟩
  have := key r H (w.1.symm, w.2.symm) _ _
    (by rw [isLeft_sumCongr, isLeft_sumCongr]; exact hab) h
  simpa using this

lemma back1 {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (H : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : act w '' oddPos r = oddPos r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, ⟨a, b, hlt, hab, rfl⟩, rfl⟩
    refine ⟨Equiv.sumCongr w.1 w.2 a, Equiv.sumCongr w.1 w.2 b, key r H w a b hab hlt, ?_, ?_⟩
    · rw [isLeft_sumCongr, isLeft_sumCongr]; exact hab
    · rw [act_sub, act_e, act_e]
  · rintro _ ⟨a, b, hlt, hab, rfl⟩
    refine ⟨e (Equiv.sumCongr w.1.symm w.2.symm a) - e (Equiv.sumCongr w.1.symm w.2.symm b),
      ⟨_, _, key r H (w.1.symm, w.2.symm) a b hab hlt, ?_, rfl⟩, ?_⟩
    · have h1 := isLeft_sumCongr (w.1.symm, w.2.symm) a
      have h2 := isLeft_sumCongr (w.1.symm, w.2.symm) b
      simp only at h1 h2
      rw [h1, h2]; exact hab
    · rw [act_sub, act_e, act_e]; simp

lemma back2 {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (H : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : act w (oddSum r) = oddSum r := by
  have hact : ∀ v : Wt m n, act w v = LinearMap.funLeft ℤ ℤ (Equiv.sumCongr w.1 w.2).symm v :=
    fun v => rfl
  have hstep : act w (oddSum r) = ∑ a, ∑ b, if r a < r b ∧ a.isLeft ≠ b.isLeft
      then (e (Equiv.sumCongr w.1 w.2 a) - e (Equiv.sumCongr w.1 w.2 b) : Wt m n) else 0 := by
    rw [hact, oddSum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [← hact, act_sub, act_e, act_e]
    · simp
  have hre : ∀ F : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Wt m n,
      ∑ a, ∑ b, F (Equiv.sumCongr w.1 w.2 a) (Equiv.sumCongr w.1 w.2 b) = ∑ a, ∑ b, F a b := by
    intro F
    rw [← Equiv.sum_comp (Equiv.sumCongr w.1 w.2) (fun a => ∑ b, F a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.sum_comp (Equiv.sumCongr w.1 w.2) (fun b => F (Equiv.sumCongr w.1 w.2 a) b)
  rw [hstep, oddSum,
    ← hre (fun a b => if r a < r b ∧ a.isLeft ≠ b.isLeft then (e a - e b : Wt m n) else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [isLeft_sumCongr]
  by_cases hab : a.isLeft ≠ b.isLeft
  · simp only [key_iff r H w a b hab]
  · simp [hab]

lemma oddSum_apply {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (x : Fin m ⊕ Fin n) :
    oddSum r x = (∑ b, if r x < r b ∧ x.isLeft ≠ b.isLeft then (1 : ℤ) else 0)
      - ∑ a, if r a < r x ∧ a.isLeft ≠ x.isLeft then (1 : ℤ) else 0 := by
  have hk : ∀ a b, (if r a < r b ∧ a.isLeft ≠ b.isLeft then (e a - e b : Wt m n) else 0) x
      = (if x = a then (if r x < r b ∧ x.isLeft ≠ b.isLeft then (1 : ℤ) else 0) else 0)
        - (if x = b then (if r a < r x ∧ a.isLeft ≠ x.isLeft then (1 : ℤ) else 0) else 0) := by
    intro a b
    by_cases hc : r a < r b ∧ a.isLeft ≠ b.isLeft
    · rw [if_pos hc]
      simp only [e, Pi.sub_apply, Pi.single_apply]
      by_cases h1 : x = a
      · subst h1
        by_cases h2 : x = b
        · subst h2; simp
        · simp [h2, hc]
      · by_cases h2 : x = b
        · subst h2; simp [h1, hc]
        · simp [h1, h2]
    · rw [if_neg hc]
      by_cases h1 : x = a
      · subst h1
        by_cases h2 : x = b
        · subst h2; simp
        · simp [h2, hc]
      · by_cases h2 : x = b
        · subst h2; simp [h1, hc]
        · simp [h1, h2]
  unfold oddSum
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, hk, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp
  · simp

lemma oddSum_inl {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (i : Fin m) :
    oddSum r (Sum.inl i) = ((Finset.univ.filter fun j => r (Sum.inl i) < r (Sum.inr j)).card : ℤ)
      - ((Finset.univ.filter fun j => r (Sum.inr j) < r (Sum.inl i)).card : ℤ) := by
  rw [oddSum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

lemma oddSum_inr {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (j : Fin n) :
    oddSum r (Sum.inr j) = ((Finset.univ.filter fun i => r (Sum.inr j) < r (Sum.inl i)).card : ℤ)
      - ((Finset.univ.filter fun i => r (Sum.inl i) < r (Sum.inr j)).card : ℤ) := by
  rw [oddSum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

lemma core {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r)
    (P1 : ∀ i0 i1 j1, (∀ x, r (Sum.inl i0) ≤ r x) → r (Sum.inr j1) < r (Sum.inl i1) → False)
    (P2 : ∀ j0 j2 i2, (∀ x, r (Sum.inr j0) ≤ r x) → r (Sum.inl i2) < r (Sum.inr j2) → False) :
    (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)) := by
  by_contra hcon
  simp only [not_or, not_forall, not_lt] at hcon
  obtain ⟨⟨i1, j1, h1⟩, ⟨i2, j2, h2⟩⟩ := hcon
  have h1' : r (Sum.inr j1) < r (Sum.inl i1) :=
    lt_of_le_of_ne h1 (fun h => by cases hr h)
  have h2' : r (Sum.inl i2) < r (Sum.inr j2) :=
    lt_of_le_of_ne h2 (fun h => by cases hr h)
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl i1⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_min r
  rcases x0 with i0 | j0
  · exact P1 i0 i1 j1 hx0 h1'
  · exact P2 j0 j2 i2 hx0 h2'

lemma fwd1 {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r)
    (inv : ∀ w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), act w '' oddPos r = oddPos r) :
    (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)) := by
  apply core r hr
  · intro i0 i1 j1 hmin h
    have hlt : r (Sum.inl i0) < r (Sum.inr j1) :=
      lt_of_le_of_ne (hmin _) (fun h => by cases hr h)
    have hmem : (e (Sum.inl i0) - e (Sum.inr j1) : Wt m n) ∈ oddPos r :=
      ⟨_, _, hlt, by simp, rfl⟩
    have h2 : act (Equiv.swap i0 i1, 1) (e (Sum.inl i0) - e (Sum.inr j1) : Wt m n) ∈ oddPos r := by
      rw [← inv (Equiv.swap i0 i1, 1)]
      exact ⟨_, hmem, rfl⟩
    rw [act_sub, act_e, act_e] at h2
    obtain ⟨a, b, hab, -, heq⟩ := h2
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.swap_apply_left,
      Equiv.Perm.coe_one, id_eq] at heq
    obtain ⟨rfl, rfl⟩ := e_sub_inj (by simp) heq
    exact absurd hab (lt_asymm h)
  · intro j0 j2 i2 hmin h
    have hlt : r (Sum.inr j0) < r (Sum.inl i2) :=
      lt_of_le_of_ne (hmin _) (fun h => by cases hr h)
    have hmem : (e (Sum.inr j0) - e (Sum.inl i2) : Wt m n) ∈ oddPos r :=
      ⟨_, _, hlt, by simp, rfl⟩
    have h2 : act (1, Equiv.swap j0 j2) (e (Sum.inr j0) - e (Sum.inl i2) : Wt m n) ∈ oddPos r := by
      rw [← inv (1, Equiv.swap j0 j2)]
      exact ⟨_, hmem, rfl⟩
    rw [act_sub, act_e, act_e] at h2
    obtain ⟨a, b, hab, -, heq⟩ := h2
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.swap_apply_left,
      Equiv.Perm.coe_one, id_eq] at heq
    obtain ⟨rfl, rfl⟩ := e_sub_inj (by simp) heq
    exact absurd hab (lt_asymm h)

lemma fwd2 {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r)
    (inv : ∀ w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), act w (oddSum r) = oddSum r) :
    (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)) := by
  apply core r hr
  · intro i0 i1 j1 hmin h
    have hlt : ∀ j, r (Sum.inl i0) < r (Sum.inr j) := fun j =>
      lt_of_le_of_ne (hmin _) (fun h => by cases hr h)
    have hnlt : ∀ j, ¬ r (Sum.inr j) < r (Sum.inl i0) := fun j => not_lt.2 (hmin _)
    have h2 := congrFun (inv (Equiv.swap i0 i1, 1)) (Sum.inl i0)
    simp only [act, Function.comp_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_swap, Equiv.swap_apply_left] at h2
    rw [oddSum_inl, oddSum_inl] at h2
    simp only [hlt, hnlt, Finset.filter_true, Finset.filter_false, Finset.card_univ,
      Fintype.card_fin, Finset.card_empty] at h2
    have hA : (Finset.univ.filter fun j => r (Sum.inl i1) < r (Sum.inr j)).card ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
    have hB : 0 < (Finset.univ.filter fun j => r (Sum.inr j) < r (Sum.inl i1)).card :=
      Finset.card_pos.2 ⟨j1, by simp [h]⟩
    omega
  · intro j0 j2 i2 hmin h
    have hlt : ∀ i, r (Sum.inr j0) < r (Sum.inl i) := fun i =>
      lt_of_le_of_ne (hmin _) (fun h => by cases hr h)
    have hnlt : ∀ i, ¬ r (Sum.inl i) < r (Sum.inr j0) := fun i => not_lt.2 (hmin _)
    have h2 := congrFun (inv (1, Equiv.swap j0 j2)) (Sum.inr j0)
    simp only [act, Function.comp_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_swap, Equiv.swap_apply_left] at h2
    rw [oddSum_inr, oddSum_inr] at h2
    simp only [hlt, hnlt, Finset.filter_true, Finset.filter_false, Finset.card_univ,
      Fintype.card_fin, Finset.card_empty] at h2
    have hA : (Finset.univ.filter fun i => r (Sum.inr j2) < r (Sum.inl i)).card ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
    have hB : 0 < (Finset.univ.filter fun i => r (Sum.inl i) < r (Sum.inr j2)).card :=
      Finset.card_pos.2 ⟨i2, by simp [h]⟩
    omega

end OMA.Aux316102

theorem OMA.solution : type_of% @OMA.S_mo_316102.main := by
  intro m n r hr
  exact ⟨⟨OMA.Aux316102.fwd1 r hr, fun H w => OMA.Aux316102.back1 r H w⟩,
    ⟨OMA.Aux316102.fwd2 r hr, fun H w => OMA.Aux316102.back2 r H w⟩⟩
