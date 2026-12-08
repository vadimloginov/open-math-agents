import OMAStatements.S_mo_225732
import Mathlib

-- Problem: mo-225732
-- Upstream: https://mathoverflow.net/questions/225732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux225732
open OMA.S_mo_225732

variable {P : Type}

lemma single_mem [PartialOrder P] [Fintype P] [DecidableEq P] (q : P) :
    (Pi.single q (1:ℝ) : P → ℝ) ∈ chainPolytope P := by
  refine ⟨fun p => ?_, fun c _ => ?_⟩
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · rw [Finset.sum_pi_single']; split_ifs <;> norm_num

lemma zero_mem [PartialOrder P] [Fintype P] : (0 : P → ℝ) ∈ chainPolytope P :=
  ⟨fun _ => le_rfl, fun c _ => by simp⟩

lemma pair_mem [PartialOrder P] [Fintype P] [DecidableEq P] {p q : P} (h : ¬ (p ≤ q ∨ q ≤ p)) :
    (Pi.single p (1:ℝ) + Pi.single q 1 : P → ℝ) ∈ chainPolytope P := by
  have hpq : p ≠ q := by rintro rfl; exact h (Or.inl le_rfl)
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
    by_cases hp : p ∈ c <;> by_cases hq : q ∈ c <;> simp [hp, hq]
    exact absurd (hc (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq) h

lemma maxChain_nonempty [PartialOrder P] [Nonempty P] {c : Finset P}
    (hc : IsMaxChain (· ≤ ·) (c : Set P)) : c.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl
  obtain ⟨x⟩ := ‹Nonempty P›
  have := hc.2 (IsChain.singleton (r := (· ≤ ·)) (a := x)) (by simp)
  simp at this

lemma exists_incomp [PartialOrder P] {c : Finset P} (hc : IsMaxChain (· ≤ ·) (c : Set P)) {q : P}
    (hq : q ∉ c) : ∃ p ∈ c, ¬ (p ≤ q ∨ q ≤ p) := by
  by_contra h
  push Not at h
  have hch : IsChain (· ≤ ·) (insert q (c : Set P)) :=
    hc.1.insert (fun b hb _ => (h b hb).symm)
  have h2 := hc.2 hch (Set.subset_insert _ _)
  apply hq
  have : q ∈ (c : Set P) := by rw [h2]; exact Set.mem_insert _ _
  exact this

lemma exists_mem_not_mem [PartialOrder P] {c c' : Finset P} (hc : IsMaxChain (· ≤ ·) (c : Set P))
    (hc' : IsChain (· ≤ ·) (c' : Set P)) (hne : c ≠ c') : ∃ p ∈ c, p ∉ c' := by
  by_contra h
  push Not at h
  exact hne (Finset.coe_inj.1 (hc.2 hc' (fun x hx => h x hx)))

lemma finrank_le_of_functional [Fintype P] (S : Set (P → ℝ)) (f : (P → ℝ) →ₗ[ℝ] ℝ) (v : P → ℝ)
    (hv : f v ≠ 0) (k : ℝ) (hS : ∀ a ∈ S, f a = k) :
    Module.finrank ℝ (affineSpan ℝ S).direction ≤ Fintype.card P - 1 := by
  rw [direction_affineSpan]
  have h1 : vectorSpan ℝ S ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    simp [hS a ha, hS b hb]
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 : 0 < Module.finrank ℝ (LinearMap.range f) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨f v, v, rfl⟩, fun h0 => hv (congrArg Subtype.val h0)⟩
  have h4 := Submodule.finrank_mono h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

lemma le_finrank_of_sup [Fintype P] [DecidableEq P] (W : Submodule ℝ (P → ℝ)) (v : P → ℝ)
    (h : ∀ q, (Pi.single q (1:ℝ) : P → ℝ) ∈ W ⊔ Submodule.span ℝ {v}) :
    Fintype.card P - 1 ≤ Module.finrank ℝ W := by
  have htop : W ⊔ Submodule.span ℝ {v} = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ P).span_eq, Submodule.span_le]
    rintro x ⟨q, rfl⟩
    convert h q
    simp
  have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span ℝ {v})
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℝ (Submodule.span ℝ {v}) ≤ 1 :=
    (finrank_span_le_card ({v} : Set (P → ℝ))).trans (by simp)
  omega

lemma part1 [PartialOrder P] [Fintype P] : chainPolytope P = {g | (∀ p, 0 ≤ g p) ∧
    ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ p ∈ c, g p ≤ 1} := by
  classical
  ext g
  refine ⟨fun ⟨h0, h1⟩ => ⟨h0, fun c hc => h1 c hc.1⟩, fun ⟨h0, h1⟩ => ⟨h0, fun c hc => ?_⟩⟩
  obtain ⟨M, hM, hcM⟩ := hc.exists_maxChain
  have hM' : ((M.toFinset : Finset P) : Set P) = M := Set.coe_toFinset M
  have := h1 M.toFinset (by rw [hM']; exact hM)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => h0 i)) this
  intro x hx; simpa using hcM hx

lemma part2 [PartialOrder P] [Fintype P] (p : P) : Module.finrank ℝ
    (affineSpan ℝ {g | g ∈ chainPolytope P ∧ g p = 0}).direction = Fintype.card P - 1 := by
  classical
  apply le_antisymm
  · exact finrank_le_of_functional _ (LinearMap.proj p : (P → ℝ) →ₗ[ℝ] ℝ) (Pi.single p 1)
      (by simp) 0 (fun a ha => ha.2)
  · apply le_finrank_of_sup _ (Pi.single p 1)
    intro q
    by_cases hq : q = p
    · subst hq; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · apply Submodule.mem_sup_left
      rw [direction_affineSpan]
      have := vsub_mem_vectorSpan ℝ
        (show Pi.single q (1:ℝ) ∈ {g | g ∈ chainPolytope P ∧ g p = 0} from
          ⟨single_mem q, by simp [Ne.symm hq]⟩)
        (show (0 : P → ℝ) ∈ {g | g ∈ chainPolytope P ∧ g p = 0} from ⟨zero_mem, rfl⟩)
      simpa using this

lemma part3 [PartialOrder P] [Fintype P] [Nonempty P] (c : Finset P) (hc : IsMaxChain (· ≤ ·) (c : Set P)) :
    Module.finrank ℝ
      (affineSpan ℝ {g | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1}).direction
        = Fintype.card P - 1 := by
  classical
  set S := {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1} with hS
  let f : (P → ℝ) →ₗ[ℝ] ℝ := ∑ p ∈ c, LinearMap.proj p
  have hf : ∀ g, f g = ∑ p ∈ c, g p := fun g => by simp [f]
  obtain ⟨p₀, hp₀⟩ := maxChain_nonempty hc
  have hsingle : ∀ p ∈ c, Pi.single p (1:ℝ) ∈ S := fun p hp =>
    ⟨single_mem p, by simp [hp]⟩
  apply le_antisymm
  · exact finrank_le_of_functional S f (Pi.single p₀ 1) (by rw [hf]; simp [hp₀]) 1
      (fun a ha => by rw [hf]; exact ha.2)
  · apply le_finrank_of_sup _ (Pi.single p₀ 1)
    rw [direction_affineSpan]
    intro q
    by_cases hq : q ∈ c
    · have h1 := vsub_mem_vectorSpan ℝ (hsingle q hq) (hsingle p₀ hp₀)
      rw [vsub_eq_sub] at h1
      have : (Pi.single q (1:ℝ) : P → ℝ) =
          (Pi.single q 1 - Pi.single p₀ 1 : P → ℝ) + Pi.single p₀ 1 := by abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    · obtain ⟨p, hp, hpq⟩ := exists_incomp hc hq
      have hpair : Pi.single p (1:ℝ) + Pi.single q 1 ∈ S :=
        ⟨pair_mem hpq, by simp [Finset.sum_add_distrib, hp, hq]⟩
      have h1 := vsub_mem_vectorSpan ℝ hpair (hsingle p hp)
      apply Submodule.mem_sup_left
      simpa using h1

lemma part4 [PartialOrder P] (p : P) : ∃ g : P → ℝ, (∀ q, q ≠ p → 0 ≤ g q) ∧
    (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ q ∈ c, g q ≤ 1) ∧ g p < 0 := by
  classical
  refine ⟨-Pi.single p 1, fun q hq => by simp [hq], fun c _ => ?_, by simp⟩
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, Finset.sum_pi_single']
  split_ifs <;> norm_num

lemma part5 [PartialOrder P] [Fintype P] [Nonempty P] (c : Finset P) (hc : IsMaxChain (· ≤ ·) (c : Set P)) :
    ∃ g : P → ℝ, (∀ q, 0 ≤ g q) ∧
      (∀ c' : Finset P, IsMaxChain (· ≤ ·) (c' : Set P) → c' ≠ c → ∑ q ∈ c', g q ≤ 1) ∧
      1 < ∑ q ∈ c, g q := by
  classical
  have hn : 0 < c.card := (maxChain_nonempty hc).card_pos
  have hn' : (1:ℝ) ≤ c.card := by exact_mod_cast hn
  set t : ℝ := 1 / ((c.card : ℝ) - 1/2) with ht
  have htpos : 0 < t := by rw [ht]; apply div_pos one_pos; linarith
  refine ⟨fun q => if q ∈ c then t else 0, fun q => by dsimp only; split_ifs <;> linarith,
    fun c' hc' hne => ?_, ?_⟩
  · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨p, hp, hpc'⟩ := exists_mem_not_mem hc hc'.1 (Ne.symm hne)
    have hlt : (c' ∩ c).card < c.card := Finset.card_lt_card
      ⟨Finset.inter_subset_right, fun h => hpc' (Finset.mem_inter.1 (h hp)).1⟩
    have hle : ((c' ∩ c).card : ℝ) ≤ c.card - 1 := by
      have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hlt)
      push_cast at this; linarith
    calc ((c' ∩ c).card : ℝ) * t ≤ (c.card - 1) * t := mul_le_mul_of_nonneg_right hle htpos.le
      _ ≤ 1 := by rw [ht, mul_one_div, div_le_one (by linarith)]; linarith
  · rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, ht, mul_one_div,
      one_lt_div (by linarith)]
    linarith

lemma part6 [PartialOrder P] [Fintype P] [Nonempty P] : Function.Injective (Sum.elim
        (fun p : P => {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0})
        (fun c : {c : Finset P // IsMaxChain (· ≤ ·) (c : Set P)} =>
          {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1})) := by
  classical
  rintro (p | ⟨c, hc⟩) (q | ⟨c', hc'⟩) h
  · simp only [Sum.elim_inl] at h
    by_contra hpq
    have hpq' : p ≠ q := fun e => hpq (congrArg _ e)
    have hmem : Pi.single q (1:ℝ) ∈ {g | g ∈ chainPolytope P ∧ g p = 0} :=
      ⟨single_mem q, by simp [hpq']⟩
    rw [h] at hmem
    simpa using hmem.2
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    have hmem : (0 : P → ℝ) ∈ {g | g ∈ chainPolytope P ∧ g p = 0} := ⟨zero_mem, rfl⟩
    rw [h] at hmem
    simpa using hmem.2
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    have hmem : (0 : P → ℝ) ∈ {g | g ∈ chainPolytope P ∧ g q = 0} := ⟨zero_mem, rfl⟩
    rw [← h] at hmem
    simpa using hmem.2
  · simp only [Sum.elim_inr] at h
    by_contra hne
    have hne' : c ≠ c' := fun e => hne (by subst e; rfl)
    obtain ⟨p, hp, hpc'⟩ := exists_mem_not_mem hc hc'.1 hne'
    have hmem : Pi.single p (1:ℝ) ∈ {g | g ∈ chainPolytope P ∧ ∑ x ∈ c, g x = 1} :=
      ⟨single_mem p, by simp [hp]⟩
    rw [h] at hmem
    simp [hpc'] at hmem

end OMA.Aux225732

theorem OMA.solution : type_of% @OMA.S_mo_225732.main := by
  intro P _ _ _
  exact ⟨OMA.Aux225732.part1, OMA.Aux225732.part2, OMA.Aux225732.part3,
    OMA.Aux225732.part4, OMA.Aux225732.part5, OMA.Aux225732.part6⟩
