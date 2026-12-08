import OMAStatements.S_mo_389701
import Mathlib

-- Problem: mo-389701
-- Upstream: https://mathoverflow.net/questions/389701
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux389701
open Finset

noncomputable def graphEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ Finset {e : Sym2 V // ¬ e.IsDiag} := by
  classical
  exact
  { toFun := fun G => univ.filter (fun e => e.1 ∈ G.edgeSet)
    invFun := fun s => SimpleGraph.fromEdgeSet
      ((s.map (Function.Embedding.subtype _) : Finset (Sym2 V)) : Set (Sym2 V))
    left_inv := by
      intro G
      ext a b
      simp only [SimpleGraph.fromEdgeSet_adj, coe_map, Function.Embedding.subtype_apply,
        Set.mem_image, mem_coe, mem_filter, mem_univ, true_and, Subtype.exists,
        exists_and_right, exists_eq_right, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨_, h⟩, _⟩; exact h
      · intro h; exact ⟨⟨by simpa using h.ne, h⟩, h.ne⟩
    right_inv := by
      intro s
      ext ⟨e, he⟩
      simp [SimpleGraph.edgeSet_fromEdgeSet, he] }

lemma card_graphs (n : ℕ) : Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
  rw [Fintype.card_congr (graphEquiv (Fin n)), Fintype.card_finset,
    Sym2.card_subtype_not_diag, Fintype.card_fin]

def NoCross {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b

lemma mem_of_sub {n : ℕ} {S : Finset (Fin n)} {T : Finset (Fin n × Fin n)}
    (hT : T ⊆ S ×ˢ Sᶜ) {a b : Fin n} (h : (a, b) ∈ T) : a ∈ S ∧ b ∉ S := by
  have := hT h
  simpa using this

open Classical in
lemma card_noCross_mul {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {G : SimpleGraph (Fin n) // NoCross G S} * 2 ^ (S.card * (n - S.card))
      ≤ 2 ^ n.choose 2 := by
  classical
  have hB : Fintype.card {T : Finset (Fin n × Fin n) // T ⊆ S ×ˢ Sᶜ}
      = 2 ^ (S.card * (n - S.card)) := by
    rw [Fintype.card_subtype]
    have : (univ.filter (fun T : Finset (Fin n × Fin n) => T ⊆ S ×ˢ Sᶜ)) = (S ×ˢ Sᶜ).powerset := by
      ext T; simp
    rw [this, card_powerset, card_product, card_compl, Fintype.card_fin]
  rw [← hB, ← Fintype.card_prod, ← card_graphs]
  refine Fintype.card_le_of_injective
    (fun p => p.1.1 ⊔ SimpleGraph.fromRel (fun a b => (a, b) ∈ p.2.1)) ?_
  rintro ⟨⟨G, hG⟩, ⟨T, hT⟩⟩ ⟨⟨G', hG'⟩, ⟨T', hT'⟩⟩ h
  have key : ∀ a b, (G.Adj a b ∨ (a ≠ b ∧ ((a, b) ∈ T ∨ (b, a) ∈ T))) ↔
      (G'.Adj a b ∨ (a ≠ b ∧ ((a, b) ∈ T' ∨ (b, a) ∈ T'))) := by
    intro a b
    have := congrArg (fun H : SimpleGraph (Fin n) => H.Adj a b) h
    simpa [SimpleGraph.fromRel_adj] using this
  have mT := fun {a b} (h : (a, b) ∈ T) => mem_of_sub hT h
  have mT' := fun {a b} (h : (a, b) ∈ T') => mem_of_sub hT' h
  simp only [Prod.mk.injEq, Subtype.mk.injEq]
  constructor
  · ext a b
    have k := key a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have h1 : (a, b) ∉ T := fun h => (mT h).2 hb
      have h2 : (b, a) ∉ T := fun h => (mT h).2 ha
      have h3 : (a, b) ∉ T' := fun h => (mT' h).2 hb
      have h4 : (b, a) ∉ T' := fun h => (mT' h).2 ha
      simpa [h1, h2, h3, h4] using k
    · have := hG a ha b hb
      have := hG' a ha b hb
      tauto
    · have := hG b hb a ha
      have := hG' b hb a ha
      constructor
      · intro h; exact absurd h.symm ‹¬ G.Adj b a›
      · intro h; exact absurd h.symm ‹¬ G'.Adj b a›
    · have h1 : (a, b) ∉ T := fun h => ha (mT h).1
      have h2 : (b, a) ∉ T := fun h => hb (mT h).1
      have h3 : (a, b) ∉ T' := fun h => ha (mT' h).1
      have h4 : (b, a) ∉ T' := fun h => hb (mT' h).1
      simpa [h1, h2, h3, h4] using k
  · ext ⟨a, b⟩
    have k := key a b
    constructor
    · intro h
      obtain ⟨ha, hb⟩ := mT h
      have hab : a ≠ b := fun e => hb (e ▸ ha)
      have := hG' a ha b hb
      have h4 : (b, a) ∉ T' := fun h => hb (mT' h).1
      have := k.1 (Or.inr ⟨hab, Or.inl h⟩)
      tauto
    · intro h
      obtain ⟨ha, hb⟩ := mT' h
      have hab : a ≠ b := fun e => hb (e ▸ ha)
      have := hG a ha b hb
      have h4 : (b, a) ∉ T := fun h => hb (mT h).1
      have := k.2 (Or.inr ⟨hab, Or.inl h⟩)
      tauto

lemma exists_cut {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (h : ¬ G.Connected) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ 2 * S.card ≤ n ∧ NoCross G S := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp : ¬ G.Preconnected := fun hp => h ((SimpleGraph.connected_iff G).2 ⟨hp, hne⟩)
  unfold SimpleGraph.Preconnected at hp
  push Not at hp
  obtain ⟨u, v, huv⟩ := hp
  set C := univ.filter (fun w => G.Reachable u w) with hC
  have hu : u ∈ C := by simp [hC]
  have hv : v ∉ C := by simpa [hC] using huv
  by_cases h2 : 2 * C.card ≤ n
  · refine ⟨C, ⟨u, hu⟩, h2, ?_⟩
    intro a ha b hb hab
    simp only [hC, mem_filter, mem_univ, true_and] at ha hb
    exact hb (ha.trans hab.reachable)
  · refine ⟨Cᶜ, ⟨v, by simpa using hv⟩, ?_, ?_⟩
    · rw [card_compl, Fintype.card_fin]
      have := C.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    · intro a ha b hb hab
      simp only [mem_compl, not_not, hC, mem_filter, mem_univ, true_and] at ha hb
      exact ha (hb.trans hab.symm.reachable)

open Classical in
lemma card_disconnected_le {n : ℕ} (hn : 0 < n) :
    ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) ≤
      2 ^ (n.choose 2) * ((1 + (1/2 : ℝ) ^ (n - n/2)) ^ n - 1) := by
  set x : ℝ := (1/2 : ℝ) ^ (n - n/2) with hx
  have hx0 : 0 ≤ x := by positivity
  set F := univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ 2 * S.card ≤ n) with hF
  have hsub : univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected) ⊆
      F.biUnion (fun S => univ.filter (fun G => NoCross G S)) := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨S, h1, h2, h3⟩ := exists_cut hn G hG
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, hF]
    exact ⟨S, ⟨h1, h2⟩, h3⟩
  have hterm : ∀ S ∈ F, ((univ.filter (fun G : SimpleGraph (Fin n) => NoCross G S)).card : ℝ)
      ≤ 2 ^ (n.choose 2) * x ^ S.card := by
    intro S hS
    simp only [hF, mem_filter, mem_univ, true_and] at hS
    have h := card_noCross_mul S
    rw [Fintype.card_subtype] at h
    have hm : S.card * (n - n/2) ≤ S.card * (n - S.card) :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 : ((univ.filter (fun G : SimpleGraph (Fin n) => NoCross G S)).card : ℝ)
        * 2 ^ (S.card * (n - S.card)) ≤ 2 ^ n.choose 2 := by exact_mod_cast h
    have h' : ((univ.filter (fun G : SimpleGraph (Fin n) => NoCross G S)).card : ℝ)
        * 2 ^ (S.card * (n - n/2)) ≤ 2 ^ n.choose 2 := by
      calc _ ≤ ((univ.filter (fun G : SimpleGraph (Fin n) => NoCross G S)).card : ℝ)
            * 2 ^ (S.card * (n - S.card)) := by
              gcongr
              norm_num
        _ ≤ _ := h0
    rw [hx, ← pow_mul, one_div_pow, mul_one_div, le_div_iff₀ (by positivity), mul_comm (n - n/2)]
    exact h'
  have hF' : F ⊆ univ.erase ∅ := by
    intro S hS
    simp only [hF, mem_filter, mem_univ, true_and] at hS
    simpa using hS.1.ne_empty
  have htot : ∑ S : Finset (Fin n), x ^ S.card = (1 + x) ^ n := by
    have := Fintype.sum_pow_mul_eq_add_pow (Fin n) x 1
    simpa [add_comm] using this
  have hsum : ∑ S ∈ F, x ^ S.card ≤ (1 + x) ^ n - 1 := by
    calc ∑ S ∈ F, x ^ S.card ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, x ^ S.card :=
          sum_le_sum_of_subset_of_nonneg hF' (fun _ _ _ => by positivity)
      _ = (1 + x) ^ n - 1 := by
          rw [← htot, ← add_sum_erase (univ : Finset (Finset (Fin n))) (fun S : Finset (Fin n) => x ^ S.card)
            (mem_univ ∅)]
          simp
  calc ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ)
      ≤ ((F.biUnion (fun S => univ.filter (fun G => NoCross G S))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ S ∈ F, ((univ.filter (fun G : SimpleGraph (Fin n) => NoCross G S)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ S ∈ F, 2 ^ (n.choose 2) * x ^ S.card := sum_le_sum hterm
    _ = 2 ^ (n.choose 2) * ∑ S ∈ F, x ^ S.card := by rw [mul_sum]
    _ ≤ 2 ^ (n.choose 2) * ((1 + x) ^ n - 1) := by gcongr

lemma tendsto_f : Filter.Tendsto (fun n : ℕ => (1 + (1/2 : ℝ) ^ (n - n/2)) ^ n - 1)
    Filter.atTop (nhds 0) := by
  set r : ℝ := 1 / Real.sqrt 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]; norm_num
  have hr2 : r ^ 2 = 1/2 := by
    rw [hr, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hg : Filter.Tendsto (fun n : ℕ => Real.exp (n * r ^ n) - 1) Filter.atTop (nhds 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp
      (tendsto_self_mul_const_pow_of_lt_one hr0 hr1)).sub_const 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg ?_ ?_
  · intro n
    have : (1 : ℝ) ≤ (1 + (1/2 : ℝ) ^ (n - n/2)) ^ n :=
      one_le_pow₀ (by have : (0:ℝ) ≤ (1/2 : ℝ) ^ (n - n/2) := by positivity
                      linarith)
    simp only
    linarith
  · intro n
    simp only
    have hx : (1/2 : ℝ) ^ (n - n/2) ≤ r ^ n := by
      rw [← hr2, ← pow_mul]
      exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have h1 : (1 + (1/2 : ℝ) ^ (n - n/2)) ^ n ≤ Real.exp ((1/2 : ℝ) ^ (n - n/2)) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp ((1/2 : ℝ) ^ (n - n/2))]
    rw [← Real.exp_nat_mul] at h1
    have h2 : Real.exp (n * (1/2 : ℝ) ^ (n - n/2)) ≤ Real.exp (n * r ^ n) := by
      apply Real.exp_le_exp.2
      gcongr
    linarith

end OMA.Aux389701

open Finset OMA.Aux389701 in
theorem OMA.solution : type_of% @OMA.S_mo_389701.main := by
  classical
  have key : ∀ n : ℕ, 0 < n →
      1 - 2 * ((1 + (1/2 : ℝ) ^ (n - n/2)) ^ n - 1) ≤
        (Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} : ℝ) /
          (2 : ℝ) ^ (n.choose 2) ∧
      (Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} : ℝ) /
          (2 : ℝ) ^ (n.choose 2) ≤ 1 := by
    intro n hn
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have htot := card_filter_add_card_filter_not
      (s := (univ : Finset (SimpleGraph (Fin n)))) (fun G => G.Connected ∧ Gᶜ.Connected)
    rw [card_univ, card_graphs] at htot
    have hbad : (univ.filter (fun G : SimpleGraph (Fin n) => ¬ (G.Connected ∧ Gᶜ.Connected))).card
        ≤ 2 * (univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card := by
      have hc : (univ.filter (fun G : SimpleGraph (Fin n) => ¬ Gᶜ.Connected)).card
          = (univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card := by
        refine card_nbij' (fun G => Gᶜ) (fun G => Gᶜ) ?_ ?_ ?_ ?_ <;> intro G hG <;> simp_all
      calc _ ≤ (univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected) ∪
              univ.filter (fun G : SimpleGraph (Fin n) => ¬ Gᶜ.Connected)).card := by
            apply card_le_card
            intro G hG
            simp only [mem_filter, mem_univ, true_and, mem_union] at hG ⊢
            tauto
        _ ≤ _ := card_union_le _ _
        _ = _ := by rw [hc]; ring
    have hD := card_disconnected_le hn
    have hpos : (0 : ℝ) < 2 ^ n.choose 2 := by positivity
    have htotR : ((univ.filter (fun G : SimpleGraph (Fin n) => G.Connected ∧ Gᶜ.Connected)).card : ℝ)
        + ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ (G.Connected ∧ Gᶜ.Connected))).card : ℝ)
        = 2 ^ n.choose 2 := by exact_mod_cast htot
    have hbadR : ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ (G.Connected ∧ Gᶜ.Connected))).card : ℝ)
        ≤ 2 * ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) := by
      exact_mod_cast hbad
    have hb0 : (0 : ℝ) ≤
        ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ (G.Connected ∧ Gᶜ.Connected))).card : ℝ) :=
      Nat.cast_nonneg _
    constructor
    · rw [le_div_iff₀ hpos]
      nlinarith
    · rw [div_le_one hpos]
      linarith
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - 2 * ((1 + (1/2 : ℝ) ^ (n - n/2)) ^ n - 1))
      Filter.atTop (nhds 1) := by
    have := (tendsto_f.const_mul 2).const_sub 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using (key n hn).1
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using (key n hn).2
