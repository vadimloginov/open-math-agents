import OMAStatements.S_mo_378950
import Mathlib

-- Problem: mo-378950
-- Upstream: https://mathoverflow.net/questions/378950
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux378950
open OMA.S_mo_378950 Finset

section Count
variable {V : Type*} [Fintype V] [DecidableEq V]

def J (G : SimpleGraph V) (S T : Finset V) : Prop := ∃ u ∈ S, ∃ v ∈ T, G.Adj u v

def del (G : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ S))
  symm := ⟨fun a b h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

open Classical in
noncomputable def eb (G : SimpleGraph V) (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun p => G.Adj p.1 p.2)

omit [Fintype V] in
lemma adj_iff (G : SimpleGraph V) (S T : Finset V) (a b : V) :
    G.Adj a b ↔ (del G S T).Adj a b ∨ (a, b) ∈ eb G S T ∨ (b, a) ∈ eb G S T := by
  have := G.adj_comm a b
  simp only [del, eb, mem_filter, mem_product]
  tauto

omit [Fintype V] in
open Classical in
lemma step (𝒢 : Finset (SimpleGraph V)) (S T : Finset V) (D : ℕ)
    (hS : S.card ≤ D) (hT : T.card ≤ D)
    (hcl : ∀ G ∈ 𝒢, del G S T ∈ 𝒢) :
    𝒢.card ≤ (𝒢.filter (fun G => ¬ J G S T)).card * 2 ^ (D * D) := by
  have h1 : 𝒢.card ≤ ((𝒢.filter (fun G => ¬ J G S T)) ×ˢ (S ×ˢ T).powerset).card := by
    apply Finset.card_le_card_of_injOn (fun G => (del G S T, eb G S T))
    · intro G hG
      have hG' : G ∈ 𝒢 := by simpa using hG
      have : (del G S T, eb G S T) ∈ (𝒢.filter (fun G => ¬ J G S T)) ×ˢ (S ×ˢ T).powerset := by
        refine mem_product.2 ⟨mem_filter.2 ⟨hcl G hG', ?_⟩, mem_powerset.2 (filter_subset _ _)⟩
        rintro ⟨u, hu, v, hv, h⟩
        exact h.2 (Or.inl ⟨hu, hv⟩)
      exact Finset.mem_coe.2 this
    · intro G₁ _ G₂ _ h
      have h' := Prod.mk.inj h
      ext a b
      rw [adj_iff G₁ S T, adj_iff G₂ S T, h'.1, h'.2]
  refine h1.trans ?_
  rw [card_product, card_powerset, card_product]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS hT))

open Classical in
lemma count {ι : Type*} (S T : ι → Finset V) (D : ℕ) (Q : Finset ι) :
    (∀ q ∈ Q, (S q).card ≤ D) → (∀ q ∈ Q, (T q).card ≤ D) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∀ u ∈ S q, ∀ v ∈ T q,
        ¬((u ∈ S q' ∧ v ∈ T q') ∨ (u ∈ T q' ∧ v ∈ S q'))) →
    (((Finset.univ : Finset (SimpleGraph V)).filter
        (fun G => ∀ q ∈ Q, J G (S q) (T q))).card : ℝ) ≤
      (1 - 1 / 2 ^ (D * D)) ^ Q.card * (Fintype.card (SimpleGraph V) : ℝ) := by
  induction Q using Finset.induction_on with
  | empty => intro _ _ _; simp
  | insert p Q hp ih =>
    intro hS hT hind
    have ih' := ih (fun q hq => hS q (mem_insert_of_mem hq))
      (fun q hq => hT q (mem_insert_of_mem hq))
      (fun q hq q' hq' => hind q (mem_insert_of_mem hq) q' (mem_insert_of_mem hq'))
    set 𝒢 := (univ.filter (fun G : SimpleGraph V => ∀ q ∈ Q, J G (S q) (T q))) with h𝒢
    have hcl : ∀ G ∈ 𝒢, del G (S p) (T p) ∈ 𝒢 := by
      intro G hG
      rw [h𝒢, mem_filter] at hG ⊢
      refine ⟨mem_univ _, fun q hq => ?_⟩
      obtain ⟨u, hu, v, hv, huv⟩ := hG.2 q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      exact ⟨u, hu, v, hv, huv,
        hind q (mem_insert_of_mem hq) p (mem_insert_self _ _) hne u hu v hv⟩
    have hst := step 𝒢 (S p) (T p) D (hS p (mem_insert_self _ _))
      (hT p (mem_insert_self _ _)) hcl
    have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒢)
      (fun G => J G (S p) (T p))
    have heq : (univ.filter (fun G : SimpleGraph V => ∀ q ∈ insert p Q, J G (S q) (T q)))
        = 𝒢.filter (fun G => J G (S p) (T p)) := by
      ext G; simp [h𝒢, and_comm]
    rw [heq, card_insert_of_notMem hp, pow_succ]
    have hpos : (0:ℝ) < 2 ^ (D*D) := by positivity
    have h1 : ((𝒢.filter (fun G => J G (S p) (T p))).card : ℝ)
        + ((𝒢.filter (fun G => ¬ J G (S p) (T p))).card : ℝ) = 𝒢.card := by
      exact_mod_cast hsplit
    have h2 : (𝒢.card : ℝ) ≤ ((𝒢.filter (fun G => ¬ J G (S p) (T p))).card : ℝ) * 2 ^ (D*D) := by
      exact_mod_cast hst
    have hc : (0:ℝ) ≤ 1 - 1 / 2 ^ (D*D) := by
      rw [sub_nonneg, div_le_one hpos]; exact one_le_pow₀ (by norm_num)
    have h3 : ((𝒢.filter (fun G => J G (S p) (T p))).card : ℝ)
        ≤ (1 - 1 / 2 ^ (D*D)) * 𝒢.card := by
      have h4 : (𝒢.card : ℝ) / 2 ^ (D*D) ≤ (𝒢.filter (fun G => ¬ J G (S p) (T p))).card := by
        rw [div_le_iff₀ hpos]; exact h2
      have h5 : (1 - 1 / 2 ^ (D*D)) * (𝒢.card:ℝ) = 𝒢.card - 𝒢.card / 2 ^ (D*D) := by ring
      linarith
    calc ((𝒢.filter (fun G => J G (S p) (T p))).card : ℝ)
        ≤ (1 - 1 / 2 ^ (D*D)) * (𝒢.card : ℝ) := h3
      _ ≤ (1 - 1 / 2 ^ (D*D)) * ((1 - 1 / 2 ^ (D*D)) ^ Q.card
            * (Fintype.card (SimpleGraph V) : ℝ)) := mul_le_mul_of_nonneg_left ih' hc
      _ = (1 - 1 / 2 ^ (D * D)) ^ Q.card * (1 - 1 / 2 ^ (D * D))
            * (Fintype.card (SimpleGraph V) : ℝ) := by ring

end Count

section App
variable {n k : ℕ}

def Fg (g : Fin n → Option (Bool × Fin k)) (b : Bool) (i : Fin k) : Finset (Fin n) :=
  univ.filter (fun v => g v = some (b, i))

def Ism (g : Fin n → Option (Bool × Fin k)) (b : Bool) (D : ℕ) : Finset (Fin k) :=
  univ.filter (fun i => (Fg g b i).card < D)

open Classical in
noncomputable def BadG (g : Fin n → Option (Bool × Fin k)) (D : ℕ) :
    Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => ∀ q ∈ Ism g false D ×ˢ Ism g true D,
    J G (Fg g false q.1) (Fg g true q.2))

lemma badG_card (g : Fin n → Option (Bool × Fin k)) (D : ℕ) :
    ((BadG g D).card : ℝ) ≤
      (1 - 1 / 2 ^ (D * D)) ^ ((Ism g false D).card * (Ism g true D).card)
        * Fintype.card (SimpleGraph (Fin n)) := by
  classical
  have := count (fun q : Fin k × Fin k => Fg g false q.1) (fun q => Fg g true q.2) D
    (Ism g false D ×ˢ Ism g true D) ?_ ?_ ?_
  · rw [card_product] at this
    unfold BadG
    convert this
  · intro q hq
    have := (mem_product.1 hq).1
    simp only [Ism, mem_filter] at this
    exact this.2.le
  · intro q hq
    have := (mem_product.1 hq).2
    simp only [Ism, mem_filter] at this
    exact this.2.le
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ hne u hu v hv
    simp only [Fg, mem_filter, mem_univ, true_and] at hu hv ⊢
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [hu] at h1; rw [hv] at h2
      simp at h1 h2
      exact hne (by rw [h1, h2])
    · rw [hu] at h1
      simp at h1

lemma small_count (A : Fin k → Finset (Fin n))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (D : ℕ) (hD : 0 < D) :
    k ≤ (univ.filter (fun i => (A i).card < D)).card + n / D := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k))) (fun i => (A i).card < D)
  set L := univ.filter (fun i => ¬ (A i).card < D) with hL
  have h1 : L.card * D ≤ n := by
    calc L.card * D = L.card • D := by simp
      _ ≤ ∑ i ∈ L, (A i).card :=
          Finset.card_nsmul_le_sum _ _ _ (fun i hi => by simpa [hL] using hi)
      _ = (L.biUnion A).card := (Finset.card_biUnion (fun i _ j _ hij => hA i j hij)).symm
      _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  have h2 : L.card ≤ n / D := (Nat.le_div_iff_mul_le hD).2 h1
  simp only [card_univ, Fintype.card_fin] at hsplit
  omega

lemma minor_le {m : ℕ} (G : SimpleGraph (Fin n)) (h : HasKMinor G m) : m ≤ n := by
  obtain ⟨B, hne, -, hdis, -⟩ := h
  choose f hf using hne
  have : Function.Injective f := by
    intro i j hij
    by_contra hne'
    exact Finset.disjoint_left.1 (hdis i j hne') (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f this

lemma minor_zero (G : SimpleGraph (Fin n)) : HasKMinor G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma hadwiger_le (G : SimpleGraph (Fin n)) : hadwiger G ≤ n :=
  csSup_le ⟨0, minor_zero G⟩ (fun _ hm => minor_le G hm)

lemma hadwiger_mem (G : SimpleGraph (Fin n)) : HasKMinor G (hadwiger G) :=
  Nat.sSup_mem ⟨0, minor_zero G⟩ ⟨n, fun _ hm => minor_le G hm⟩

open Classical in
lemma key (G : SimpleGraph (Fin n)) (h : 2 * k ≤ hadwiger G) (D : ℕ) (hD : 0 < D) :
    ∃ g : Fin n → Option (Bool × Fin k), k ≤ (Ism g false D).card + n / D ∧
      k ≤ (Ism g true D).card + n / D ∧ G ∈ BadG g D := by
  obtain ⟨B, hne, -, hdis, hadj⟩ := hadwiger_mem G
  have hcard : Fintype.card (Bool × Fin k) ≤ Fintype.card (Fin (hadwiger G)) := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set B' : Bool × Fin k → Finset (Fin n) := fun p => B (e p) with hB'
  have hdis' : ∀ p p', p ≠ p' → Disjoint (B' p) (B' p') :=
    fun p p' hpp => hdis _ _ (fun h => hpp (e.injective h))
  let g : Fin n → Option (Bool × Fin k) :=
    fun v => if h : ∃ p, v ∈ B' p then some (Classical.choose h) else none
  have hg : ∀ v p, g v = some p ↔ v ∈ B' p := by
    intro v p
    constructor
    · intro hv
      by_cases hex : ∃ p, v ∈ B' p
      · simp only [g, dif_pos hex, Option.some.injEq] at hv
        rw [← hv]; exact Classical.choose_spec hex
      · rw [show g v = none from dif_neg hex] at hv; cases hv
    · intro hv
      have hex : ∃ p, v ∈ B' p := ⟨p, hv⟩
      simp only [g, dif_pos hex, Option.some.injEq]
      by_contra hne'
      exact Finset.disjoint_left.1 (hdis' _ _ hne') (Classical.choose_spec hex) hv
  have hF : ∀ b i, Fg g b i = B' (b, i) := by
    intro b i; ext v; simp [Fg, hg]
  refine ⟨g, ?_, ?_, ?_⟩
  · have := small_count (fun i => B' (false, i))
      (fun i j hij => hdis' _ _ (by simpa using hij)) D hD
    simpa [Ism, hF] using this
  · have := small_count (fun i => B' (true, i))
      (fun i j hij => hdis' _ _ (by simpa using hij)) D hD
    simpa [Ism, hF] using this
  · simp only [BadG, mem_filter, mem_univ, true_and]
    intro q _
    rw [hF, hF]
    exact hadj _ _ (fun h => by have := e.injective h; simp at this)

open Classical in
lemma bad_card (n k D r : ℕ) (hD : 0 < D) (hr : r + n / D ≤ k) :
    (((univ : Finset (SimpleGraph (Fin n))).filter (fun G => 2 * k ≤ hadwiger G)).card : ℝ) ≤
      (2 * k + 1) ^ n * ((1 - 1 / 2 ^ (D * D)) ^ (r * r)
        * Fintype.card (SimpleGraph (Fin n))) := by
  set good := (univ : Finset (Fin n → Option (Bool × Fin k))).filter
    (fun g => r ≤ (Ism g false D).card ∧ r ≤ (Ism g true D).card) with hgood
  have hsub : (univ : Finset (SimpleGraph (Fin n))).filter (fun G => 2 * k ≤ hadwiger G)
      ⊆ good.biUnion (fun g => BadG g D) := by
    intro G hG
    obtain ⟨g, h1, h2, h3⟩ := key G (mem_filter.1 hG).2 D hD
    exact mem_biUnion.2 ⟨g, mem_filter.2 ⟨mem_univ _, by omega, by omega⟩, h3⟩
  have hpos : (0:ℝ) < 2 ^ (D*D) := by positivity
  have hc0 : (0:ℝ) ≤ 1 - 1 / 2 ^ (D*D) := by
    rw [sub_nonneg, div_le_one hpos]; exact one_le_pow₀ (by norm_num)
  have hc1 : (1:ℝ) - 1 / 2 ^ (D*D) ≤ 1 := by
    have : (0:ℝ) ≤ 1 / 2 ^ (D*D) := by positivity
    linarith
  have hgc : (good.card : ℝ) ≤ (2 * k + 1) ^ n := by
    have : good.card ≤ (2 * k + 1) ^ n := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast this
  calc ((((univ : Finset (SimpleGraph (Fin n))).filter (fun G => 2 * k ≤ hadwiger G)).card : ℕ) : ℝ)
      ≤ ((good.biUnion (fun g => BadG g D)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ g ∈ good, ((BadG g D).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ g ∈ good, ((1 - 1 / 2 ^ (D * D)) ^ (r * r)
          * Fintype.card (SimpleGraph (Fin n)) : ℝ) :=
        sum_le_sum (fun g hg => (badG_card g D).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1
            (Nat.mul_le_mul (mem_filter.1 hg).2.1 (mem_filter.1 hg).2.2)) (by positivity)))
    _ = good.card * ((1 - 1 / 2 ^ (D * D)) ^ (r * r)
          * Fintype.card (SimpleGraph (Fin n))) := by simp [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hgc (mul_nonneg (pow_nonneg hc0 _) (by positivity))

lemma E_bound (n k D r : ℕ) (hD : 0 < D) (hr : r + n / D ≤ k) :
    E n ≤ 2 * k + n * ((2 * k + 1) ^ n * (1 - 1 / 2 ^ (D * D)) ^ (r * r)) := by
  classical
  have hT : (0:ℝ) < Fintype.card (SimpleGraph (Fin n)) := by exact_mod_cast Fintype.card_pos
  unfold E
  rw [div_le_iff₀ hT]
  have h1 : ∀ G : SimpleGraph (Fin n),
      (hadwiger G : ℝ) ≤ 2 * k + (if 2 * k ≤ hadwiger G then (n:ℝ) else 0) := by
    intro G
    split_ifs with h
    · have h2 : (hadwiger G : ℝ) ≤ n := by exact_mod_cast hadwiger_le G
      have h3 : (0:ℝ) ≤ 2 * k := by positivity
      linarith
    · push Not at h
      have h2 : (hadwiger G : ℝ) ≤ 2 * k := by exact_mod_cast h.le
      linarith
  have hb := mul_le_mul_of_nonneg_left (bad_card n k D r hD hr) (Nat.cast_nonneg n)
  calc ∑ G : SimpleGraph (Fin n), (hadwiger G : ℝ)
      ≤ ∑ G : SimpleGraph (Fin n), (2 * k + (if 2 * k ≤ hadwiger G then (n:ℝ) else 0)) :=
        sum_le_sum (fun G _ => h1 G)
    _ = 2 * k * Fintype.card (SimpleGraph (Fin n)) + n *
          ((univ : Finset (SimpleGraph (Fin n))).filter (fun G => 2 * k ≤ hadwiger G)).card := by
        rw [sum_add_distrib, sum_const, ← sum_filter, sum_const]
        simp [nsmul_eq_mul]; ring
    _ ≤ 2 * k * Fintype.card (SimpleGraph (Fin n)) + n * ((2 * k + 1) ^ n *
          ((1 - 1 / 2 ^ (D * D)) ^ (r * r) * Fintype.card (SimpleGraph (Fin n)))) := by
        linarith
    _ = _ := by ring

end App

end OMA.Aux378950

open OMA.Aux378950 OMA.S_mo_378950 in
theorem OMA.solution : type_of% @OMA.S_mo_378950.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (8 / ε)
  have hDR : (0:ℝ) < D := lt_trans (by positivity) hD
  have hDpos : 0 < D := by exact_mod_cast hDR
  have hpos : (0:ℝ) < 2 ^ (D*D) := by positivity
  set c : ℝ := 1 - 1 / 2 ^ (D * D) with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos, div_lt_one hpos]; exact one_lt_pow₀ (by norm_num) (by positivity)
  have hc1 : c < 1 := by
    have : (0:ℝ) < 1 / 2 ^ (D*D) := by positivity
    linarith
  set η : ℝ := min ε 1 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have := min_le_right ε 1; linarith
  have hηε : η ≤ ε / 2 := by
    have := min_le_left ε 1; linarith
  have htend := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * D) (r := c)
    (by rw [abs_of_pos hc0]; exact hc1)
  have hδ : (0:ℝ) < η * c / 4 ^ (2 * D) := by positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds hδ))
  refine ⟨D * (M + 1), fun n hn => ?_⟩
  set w := n / D with hw
  have hwM : M + 1 ≤ w := (Nat.le_div_iff_mul_le hDpos).2 (by rw [mul_comm]; exact hn)
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hE := E_bound n (2 * w) D w hDpos (by omega)
  push_cast at hE
  rw [← hc] at hE
  -- a(w) < η
  have ha : (4 * ((w:ℝ) + 1)) ^ (2 * D) * c ^ w < η := by
    have h := hM (w + 1) (by omega)
    rw [lt_div_iff₀ (by positivity), pow_succ] at h
    push_cast at h
    have h' : (4 * ((w:ℝ) + 1)) ^ (2 * D) * c ^ w * c < η * c := by
      rw [mul_pow]; linarith
    exact lt_of_mul_lt_mul_right h' hc0.le
  have ha0 : (0:ℝ) ≤ (4 * ((w:ℝ) + 1)) ^ (2 * D) * c ^ w := by positivity
  have hX : (2 * (2 * (w:ℝ)) + 1) ^ n * c ^ (w * w) ≤ η := by
    have hn2 : n ≤ 2 * D * w := by
      have h1 : n < D * (w + 1) := Nat.lt_mul_div_succ n hDpos
      have h2 : D * (w + 1) ≤ 2 * D * w := by nlinarith
      omega
    have hb1 : (1:ℝ) ≤ 4 * ((w:ℝ) + 1) := by
      have : (0:ℝ) ≤ w := Nat.cast_nonneg w
      linarith
    calc (2 * (2 * (w:ℝ)) + 1) ^ n * c ^ (w * w)
        ≤ (4 * ((w:ℝ) + 1)) ^ n * c ^ (w * w) := by
          gcongr; linarith
      _ ≤ (4 * ((w:ℝ) + 1)) ^ (2 * D * w) * c ^ (w * w) := by
          gcongr
      _ = ((4 * ((w:ℝ) + 1)) ^ (2 * D) * c ^ w) ^ w := by
          rw [mul_pow ((4 * ((w:ℝ) + 1)) ^ (2 * D)) (c ^ w) w, ← pow_mul, ← pow_mul]
      _ ≤ η ^ w := pow_le_pow_left₀ ha0 ha.le w
      _ ≤ η := pow_le_of_le_one hη0.le hη1 (by omega)
  have hwle : (w:ℝ) ≤ n / D := by rw [hw]; exact Nat.cast_div_le
  have hE0 : 0 ≤ E n / n := by
    apply div_nonneg _ hnR.le
    unfold E
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h8 : 8 < D * ε := by rwa [div_lt_iff₀ hε] at hD
  have h4 : 4 / (D:ℝ) < ε / 2 := by rw [div_lt_iff₀ hDR]; linarith
  have hup : E n / n ≤ 4 / D + η := by
    rw [div_le_iff₀ hnR]
    have h1 : 2 * (2 * (w:ℝ)) ≤ 4 / D * n := by
      have : 4 / (D:ℝ) * n = 4 * (n / D) := by ring
      rw [this]; linarith
    have h2 : (n:ℝ) * ((2 * (2 * (w:ℝ)) + 1) ^ n * c ^ (w * w)) ≤ n * η :=
      mul_le_mul_of_nonneg_left hX hnR.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hE0]
  linarith
