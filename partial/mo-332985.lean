import OMAStatements.S_mo_332985
import Mathlib
-- ID: mo-332985
-- UTC: 2026-12-26T16:58:28Z
-- SHA: 08a8d243add660b939dedc5090342d7ef967ac1c
-- Model: GPT-6
-- The resulting logarithmic bound still depends on the number of edges.
open Finset OMA.S_mo_332985

theorem OMA.partial_1 {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (h : HasPolychromatic 2 3 E)
    {r : ℕ} (hr : 2 * E.card * (r+2).choose r < 2^r) :
    HasPolychromatic 3 (r+2) E := by
  classical
  intro X
  let L := E.filter fun e => r+2 ≤ (e ∩ X).card
  by_cases hn : L.Nonempty
  case neg =>
    refine ⟨fun _ => 0, fun e he ha => ?_⟩
    exact (hn ⟨e,mem_filter.mpr ⟨he,ha⟩⟩).elim
  have pick : ∀ e ∈ L, ∃ A ⊆ e ∩ X, A.card = r+2 :=
    fun e he => exists_subset_card_eq (mem_filter.mp he).2
  choose! A sub size using pick
  let F := L.biUnion fun e => (A e).powersetCard r
  have count : F.card ≤ E.card * (r+2).choose r := by
    calc
      _ ≤ ∑ e ∈ L, ((A e).powersetCard r).card := card_biUnion_le
      _ = ∑ _e ∈ L, (r+2).choose r := sum_congr rfl fun e he => by
        rw [card_powersetCard, size e he]
      _ = L.card * (r+2).choose r := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
  let bad := F.biUnion fun T => (univ \ T).powerset
  let n := Fintype.card V
  have bc : bad.card ≤ F.card * 2^(n-r) := by
    apply le_trans card_biUnion_le
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro T ht
    obtain ⟨e,_,hT⟩ := mem_biUnion.mp ht
    rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ,
      (mem_powersetCard.mp hT).2]
  obtain ⟨e₀,he₀⟩ := hn
  have rn : r ≤ n := by
    have := card_le_univ (A e₀)
    rw [size e₀ he₀] at this
    unfold n
    omega
  have small : (bad ∪ bad.image (fun s => sᶜ)).card < (univ : Finset V).powerset.card := by
    rw [card_powerset, card_univ]
    calc
      _ ≤ bad.card + (bad.image (fun s => sᶜ)).card := card_union_le _ _
      _ ≤ bad.card + bad.card := Nat.add_le_add_left card_image_le _
      _ ≤ 2 * F.card * 2^(n-r) := by rw [mul_assoc, two_mul]; omega
      _ < 2^r * 2^(n-r) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        rw [mul_assoc] at hr
        omega
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le rn]
  obtain ⟨Y,_,hy⟩ := exists_mem_notMem_of_card_lt_card small
  have hit (Z : Finset V) (hz : Z ∉ bad) (e) (he : e ∈ L) :
      3 ≤ ((e ∩ X) ∩ Z).card := by
    by_contra! hsmall
    have sz : 2 ≤ (A e).card := by rw [size e he]; omega
    have aux := card_le_card (inter_subset_inter_right (u := Z) (sub e he))
    obtain ⟨B,hB,Bsub,Bsize⟩ := exists_subsuperset_card_eq
      (show A e ∩ Z ⊆ A e from inter_subset_left) (show (A e ∩ Z).card ≤ 2 by omega) sz
    apply hz
    refine mem_biUnion.mpr ⟨A e \ B, mem_biUnion.mpr ⟨e,he,mem_powersetCard.mpr
      ⟨sdiff_subset, by rw [card_sdiff_of_subset Bsub, size e he, Bsize]; omega⟩⟩, ?_⟩
    exact mem_powerset.mpr fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hv' =>
      (mem_sdiff.mp hv').2 (hB (mem_inter.mpr ⟨(mem_sdiff.mp hv').1,hv⟩))⟩
  have hY : Y ∉ bad := fun h' => hy (mem_union_left _ h')
  have hZ : Yᶜ ∉ bad := fun h' => hy (mem_union_right _ (mem_image.mpr ⟨_,h',compl_compl Y⟩))
  obtain ⟨c,hc⟩ := h (X ∩ Y)
  refine ⟨fun v => if v ∈ Y then (c v).castSucc else 2, ?_⟩
  intro e he ha i
  have hl : e ∈ L := mem_filter.mpr ⟨he,ha⟩
  have first (j : Fin 2) : ∃ v ∈ e ∩ X, (if v ∈ Y then (c v).castSucc else 2) = j.castSucc := by
    obtain ⟨v,hv,eq⟩ := hc e he (by rw [← inter_assoc]; exact hit Y hY e hl) j
    rw [← inter_assoc] at hv
    exact ⟨v,(mem_inter.mp hv).1,by rw [if_pos (mem_inter.mp hv).2,eq]⟩
  fin_cases i
  · exact first 0
  · exact first 1
  · obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hit _ hZ e hl))
    exact ⟨v,(mem_inter.mp hv).1,by dsimp; rw [if_neg (mem_compl.mp (mem_inter.mp hv).2)]⟩
#print axioms OMA.partial_1
