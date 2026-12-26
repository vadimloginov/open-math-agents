import OMAStatements.S_mo_82173
import Mathlib

-- ID: mo-82173
-- UTC: 2026-12-26T18:56:27Z
-- Upstream: 034092521ff5280f4c8d92bd1ac15a63b925d92f
-- Model: GPT-6
-- Synchronous fellow travelling for every multiplier. It remains to derive
-- four-point hyperbolicity from automaticity and the exclusion of Z².

open OMA.S_mo_82173

theorem OMA.partial_1 {G A : Type} [Group G] [Finite A] {gen : A → G} {L : Language A}
    (h : IsAutomaticStructure gen L) :
    ∃ K : ℕ, ∀ s ∈ insert (1 : G) (Set.range gen), ∀ u ∈ L, ∀ v ∈ L,
      wordValue gen u * s = wordValue gen v → ∀ k : ℕ,
      wordDist gen (wordValue gen (u.take k)) (wordValue gen (v.take k)) ≤ K := by
  classical
  have proj (p : List (Option A × Option A)) (f : Option A × Option A → Option A)
      (w : List A) (len : w.length ≤ p.length)
      (hp : ∀ i (hi : i < p.length), f p[i] = w[i]?) (k : ℕ) :
      (p.take k).filterMap f = w.take k := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k < p.length
      · rw [List.take_succ_eq_append_getElem hk, List.filterMap_append, ih]
        by_cases hw : k < w.length
        · rw [List.take_succ_eq_append_getElem hw]
          simp [hp k hk, List.getElem?_eq_getElem hw]
        · simp [hp k hk, List.getElem?_eq_none (by omega : w.length ≤ k),
            List.take_of_length_le (by omega : w.length ≤ k),
            List.take_of_length_le (by omega : w.length ≤ k+1)]
      · simpa [List.take_of_length_le (by omega : p.length ≤ k),
          List.take_of_length_le (by omega : p.length ≤ k+1),
          List.take_of_length_le (by omega : w.length ≤ k),
          List.take_of_length_le (by omega : w.length ≤ k+1)] using ih
  have left (u v : List A) := proj (paddedPair u v) Prod.fst u
    (by simp [paddedPair]) (by intros; simp [paddedPair])
  have right (u v : List A) := proj (paddedPair u v) Prod.snd v
    (by simp [paddedPair]) (by intros; simp [paddedPair])
  let S := insert (1 : G) (Set.range gen)
  have fs : S.Finite := (Set.finite_range gen).insert _
  let := fs.fintype
  have bound (s : S) : ∃ K : ℕ, ∀ u ∈ L, ∀ v ∈ L,
      wordValue gen u * s.val = wordValue gen v → ∀ k : ℕ,
      wordDist gen (wordValue gen (u.take k)) (wordValue gen (v.take k)) ≤ K := by
    obtain ⟨σ, inst, M, hM⟩ := h.2.2.2 _ s.property
    let tail (q : σ) := {w | M.evalFrom q w ∈ M.accept}
    let t (q : σ) : List (Option A × Option A) :=
      if ht : (tail q).Nonempty then ht.choose else []
    let d (q : σ) := wordValue gen ((t q).filterMap Prod.fst) * s.val *
        (wordValue gen ((t q).filterMap Prod.snd))⁻¹
    refine ⟨Finset.univ.sup (fun q => wordDist gen 1 (d q)), ?_⟩
    intro u hu v hv he k
    let p := (paddedPair u v).take k
    let q := M.eval p
    have ne : (tail q).Nonempty := by
      refine ⟨(paddedPair u v).drop k, ?_⟩
      change M.evalFrom (M.eval p) _ ∈ M.accept
      rw [DFA.eval, ← DFA.evalFrom_of_append, List.take_append_drop]
      change paddedPair u v ∈ M.accepts
      rw [hM]
      exact ⟨u,hu,v,hv,rfl,he⟩
    have acc : p ++ t q ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      change t q ∈ tail q
      simp only [t, dif_pos ne]
      exact ne.choose_spec
    have mult : wordValue gen ((p ++ t q).filterMap Prod.fst) * s.val =
        wordValue gen ((p ++ t q).filterMap Prod.snd) := by
      rw [hM] at acc
      obtain ⟨a,_,b,_,eq,hab⟩ := acc
      rw [eq]
      have l := left a b (paddedPair a b).length
      have r := right a b (paddedPair a b).length
      rw [List.take_length, List.take_of_length_le (by simp [paddedPair] : a.length ≤ _)] at l
      rw [List.take_length, List.take_of_length_le (by simp [paddedPair] : b.length ≤ _)] at r
      rwa [l,r]
    have app (a b : List A) : wordValue gen (a ++ b) = wordValue gen a * wordValue gen b := by
      simp [wordValue]
    simp only [List.filterMap_append, app, p, left, right] at mult
    have diff : (wordValue gen (u.take k))⁻¹ * wordValue gen (v.take k) = d q := by
      unfold d
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← mult]
      group
    have eq : wordDist gen (wordValue gen (u.take k)) (wordValue gen (v.take k)) =
        wordDist gen 1 (d q) := by simp only [wordDist, diff, inv_one, one_mul]
    rw [eq]
    exact Finset.le_sup (f := fun q => wordDist gen 1 (d q)) (Finset.mem_univ q)
  choose K hK using bound
  refine ⟨Finset.univ.sup K, ?_⟩
  intro s hs u hu v hv e k
  exact (hK ⟨s,hs⟩ u hu v hv e k).trans (Finset.le_sup (f := K) (Finset.mem_univ _))

