import OMAStatements.S_mo_138346
import Mathlib

-- Problem: mo-138346
-- Upstream: https://mathoverflow.net/questions/138346
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_138346
open OMA.S_mo_138346
open MvPolynomial hiding coeff eval
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ
variable {n : ℕ}

noncomputable def hor (f : MPoly n → P n) : List (MPoly n) → Polynomial (P n)
  | [] => 0
  | a :: l => Polynomial.C (f a) + Polynomial.X * hor f l

noncomputable def tr : {n : ℕ} → MPoly n → P n
  | 0, c => C c
  | n+1, l => (finSuccEquiv ℚ n).symm (hor tr l)

lemma step (l : List (MPoly n)) :
    finSuccEquiv ℚ n (tr (n := n+1) l) = hor tr l := by simp [tr]

lemma tz (n : ℕ) : tr (zeroP n) = 0 := by
  cases n <;> simp [zeroP, tr, hor]

lemma to1 (n : ℕ) : tr (oneP n) = 1 := by
  induction n with
  | zero => simp [oneP, tr]
  | succ n ih => apply (finSuccEquiv ℚ n).injective; simp [oneP, step, hor, ih]

lemma tc (n : ℕ) (r : ℚ) : tr (constP n r) = C r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (finSuccEquiv ℚ n).injective
    rw [step]; simp [constP, hor, ih, finSuccEquiv_apply]

lemma tv (i : Fin n) : tr (varP i) = X i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    apply (finSuccEquiv ℚ n).injective
    cases i using Fin.cases with
    | zero => change finSuccEquiv ℚ n (tr (n := n+1) [zeroP n, oneP n]) = _; simp [step, hor, tz, to1, finSuccEquiv_X_zero]
    | succ i =>
      change finSuccEquiv ℚ n (tr (n := n+1) [varP i]) = _
      simp [step, hor, ih, finSuccEquiv_X_succ]

lemma ha (a b : List (MPoly n))
    (h : ∀ x y : MPoly n, tr (addP x y) = tr x + tr y) :
    hor tr (addList addP a b) = hor tr a + hor tr b := by
  induction a generalizing b with
  | nil => simp [addList, hor]
  | cons x a ih =>
    cases b <;> simp [addList, hor, h, ih]; ring

lemma ta (a b : MPoly n) : tr (addP a b) = tr a + tr b := by
  induction n with
  | zero => simp [addP, tr]
  | succ n ih =>
    apply (finSuccEquiv ℚ n).injective
    rw [map_add, step, step, step, addP, ha _ _ ih]

lemma tn (a : MPoly n) : tr (negP a) = -tr a := by
  induction n with
  | zero => simp [negP, tr]
  | succ n ih =>
    apply (finSuccEquiv ℚ n).injective
    rw [map_neg, step, step, negP]
    change List (MPoly n) at a
    induction a <;> simp_all [hor]; ring

lemma tm (a b : MPoly n) : tr (mulP a b) = tr a * tr b := by
  induction n with
  | zero => simp [mulP, tr]
  | succ n ih =>
    apply (finSuccEquiv ℚ n).injective
    rw [map_mul, step, step, step, mulP]
    change List (MPoly n) at a b
    have H (x : MPoly n) : hor tr (b.map (mulP x)) = Polynomial.C (tr x) * hor tr b := by
      induction b with
      | nil => simp [hor]
      | cons y b hb => simp [hor, ih, hb]; ring
    induction a with
    | nil => simp [mulList, hor]
    | cons x a h => rw [mulList, ha _ _ ta, H, hor, hor, tz, h]; simp; ring

lemma onto (p : P n) : ∃ a : MPoly n, tr a = p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨_, tc n r⟩
  | add _ _ h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨_, ta a b⟩
  | mul_X _ i h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨mulP a (varP i), by rw [tm, tv]⟩


lemma te (a : MPoly n) (x : Fin n → ℚ) : MvPolynomial.eval x (tr a) = eval a x := by
  induction n with
  | zero => simp [tr, eval]
  | succ n ih =>
    have ex : (Fin.cons (x 0) (fun i : Fin n => x i.succ) : Fin (n+1) → ℚ) = x := by
      ext i; cases i using Fin.cases <;> simp
    rw [← ex, eval_eq_eval_mv_eval', step, ex, eval]
    change List (MPoly n) at a
    induction a with
    | nil => simp [hor, evalList]
    | cons y l h => simp [hor, evalList, ih, h]

lemma hc (a : List (MPoly n)) (k : ℕ) :
    (hor tr a).coeff k = (a[k]?.map tr).getD 0 := by
  induction a generalizing k with
  | nil => simp [hor]
  | cons y a h =>
    cases k <;> simp [hor, Polynomial.coeff_X_mul, h]

lemma cf (a : MPoly n) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (tr a) = coeff a d := by
  induction n with
  | zero =>
    have e : d = 0 := Subsingleton.elim _ _
    simp [e, tr, coeff]
  | succ n ih =>
    have e := finSuccEquiv_coeff_coeff (R := ℚ) (Finsupp.tail d) (tr a) (d 0)
    rw [Finsupp.cons_tail, step, hc] at e
    rw [← e, coeff]
    change List (MPoly n) at a
    cases h : a[d 0]? with
    | none => simp
    | some p => exact ih p (Finsupp.tail d)

noncomputable def idx (t : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t

lemma eqv (a b : MPoly n) : polyEq a b ↔ tr a = tr b := by
  constructor
  · intro h
    apply MvPolynomial.ext
    intro d
    rw [cf, cf, h]
  · intro h d
    exact (cf a (idx d)).symm.trans (h ▸ cf b (idx d))

lemma se (t : Fin n → ℕ) : sumExp t = ∑ i, t i := by
  induction n with
  | zero => simp [sumExp]
  | succ n h => rw [sumExp, Fin.sum_univ_succ, h]

lemma deg (a : MPoly n) (D : ℕ) : HasTotalDeg D a ↔ (tr a).totalDegree ≤ D := by
  simp only [HasTotalDeg, totalDegree, Finset.sup_le_iff, mem_support_iff]
  constructor
  · intro h d hd
    by_contra! e
    rw [cf] at hd
    exact hd (h d (by rw [se, ← Finsupp.degree_eq_sum]; exact e))
  · intro h d hd
    by_contra e
    have H := h (idx d) (by rw [cf]; exact e)
    rw [se] at hd
    apply hd.not_ge
    change (idx d).degree ≤ D at H
    rw [Finsupp.degree_eq_sum] at H
    exact H


lemma vanish (i : Fin n) (l : List ℚ) (h : l.Nodup) :
    tr (vanishingPoly i l) = ∏ r ∈ l.toFinset, (X i - C r) := by
  induction l with
  | nil => simp [vanishingPoly, to1]
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.nodup_cons.mp h
    rw [vanishingPoly, tm, subP, ta, tn, tv, tc, ih hl, List.toFinset_cons,
      Finset.prod_insert (by simpa using hr), sub_eq_add_neg]

lemma isum (S : Fin n → List ℚ) (h : Fin n → MPoly n) (k : ℕ) (hk : k ≤ n) :
    tr (idealSum S h k hk) =
      ∑ i : Fin k, tr (h (i.castLE hk)) *
        tr (vanishingPoly (i.castLE hk) (S (i.castLE hk))) := by
  induction k with
  | zero => simp [idealSum, tz]
  | succ k ih =>
    rw [idealSum, ta, tm, ih, Fin.sum_univ_castSucc]
    rfl

lemma grid (S : Fin n → List ℚ) (a : MPoly n) (hs : ∀ i, (S i).Nodup) :
    (∀ x : Fin n → ℚ, (∀ i, x i ∈ S i) → eval a x = 0) ↔ InGridIdeal S a := by
  let g : Fin n → P n := fun i => ∏ r ∈ (S i).toFinset, (X i - C r)
  have E (h : Fin n → MPoly n) :
      tr (idealSum S h n le_rfl) = ∑ i, tr (h i) * g i := by
    rw [isum]
    apply Finset.sum_congr rfl
    intro i _
    rw [vanish _ _ (hs _)]
    rfl
  constructor
  · intro he
    suffices ∃ b : Fin n → P n, tr a = ∑ i, b i * g i by
      obtain ⟨b,hb⟩ := this
      choose h hh using fun i => onto (b i)
      exact ⟨h, (eqv _ _).mpr (by rw [E]; simp only [hh]; exact hb)⟩
    by_cases H : ∀ i, (S i).toFinset.Nonempty
    · obtain ⟨b,_,hb⟩ := combinatorial_nullstellensatz_exists_linearCombination
        (fun i => (S i).toFinset) H (tr a) (by
          intro x hx
          rw [te]; exact he x (by simpa using hx))
      refine ⟨b, hb.trans ?_⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      rfl
    · push Not at H
      obtain ⟨j,hj⟩ := H
      have gj : g j = 1 := by simp [g, hj]
      exact ⟨fun i => if j = i then tr a else 0, by simp [ite_mul, gj]⟩
  · rintro ⟨h,hh⟩ x hx
    rw [← te, (eqv _ _).mp hh, E, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    apply mul_eq_zero_of_right
    unfold g
    rw [map_prod]
    exact Finset.prod_eq_zero (List.mem_toFinset.mpr (hx i)) (by simp)

lemma nz (S : Fin n → List ℚ) (t : Fin n → ℕ) (a : MPoly n)
    (hs : ∀ i, (S i).Nodup) (ht : ∀ i, t i < (S i).length)
    (hd : HasTotalDeg (sumExp t) a) (hc' : coeff a t ≠ 0) :
    ∃ x : Fin n → ℚ, (∀ i, x i ∈ S i) ∧ eval a x ≠ 0 := by
  have hn : MvPolynomial.coeff (idx t) (tr a) ≠ 0 := by rw [cf]; exact hc'
  have he : (tr a).totalDegree = (idx t).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hn))
    change (tr a).totalDegree ≤ (idx t).degree
    rw [Finsupp.degree_eq_sum]
    have h := (deg _ _).mp hd
    rw [se] at h
    exact h
  obtain ⟨x,hx,h⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (tr a) (idx t)
    hn he (fun i => (S i).toFinset) (by
      intro i; rw [List.toFinset_card_of_nodup (hs i)]; exact ht i)
  exact ⟨x, by simpa using hx, by rwa [te] at h⟩


lemma gd (l : List (Fin n × Fin n)) :
    (tr (graphPolyList l)).totalDegree ≤ l.length := by
  induction l with
  | nil => simp [graphPolyList, to1]
  | cons e l ih =>
    rw [graphPolyList, tm, subP, ta, tn, tv, tv, ← sub_eq_add_neg, List.length_cons,
      Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_sub _ _).trans (by simp)) ih)

lemma color (G : FinGraph n) (x : Fin n → ℚ) :
    eval (graphPoly G) x ≠ 0 ↔ IsProperColoring G x := by
  rw [← te]
  unfold graphPoly IsProperColoring
  induction G.edges with
  | nil => simp [graphPolyList, to1]
  | cons e l ih =>
    rw [graphPolyList, tm, subP, ta, tn, tv, tv, ← sub_eq_add_neg, map_mul,
      mul_ne_zero_iff, ih]
    simp [sub_ne_zero]

lemma noColor (G : FinGraph n) (S : List ℚ) (hs : S.Nodup) :
    (¬∃ x : Fin n → ℚ, (∀ i, x i ∈ S) ∧ IsProperColoring G x) ↔
      InGridIdeal (fun _ => S) (graphPoly G) := by
  rw [← grid _ _ (fun _ => hs)]
  simp [← color]

lemma lists (G : FinGraph n) (L : Fin n → List ℚ) (t : Fin n → ℕ)
    (hl : ∀ i, (L i).Nodup) (ht : ∀ i, t i < (L i).length)
    (he : sumExp t = G.edges.length) (hc' : coeff (graphPoly G) t ≠ 0) :
    ∃ x : Fin n → ℚ, (∀ i, x i ∈ L i) ∧ IsProperColoring G x := by
  obtain ⟨x,hx,h⟩ := nz L t (graphPoly G) hl ht
    ((deg _ _).mpr (he.symm ▸ gd G.edges)) hc'
  exact ⟨x,hx,(color G x).mp h⟩

lemma triangle (L : Fin 3 → List ℚ) (hl : ∀ i, (L i).Nodup)
    (h0 : 3 ≤ (L 0).length) (h1 : 2 ≤ (L 1).length) (h2 : 1 ≤ (L 2).length) :
    ∃ x : Fin 3 → ℚ, (∀ i, x i ∈ L i) ∧ IsProperColoring graphK3 x := by
  apply lists graphK3 L ![2,1,0] hl
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rfl
  · decide +kernel

end OMA.Aux_mo_138346

open OMA.S_mo_138346 OMA.Aux_mo_138346

theorem OMA.solution : type_of% @OMA.S_mo_138346.main := by
  refine ⟨fun _ => grid, fun _ => nz, fun _ G => ⟨color G, noColor G, lists G⟩,
    ?_, ?_, triangle⟩
  · apply (noColor graphK3 [0,1] (by decide)).mp
    rintro ⟨x,hx,h⟩
    simp [IsProperColoring, graphK3] at h
    have a := hx 0
    have b := hx 1
    have c := hx 2
    simp at a b c
    grind
  · rw [← noColor graphK3 [0,1,2] (by decide), not_not]
    exact triangle _ (fun _ => by decide) le_rfl (by decide) (by decide)

