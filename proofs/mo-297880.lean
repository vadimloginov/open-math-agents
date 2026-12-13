import OMAStatements.S_mo_297880
import Mathlib

-- Problem: mo-297880
-- Upstream: https://mathoverflow.net/questions/297880
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_297880

open OMA.S_mo_297880 Polynomial

noncomputable def polar {R : Type} [CommRing R] (d : ℕ) (c : R) (f : R[X]) :=
  C (d : R) * f + C c * derivative f - X * derivative f

variable {K : Type} [Field K] {d : ℕ}

lemma polarCoeff (c : K) (f : K[X]) (i : ℕ) :
    (polar d c f).coeff i =
      (d - (i : K)) * f.coeff i + c * (f.coeff (i+1) * (i+1 : K)) := by
  cases i with
  | zero => simp [polar, coeff_derivative]
  | succ i =>
    simp only [polar, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
      Nat.cast_succ]
    ring

lemma test [IsAlgClosed K] [DecidableEq K] (hd : 0 < d) (c : K) (f : K[X])
    (hf : f.natDegree ≤ d) :
    resultant f (polar d c f) d (d-1) ≠ 0 ↔
      f ≠ 0 ∧ f.roots.toFinset.card + (if f.coeff d = 0 then 1 else 0) = d ∧
        eval c f ≠ 0 := by
  let g := polar d c f
  have hg : g.natDegree ≤ d-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [show g = polar d c f from rfl, polarCoeff,
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < i+1 by omega)]
    by_cases h : d = i
    · simp [h]
    · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega)]
      ring
  by_cases h : f = 0
  · subst f
    simp [polar, resultant_zero_left, zero_pow hd.ne']
  have hs := IsAlgClosed.splits f
  have he : resultant f g f.natDegree (d-1) ≠ 0 ↔
      f.roots.toFinset.card = f.natDegree ∧ eval c f ≠ 0 := by
    rw [resultant_eq_prod_eval f g _ hg hs, mul_ne_zero_iff,
      and_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr h)),
      hs.natDegree_eq_card_roots, Multiset.toFinset_card_eq_card_iff_nodup,
      nodup_roots_iff_of_splits h hs]
    change _ ↔ IsCoprime f (derivative f) ∧ _
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K, Ne, Multiset.prod_eq_zero_iff,
      Multiset.mem_map]
    simp only [coe_aeval_eq_eval, mem_roots h, IsRoot.def]
    have aux (x : K) (hx : eval x f = 0) :
        eval x g = (c-x) * eval x (derivative f) := by
      simp [g, polar, hx, sub_mul]
    constructor
    · intro hn
      constructor
      · intro x
        by_cases hx : eval x f = 0
        · exact Or.inr fun hz => hn ⟨x, hx, by rw [aux x hx, hz, mul_zero]⟩
        · exact Or.inl hx
      · exact fun hz => hn ⟨c, hz, by rw [aux c hz, sub_self, zero_mul]⟩
    · rintro ⟨ha,hc⟩ ⟨x,hx,hz⟩
      rw [aux x hx] at hz
      exact mul_ne_zero (sub_ne_zero.mpr (show c ≠ x from fun e => hc (e.symm ▸ hx)))
        ((ha x).resolve_left (not_not.mpr hx)) hz
  rw [and_iff_right h]
  change resultant f g d _ ≠ 0 ↔ _
  have bound := Multiset.toFinset_card_le f.roots
  rw [← hs.natDegree_eq_card_roots] at bound
  by_cases ht : f.natDegree = d
  · have hn : f.coeff d ≠ 0 := ht ▸ leadingCoeff_ne_zero.mpr h
    rw [ht] at he
    rw [if_neg hn, Nat.add_zero, he]
  rw [if_pos (coeff_eq_zero_of_natDegree_lt (show f.natDegree < d by omega))]
  have formula := resultant_add_left_deg f g f.natDegree (d-1) (d-f.natDegree) le_rfl
  rw [Nat.add_sub_of_le hf] at formula
  rw [formula, mul_ne_zero_iff, mul_ne_zero_iff, he]
  have eg : g.coeff (d-1) = f.coeff (d-1) := by
    unfold g
    rw [polarCoeff, Nat.sub_add_cancel hd, coeff_eq_zero_of_natDegree_lt
      (show f.natDegree < d by omega), Nat.cast_sub hd]
    ring
  rw [eg]
  constructor
  · rintro ⟨⟨_,hn⟩,ha,hc⟩
    refine ⟨?_,hc⟩
    by_contra hb
    apply hn
    rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < d-1 by omega),
      zero_pow (show d-f.natDegree ≠ 0 by omega)]
  · rintro ⟨ha,hc⟩
    have hh : f.natDegree = d-1 := by omega
    exact ⟨⟨pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero),
      pow_ne_zero _ (by rw [← hh]; exact leadingCoeff_ne_zero.mpr h)⟩, by omega, hc⟩

lemma topCoeff {σ : Type} (a b : σ → K) {F : MvPolynomial σ K}
    (h : F.IsHomogeneous d) :
    let p := MvPolynomial.aeval (fun i => C (a i) * X + C (b i)) F
    p.natDegree ≤ d ∧ p.coeff d = MvPolynomial.eval a F := by
  classical
  let L := fun i => C (a i) * X + C (b i)
  have hl (i : σ) : (L i).natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le
      (by simpa using natDegree_mul_le (p := C (a i)) (q := (X : K[X])))
      (by simp)
  induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, coeff_add]
    exact ⟨natDegree_add_le_of_degree_le hp.1 hq.1, congrArg₂ (· + ·) hp.2 hq.2⟩
  | monomial m r hm =>
    change Finsupp.weight (fun _ : σ => (1 : ℕ)) m = d at hm
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_apply] at hm
    subst d
    dsimp only
    rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, algebraMap_eq]
    unfold Finsupp.prod
    suffices ∀ s : Finset σ, (∏ i ∈ s, L i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
        (∏ i ∈ s, L i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, a i ^ m i by
      obtain ⟨h₁,h₂⟩ := this m.support
      exact ⟨natDegree_C_mul_le _ _ |>.trans h₁, by rw [coeff_C_mul]; exact congrArg (r * ·) h₂⟩
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
      have hp : (L i ^ m i).natDegree ≤ m i := by
        rw [natDegree_pow]
        simpa using Nat.mul_le_mul_left (m i) (hl i)
      refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp ih.1), ?_⟩
      rw [coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
      have hh := coeff_pow_of_natDegree_le (m := m i) (hl i)
      simpa [L] using congrArg (· * ∏ j ∈ s, a j ^ m j) hh

variable {k n : ℕ}

lemma universal (hk : 0 < k) (F : MvPolynomial (Fin k → Fin n) K) :
    ∃ P : Polynomial (MvPolynomial (Fin (k+1) × Fin n) K),
      ∀ A, P.map (MvPolynomial.eval A) = pencilPoly k n hk F A := by
  let B : Fin (k+1) × Fin n → MvPolynomial (Fin (k+1) × Fin n) K := MvPolynomial.X
  refine ⟨MvPolynomial.aeval (fun i => C (pluckerCoord0 k n hk B i) * X +
    C (pluckerCoord1 k n B i)) F, ?_⟩
  intro A
  have det (v : Fin n → MvPolynomial (Fin (k+1) × Fin n) K) (I : Fin k → Fin n) :
      MvPolynomial.eval A (pluckerCoord k n B v I) =
        pluckerCoord k n A (fun j => MvPolynomial.eval A (v j)) I := by
    unfold pluckerCoord
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hh : i.val < k-1 <;> simp [flagPlaneMatrix, hh, B]
  unfold pencilPoly
  induction F using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.map_mul, hp]
    simp only [
      Polynomial.map_add, Polynomial.map_mul, map_C, map_X, pluckerCoord0, pluckerCoord1, det]
    simp [frameV0, frameV1, B]
    exact Or.inl rfl

lemma directions :
    Submodule.span K
      (Set.range fun p : (Fin k → K) × (Fin n → K) => Matrix.vecMulVec p.1 p.2) = ⊤ := by
  apply top_unique
  intro M _
  have eq : M = ∑ i : Fin k, Matrix.vecMulVec (Pi.single i (1 : K)) (M i) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(_, _), rfl⟩

end OMA.Aux_mo_297880

open OMA.Aux_mo_297880 OMA.S_mo_297880 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_297880.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ k n hk A s t
    funext I
    let j : Fin k := ⟨k-1, by omega⟩
    let M := (flagPlaneMatrix k n A 0).submatrix id I
    have e (v : Fin n → K) : pluckerCoord k n A v I =
        (M.updateRow j (v ∘ I)).det := by
      unfold pluckerCoord
      congr 1
      ext i l
      by_cases h : i = j
      · subst i
        simp [Matrix.updateRow_apply, flagPlaneMatrix, j]
      · have hi : i.val < k-1 := by
          have : i.val ≠ k-1 := fun he => h (Fin.ext he)
          omega
        simp [Matrix.updateRow_apply, h, M, flagPlaneMatrix, hi]
    simp only [Pi.add_apply, Pi.smul_apply, pluckerCoord0, pluckerCoord1, e]
    exact (Matrix.det_updateRow_add M j (s • (frameV0 k n hk A ∘ I))
      (t • (frameV1 k n A ∘ I))).trans (by simp only [Matrix.det_updateRow_smul, smul_eq_mul])
  · intro K _ _ _ k n d hk hd F hF
    let f := pencilPoly k n hk F
    have deg (A) : (f A).natDegree ≤ d ∧ (f A).coeff d =
        MvPolynomial.eval (pluckerCoord0 k n hk A) F :=
      topCoeff _ (pluckerCoord1 k n A) hF
    constructor
    · intro A hn
      have h := Multiset.toFinset_card_le (f A).roots
      rw [← (IsAlgClosed.splits (f A)).natDegree_eq_card_roots] at h
      unfold pencilInterCount
      change (f A).roots.toFinset.card + _ ≤ d
      have hb := (deg A).1
      split
      · next hz =>
          have hne : (f A).natDegree ≠ d := by
            intro he
            apply leadingCoeff_ne_zero.mpr (show f A ≠ 0 from hn)
            rw [leadingCoeff, he, (deg A).2, hz]
          omega
      · omega
    by_cases hw : ∃ A, f A ≠ 0 ∧ pencilInterCount k n hk F A = d
    · obtain ⟨A₀,hn,hc⟩ := hw
      obtain ⟨c, hcr⟩ := (f A₀).roots.toFinset.exists_notMem
      obtain ⟨P,hP⟩ := universal hk F
      let R := resultant P (polar d (MvPolynomial.C c) P) d (d-1)
      have good (A) : MvPolynomial.eval A R ≠ 0 ↔
          f A ≠ 0 ∧ pencilInterCount k n hk F A = d ∧ eval c (f A) ≠ 0 := by
        have hp : P.map (MvPolynomial.eval A) = f A := hP A
        unfold R
        rw [← resultant_map_map, hp]
        have em : (polar d (MvPolynomial.C c) P).map (MvPolynomial.eval A) =
            polar d c (f A) := by
          simp [polar, ← derivative_map, hp]
        rw [em, test hd c _ (deg A).1, (deg A).2]
        rfl
      refine ⟨R, fun A h => ⟨((good A).mp h).1, ((good A).mp h).2.1⟩,
        fun _ => ⟨A₀, (good A₀).mpr ⟨hn,hc,?_⟩⟩⟩
      exact fun he => hcr (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he))
    · exact ⟨0, fun A h => False.elim (h (map_zero _)), fun h => (hw h).elim⟩
  · intro K _ k n hn hk hkn
    dsimp only
    refine ⟨?_, directions, ?_⟩
    · have h₁ : k-1+1 = k := by omega
      have h₂ : n-k-1+1 = n-k := by omega
      have h₃ : (k-1)*(n-k+1)+2*(n-k-1)+1 = k*(n-k)+((k-1)+(n-k-1)) := by
        nlinarith [congrArg (· * (n-k)) h₁]
      have hsum : 1 ≤ (k-1) + (n-k-1) := by omega
      have h₄ : 2 ≤ k*(n-k) := by
        nlinarith [Nat.zero_le ((k-1) * (n-k-1)), congrArg (· * (n-k-1)) h₁,
          congrArg (k * ·) h₂]
      omega
    · intro L hL
      by_contra! h
      apply hL
      apply LinearMap.ker_eq_top.mp
      apply top_unique
      rw [← directions, Submodule.span_le]
      rintro _ ⟨⟨u,w⟩, rfl⟩
      exact h u w
  · intro K _ _ k n hk F hF A h
    obtain ⟨hb,he⟩ := topCoeff (pluckerCoord0 k n hk A) (pluckerCoord1 k n A) hF
    have hd : (pencilPoly k n hk F A).natDegree = 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero hb (he.trans_ne h)
    have hn : pencilPoly k n hk F A ≠ 0 := by
      intro hz
      simp [hz] at hd
    refine ⟨hn, ?_⟩
    have hd' : (pencilPoly k n hk F A).degree = 1 := by
      rw [degree_eq_natDegree hn, hd]; rfl
    simp [pencilInterCount, h, roots_degree_eq_one hd']
