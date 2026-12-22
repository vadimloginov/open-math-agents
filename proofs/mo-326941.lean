import OMAStatements.S_mo_326941
import Mathlib

-- Problem: mo-326941
-- Upstream: https://mathoverflow.net/questions/326941
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.exists_der (S : Set ℂ) (hS : S.Countable) :
    ∃ (a : ℂ) (D : Derivation ℤ ℂ ℂ), (∀ s ∈ S, D s = 0) ∧ D a = 1 := by
  classical
  let R := Algebra.adjoin ℚ S
  haveI : Countable S := hS.to_subtype
  haveI hRc : Countable R := by
    have hc : Countable (MvPolynomial S ℚ) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact MvPolynomial.cardinalMk_le_max.trans (by simp)
    have h1 : (R : Set ℂ).Countable := by
      have h2 := Set.countable_range (MvPolynomial.aeval (R := ℚ) ((↑) : S → ℂ))
      have h3 : (R : Set ℂ) = Set.range (MvPolynomial.aeval (R := ℚ) ((↑) : S → ℂ)) := by
        change ((Algebra.adjoin ℚ S : Subalgebra ℚ ℂ) : Set ℂ) = _
        rw [Algebra.adjoin_eq_range]; rfl
      rw [h3]; exact h2
    exact h1.to_subtype
  obtain ⟨a, ha⟩ : ∃ a : ℂ, Transcendental R a := by
    by_contra h
    have h1 : {x : ℂ | IsAlgebraic R x} = Set.univ :=
      Set.eq_univ_of_forall fun x => by_contra fun hx => h ⟨x, hx⟩
    have h2 := Algebraic.countable R ℂ
    rw [h1] at h2
    exact not_countable_complex h2
  obtain ⟨t, hat, ht⟩ := exists_isTranscendenceBasis_superset (R := R) (s := {a})
    (algebraicIndependent_unique_type_iff.mpr ha)
  have hat' : a ∈ t := hat rfl
  letI : Algebra (MvPolynomial t R) ℂ :=
    (MvPolynomial.aeval (R := R) ((↑) : t → ℂ)).toRingHom.toAlgebra
  have hmap : ∀ x : MvPolynomial t R, algebraMap (MvPolynomial t R) ℂ x
    = MvPolynomial.aeval (R := R) ((↑) : t → ℂ) x := fun _ => rfl
  haveI : IsScalarTower R (MvPolynomial t R) ℂ := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [hmap, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C])
  have hinj : Function.Injective (algebraMap (MvPolynomial t R) ℂ) := ht.1
  haveI : FaithfulSMul (MvPolynomial t R) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI halg : Algebra.IsAlgebraic (MvPolynomial t R) ℂ := by
    have h1 := ht.isAlgebraic
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp, hz⟩ := h1.isAlgebraic z
    let e := ht.1.aevalEquiv
    refine ⟨p.map (e.symm : _ →+* MvPolynomial t R), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [Polynomial.aeval_def] at hz
      convert hz using 2
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.symm_apply_apply, hmap]
      exact (ht.1.algebraMap_aevalEquiv y).symm
  letI : Algebra (FractionRing (MvPolynomial t R)) ℂ := FractionRing.liftAlgebra _ ℂ
  haveI : IsScalarTower (MvPolynomial t R) (FractionRing (MvPolynomial t R)) ℂ :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial t R)) ℂ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t R)).mp halg
  haveI : CharZero (FractionRing (MvPolynomial t R)) :=
    (algebraMap (FractionRing (MvPolynomial t R)) ℂ).charZero
  haveI e1 : Algebra.FormallyEtale (FractionRing (MvPolynomial t R)) ℂ :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI e2 : Algebra.FormallyEtale (MvPolynomial t R) (FractionRing (MvPolynomial t R)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI e3 : Algebra.FormallyEtale (MvPolynomial t R) ℂ :=
    Algebra.FormallyEtale.comp _ (FractionRing (MvPolynomial t R)) _
  let d0 : Derivation R (MvPolynomial t R) ℂ :=
    MvPolynomial.mkDerivation R (fun i => if i = ⟨a, hat'⟩ then 1 else 0)
  let l := LinearMap.liftBaseChange ℂ d0.liftKaehlerDifferential
  let D : Derivation R ℂ ℂ := (l ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial t R) ℂ).symm.toLinearMap).compDer
      (KaehlerDifferential.D R ℂ)
  refine ⟨a, D.restrictScalars ℤ, fun s hs => ?_, ?_⟩
  · exact D.map_algebraMap ⟨s, Algebra.subset_adjoin hs⟩
  · have h1 : algebraMap (MvPolynomial t R) ℂ (MvPolynomial.X ⟨a, hat'⟩) = a := by
      rw [hmap, MvPolynomial.aeval_X]
    change l ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial t R) ℂ).symm
      (KaehlerDifferential.D R ℂ a)) = 1
    conv_lhs => rw [← h1]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    simp [l, d0, MvPolynomial.mkDerivation_X]

namespace OMA.Aux
open OMA.S_mo_326941 MvPolynomial

noncomputable def ev (c p : Fin 4 → ℂ) : ℂ := ∑ k, c k * p k

theorem ev_smul (c p : Fin 4 → ℂ) (a : ℂ) : ev c (a • p) = a * ev c p := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem eval_lin (c p : Fin 4 → ℂ) : eval p (linearForm c) = ev c p := by
  simp [linearForm, ev]

theorem pd_lin (c p : Fin 4 → ℂ) (k : Fin 4) : eval p (pderiv k (linearForm c)) = c k := by
  simp [linearForm, pderiv_X, Pi.single_apply]

theorem eval_fp {m : ℕ} (L : Fin m → (Fin 4 → ℂ)) (p : Fin 4 → ℂ) :
    eval p (formProd L) = ∏ i, ev (L i) p := by
  simp [formProd, eval_prod, eval_lin]

theorem grad_fp {m : ℕ} (L : Fin m → (Fin 4 → ℂ)) (p : Fin 4 → ℂ) (i : Fin m)
    (h : ev (L i) p = 0) (k : Fin 4) :
    eval p (pderiv k (formProd L)) = (∏ j ∈ Finset.univ.erase i, ev (L j) p) * L i k := by
  rw [formProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Derivation.leibniz]
  simp [eval_prod, eval_lin, pd_lin, h]

theorem hom_fp {m : ℕ} (L : Fin m → (Fin 4 → ℂ)) : (formProd L).IsHomogeneous m := by
  have h := IsHomogeneous.prod (Finset.univ : Finset (Fin m)) (fun i => linearForm (L i))
    (fun _ => 1) (fun i _ => by
      refine IsHomogeneous.sum _ _ _ fun k _ => ?_
      simpa using (isHomogeneous_C (Fin 4) (L i k)).mul (isHomogeneous_X ℂ k))
  simpa [formProd] using h

theorem der_fp (D : Derivation ℤ ℂ ℂ) {m : ℕ} (L : Fin m → (Fin 4 → ℂ))
    (hD : ∀ i k, D (L i k) = 0) (p : Fin 4 → ℂ) :
    D (eval p (formProd L)) = ∑ k, eval p (pderiv k (formProd L)) * D (p k) := by
  unfold formProd
  refine Finset.prod_induction (fun i => linearForm (L i))
    (fun f => D (eval p f) = ∑ k, eval p (pderiv k f) * D (p k)) ?_ ?_ ?_
  · intro f g hf hg
    simp only [map_mul, Derivation.leibniz, hf, hg, smul_eq_mul, map_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp
  · intro i _
    simp only [pd_lin, eval_lin, ev, map_sum, Derivation.leibniz, hD, smul_eq_mul, mul_zero,
      add_zero]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Z (W : ι → (Fin 4 → ℂ)) (p : Fin 4 → ℂ) : Finset ι := by
  classical exact Finset.univ.filter fun i => ev (W i) p = 0

theorem mem_Z (W : ι → (Fin 4 → ℂ)) (p : Fin 4 → ℂ) (i : ι) : i ∈ Z W p ↔ ev (W i) p = 0 := by
  simp [Z]

def GP (W : ι → (Fin 4 → ℂ)) : Prop :=
  ∀ s : Finset ι, s.card ≤ 4 → LinearIndependent ℂ (fun i : s => W i.1)

theorem card_Z {W : ι → (Fin 4 → ℂ)} (hW : GP W) {p : Fin 4 → ℂ} (hp : p ≠ 0) :
    (Z W p).card ≤ 3 := by
  by_contra h
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (Z W p).card by omega)
  have h1 := (hW s hc.le).span_eq_top_of_card_eq_finrank' (by simp [hc])
  have h2 : ∀ c : Fin 4 → ℂ, ev c p = 0 := by
    intro c
    have hc : c ∈ Submodule.span ℂ (Set.range fun i : s => W i.1) := by rw [h1]; trivial
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (mem_Z _ _ _).mp (hs i.2)
    | zero => simp [ev]
    | add x y _ _ hx hy =>
      have : ev (x + y) p = ev x p + ev y p := by
        simp [ev, add_mul, Finset.sum_add_distrib]
      rw [this, hx, hy, add_zero]
    | smul a x _ hx =>
      have : ev (a • x) p = a * ev x p := by
        simp [ev, Finset.mul_sum, mul_assoc]
      rw [this, hx, mul_zero]
  apply hp
  funext k
  simpa [ev, Pi.single_apply] using h2 (Pi.single k 1)

theorem line {W : ι → (Fin 4 → ℂ)} (hW : GP W) (s : Finset ι) (hs : s.card = 3) :
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (∀ i ∈ s, ev (W i) v = 0) ∧
      ∀ q, (∀ i ∈ s, ev (W i) q = 0) → ∃ c : ℂ, c • v = q := by
  let A : Matrix s (Fin 4) ℂ := Matrix.of fun i => W i.1
  have hr : A.rank = 3 := by
    have := LinearIndependent.rank_matrix (M := A) (hW s (by omega))
    simpa [hs] using this
  have hk : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 3 := hr
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have hm : ∀ q, q ∈ LinearMap.ker A.mulVecLin ↔ ∀ i ∈ s, ev (W i) q = 0 := by
    intro q
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, _root_.funext_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.mp hk
  refine ⟨v.1, fun h0 => hv (Subtype.ext h0), (hm _).mp v.2, fun q hq => ?_⟩
  obtain ⟨c, hc⟩ := h ⟨q, (hm q).mpr hq⟩
  exact ⟨c, congrArg Subtype.val hc⟩

abbrev PP := Projectivization ℂ (Fin 4 → ℂ)

theorem ex_pt {W : ι → (Fin 4 → ℂ)} (hW : GP W) (s : Finset ι) (hs : s.card = 3) :
    ∃ P : PP, Z W P.rep = s := by
  obtain ⟨v, hv, h1, -⟩ := line hW s hs
  refine ⟨Projectivization.mk ℂ v hv, ?_⟩
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    rw [mem_Z, ← ha]
    change ev (W i) ((a : ℂ) • v) = 0
    rw [ev_smul, h1 i hi, mul_zero]
  · rw [hs]; exact card_Z hW (Projectivization.rep_nonzero _)

theorem uniq_pt {W : ι → (Fin 4 → ℂ)} (hW : GP W) (P Q : PP) (hs : (Z W P.rep).card = 3)
    (h : Z W P.rep = Z W Q.rep) : P = Q := by
  obtain ⟨v, hv, -, h2⟩ := line hW _ hs
  obtain ⟨c, hc⟩ := h2 P.rep fun i hi => (mem_Z _ _ _).mp hi
  obtain ⟨d, hd⟩ := h2 Q.rep fun i hi => (mem_Z _ _ _).mp (h ▸ hi)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact Q.rep_nonzero (by rw [← hd, zero_smul])
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨c / d, by rw [← hd, ← hc, smul_smul, div_mul_cancel₀ _ hd0]⟩

theorem vander (t : ι → ℂ) (ht : Function.Injective t) :
    GP (fun i (k : Fin 4) => t i ^ (k : ℕ)) := by
  intro s hs
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t (j : s).1))
  have hdeg : Q.natDegree < 4 := by
    have h0 : Q.natDegree = (Finset.univ.erase i).card :=
      Polynomial.natDegree_finset_prod_X_sub_C_eq_card _ _
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i.1, i.2⟩
    rw [h0, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
    omega
  have h1 : ∑ j : s, g j * Q.eval (t j.1) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have h2 := congrFun hg ⟨k, Finset.mem_range.mp hk⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    calc _ = Q.coeff k * ∑ j : s, g j * t j.1 ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  rw [Finset.sum_eq_single i] at h1
  · refine (mul_eq_zero.mp h1).resolve_right ?_
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => ?_
    exact Finset.ne_of_mem_erase hj (Subtype.ext (ht h.symm))
  · intro j _ hj
    have : Q.eval (t j.1) = 0 := by
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (by simp)
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
end

variable {m n : ℕ}

def Good (s : Finset (Fin m ⊕ Fin n)) : Prop :=
  (s.toLeft.card = 2 ∧ s.toRight.card = 1) ∨ (s.toLeft.card = 1 ∧ s.toRight.card = 2)

theorem good_card {s : Finset (Fin m ⊕ Fin n)} (h : Good s) : s.card = 3 := by
  have := s.card_toLeft_add_card_toRight
  rcases h with h | h <;> omega

theorem triple_iff (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ)) (p : PP) :
    IsTripleNode M N p ↔ Good (Z (Sum.elim M N) p.rep) := by
  constructor
  · rintro ⟨s, -, h, h1, h2⟩
    have hs : Z (Sum.elim M N) p.rep = s := by
      ext t
      rw [mem_Z, ← eval_lin]
      exact ⟨fun h => by_contra fun h' => h2 t h' h, h1 t⟩
    rw [hs]
    rcases h with ⟨i, i', j, hne, rfl⟩ | ⟨i, j, j', hne, rfl⟩
    · left
      constructor
      · rw [Finset.card_eq_two]
        exact ⟨i, i', hne, by ext x; simp⟩
      · rw [Finset.card_eq_one]
        exact ⟨j, by ext x; simp⟩
    · right
      constructor
      · rw [Finset.card_eq_one]
        exact ⟨i, by ext x; simp⟩
      · rw [Finset.card_eq_two]
        exact ⟨j, j', hne, by ext x; simp⟩
  · intro h
    refine ⟨_, good_card h, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        obtain ⟨i, i', hne, hi⟩ := Finset.card_eq_two.mp h1
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h2
        refine ⟨i, i', j, hne, ?_⟩
        ext (x | x)
        · rw [← Finset.mem_toLeft, hi]; simp
        · rw [← Finset.mem_toRight, hj]; simp
      · right
        obtain ⟨j, j', hne, hj⟩ := Finset.card_eq_two.mp h2
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        refine ⟨i, j, j', hne, ?_⟩
        ext (x | x)
        · rw [← Finset.mem_toLeft, hi]; simp
        · rw [← Finset.mem_toRight, hj]; simp
    · rw [eval_lin]; exact (mem_Z _ _ _).mp ht
    · rw [eval_lin]; exact fun h => ht ((mem_Z _ _ _).mpr h)

theorem two_choose (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

theorem count (hm : 1 ≤ m) (hn : 1 ≤ n) : ∃ T : Finset (Finset (Fin m ⊕ Fin n)),
    (∀ s, s ∈ T ↔ Good s) ∧ 2 * T.card = m * n * (m + n - 2) := by
  classical
  let U : Finset (Finset (Fin m) × Finset (Fin n)) :=
    (Finset.powersetCard 2 Finset.univ ×ˢ Finset.powersetCard 1 Finset.univ) ∪
    (Finset.powersetCard 1 Finset.univ ×ˢ Finset.powersetCard 2 Finset.univ)
  refine ⟨U.image fun x => x.1.disjSum x.2, fun s => ?_, ?_⟩
  · simp only [Finset.mem_image, U, Finset.mem_union, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨A, B⟩, h, rfl⟩
      simpa [Good] using h
    · intro h
      exact ⟨(s.toLeft, s.toRight), h, Finset.toLeft_disjSum_toRight⟩
  · rw [Finset.card_image_of_injective, Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_one_right]
      have h1 := two_choose m
      have h2 := two_choose n
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have e : m + 1 + (n + 1) - 2 = m + n := by omega
      rw [e]
      simp only [Nat.add_sub_cancel] at h1 h2
      calc _ = (2 * (m+1).choose 2) * (n+1) + (m+1) * (2 * (n+1).choose 2) := by ring
        _ = _ := by rw [h1, h2]; ring
    · rw [Finset.disjoint_left]
      rintro ⟨A, B⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_powersetCard] at h1 h2
      omega
    · rintro ⟨A, B⟩ ⟨A', B'⟩ h
      have h1 := congrArg Finset.toLeft h
      have h2 := congrArg Finset.toRight h
      simp at h1 h2
      rw [h1, h2]

theorem ptset {M : Fin m → (Fin 4 → ℂ)} {N : Fin n → (Fin 4 → ℂ)} (hW : GP (Sum.elim M N))
    (hm : 1 ≤ m) (hn : 1 ≤ n) : ∃ S : Finset PP, 2 * S.card = m * n * (m + n - 2) ∧
      ∀ p, p ∈ S ↔ Good (Z (Sum.elim M N) p.rep) := by
  classical
  obtain ⟨T, hT, hc⟩ := count hm hn
  choose P hP using fun s : T => ex_pt hW s.1 (good_card ((hT _).mp s.2))
  refine ⟨Finset.univ.image P, ?_, fun p => ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe, hc]
    intro s t h
    apply Subtype.ext
    rw [← hP s, ← hP t, h]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      rw [hP]; exact (hT _).mp s.2
    · intro h
      refine ⟨⟨_, (hT _).mpr h⟩, ?_⟩
      have h1 := hP ⟨_, (hT _).mpr h⟩
      exact uniq_pt hW _ _ (by rw [h1]; exact good_card h) h1

theorem core {M : Fin m → (Fin 4 → ℂ)} {N : Fin n → (Fin 4 → ℂ)} (hW : GP (Sum.elim M N))
    {p : Fin 4 → ℂ} (hp : p ≠ 0) (hM : eval p (formProd M) = 0) (hN : eval p (formProd N) = 0) :
    ∃ (u v : Fin 4 → ℂ) (c d : ℂ), LinearIndependent ℂ ![u, v] ∧
      (∀ k, eval p (pderiv k (formProd M)) = c * u k) ∧
      (∀ k, eval p (pderiv k (formProd N)) = d * v k) ∧
      ¬ (c = 0 ∧ d = 0) ∧ (Good (Z (Sum.elim M N) p) ↔ c = 0 ∨ d = 0) := by
  classical
  rw [eval_fp, Finset.prod_eq_zero_iff] at hM hN
  obtain ⟨i, -, hi⟩ := hM
  obtain ⟨j, -, hj⟩ := hN
  have hc := card_Z hW hp
  rw [← Finset.card_toLeft_add_card_toRight] at hc
  have hi' : i ∈ (Z (Sum.elim M N) p).toLeft := by rw [Finset.mem_toLeft, mem_Z]; exact hi
  have hj' : j ∈ (Z (Sum.elim M N) p).toRight := by rw [Finset.mem_toRight, mem_Z]; exact hj
  have a1 := Finset.card_pos.mpr ⟨i, hi'⟩
  have b1 := Finset.card_pos.mpr ⟨j, hj'⟩
  have hC : (∏ x ∈ Finset.univ.erase i, ev (M x) p) = 0 ↔
      1 < (Z (Sum.elim M N) p).toLeft.card := by
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨x, hx, h0⟩
      exact Finset.one_lt_card.mpr ⟨x, by rw [Finset.mem_toLeft, mem_Z]; exact h0, i, hi',
        Finset.ne_of_mem_erase hx⟩
    · intro h
      obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne h i
      rw [Finset.mem_toLeft, mem_Z] at hx
      exact ⟨x, by simp [hne], hx⟩
  have hD : (∏ x ∈ Finset.univ.erase j, ev (N x) p) = 0 ↔
      1 < (Z (Sum.elim M N) p).toRight.card := by
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨x, hx, h0⟩
      exact Finset.one_lt_card.mpr ⟨x, by rw [Finset.mem_toRight, mem_Z]; exact h0, j, hj',
        Finset.ne_of_mem_erase hx⟩
    · intro h
      obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne h j
      rw [Finset.mem_toRight, mem_Z] at hx
      exact ⟨x, by simp [hne], hx⟩
  refine ⟨M i, N j, _, _, ?_, grad_fp M p i hi, grad_fp N p j hj, ?_, ?_⟩
  · have h := hW {Sum.inl i, Sum.inr j} (Finset.card_le_two.trans (by norm_num))
    let f : Fin 2 → ({Sum.inl i, Sum.inr j} : Finset (Fin m ⊕ Fin n)) :=
      ![⟨Sum.inl i, by simp⟩, ⟨Sum.inr j, by simp⟩]
    have hf : Function.Injective f := by
      intro a b hab
      have hab := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    convert h.comp f hf using 1
    funext a
    fin_cases a <;> rfl
  · rw [hC, hD]; omega
  · rw [hC, hD, Good]; omega

theorem gradcomb (α β : ℂ) (f g : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℂ) (k : Fin 4) :
    eval p (pderiv k (C α * f + C β * g)) = α * eval p (pderiv k f) + β * eval p (pderiv k g) := by
  simp [Derivation.leibniz]

theorem sing_iff {M : Fin m → (Fin 4 → ℂ)} {N : Fin n → (Fin 4 → ℂ)} (hW : GP (Sum.elim M N))
    (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) (p : PP) :
    SingularOnCurve (C α * formProd M + C β * formProd N) (C γ * formProd M + C δ * formProd N) p ↔
      Good (Z (Sum.elim M N) p.rep) := by
  have hz : (eval p.rep (C α * formProd M + C β * formProd N) = 0 ∧
      eval p.rep (C γ * formProd M + C δ * formProd N) = 0) ↔
      (eval p.rep (formProd M) = 0 ∧ eval p.rep (formProd N) = 0) := by
    simp only [map_add, map_mul, eval_C]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · apply (mul_eq_zero.mp _).resolve_left hdet
        linear_combination δ * h1 - β * h2
      · apply (mul_eq_zero.mp _).resolve_left hdet
        linear_combination α * h2 - γ * h1
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  unfold SingularOnCurve
  rw [← and_assoc, hz]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨u, v, c, d, huv, hu, hv, -, hg⟩ := core hW p.rep_nonzero h1 h2
    rw [hg]
    by_contra hcd
    rw [not_or] at hcd
    apply h3
    rw [LinearIndependent.pair_iff] at huv ⊢
    intro s t hst
    have h4 := huv (c * (s * α + t * γ)) (d * (s * β + t * δ)) (by
      funext k
      have := congrFun hst k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradcomb, hu, hv,
        Pi.zero_apply] at this ⊢
      linear_combination this)
    have h5 := (mul_eq_zero.mp h4.1).resolve_left hcd.1
    have h6 := (mul_eq_zero.mp h4.2).resolve_left hcd.2
    constructor
    · apply (mul_eq_zero.mp _).resolve_left hdet
      linear_combination δ * h5 - γ * h6
    · apply (mul_eq_zero.mp _).resolve_left hdet
      linear_combination α * h6 - β * h5
  · intro hG
    have h0 : eval p.rep (formProd M) = 0 ∧ eval p.rep (formProd N) = 0 := by
      have h1 : 0 < (Z (Sum.elim M N) p.rep).toLeft.card := by rcases hG with h | h <;> omega
      have h2 : 0 < (Z (Sum.elim M N) p.rep).toRight.card := by rcases hG with h | h <;> omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
      obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
      rw [Finset.mem_toLeft, mem_Z] at hi
      rw [Finset.mem_toRight, mem_Z] at hj
      rw [eval_fp, eval_fp]
      exact ⟨Finset.prod_eq_zero (Finset.mem_univ i) hi, Finset.prod_eq_zero (Finset.mem_univ j) hj⟩
    refine ⟨h0, fun hli => ?_⟩
    obtain ⟨u, v, c, d, huv, hu, hv, -, hg⟩ := core hW p.rep_nonzero h0.1 h0.2
    rw [LinearIndependent.pair_iff] at hli
    rcases hg.mp hG with h | h
    · have := hli δ (-β) (by
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradcomb, hu, hv, Pi.zero_apply, h]
        ring)
      apply hdet
      linear_combination α * this.1 + γ * this.2
    · have := hli γ (-α) (by
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradcomb, hu, hv, Pi.zero_apply, h]
        ring)
      apply hdet
      linear_combination (-δ) * this.2 - β * this.1

theorem smooth {M : Fin m → (Fin 4 → ℂ)} {N : Fin n → (Fin 4 → ℂ)} (hW : GP (Sum.elim M N))
    (D : Derivation ℤ ℂ ℂ) (hM : ∀ i k, D (M i k) = 0) (hN : ∀ i k, D (N i k) = 0)
    (a : ℂ) (ha : D a = 1) : SmoothHypersurface (C 1 * formProd M + C a * formProd N) := by
  intro p hp
  by_contra hcon
  have hg : ∀ k, eval p.rep (pderiv k (formProd M)) + a * eval p.rep (pderiv k (formProd N)) = 0 := by
    intro k
    have h := not_not.mp (not_exists.mp hcon k)
    rwa [gradcomb, one_mul] at h
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  simp only [map_add, map_mul, eval_C, one_mul] at hp
  have h1 := congrArg D hp
  rw [map_add, Derivation.leibniz, der_fp D M hM, der_fp D N hN, ha, map_zero] at h1
  simp only [smul_eq_mul, mul_one] at h1
  have h2 : ∑ k, eval p.rep (pderiv k (formProd M)) * D (p.rep k) +
      a * ∑ k, eval p.rep (pderiv k (formProd N)) * D (p.rep k) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by linear_combination D (p.rep k) * hg k
  have hN0 : eval p.rep (formProd N) = 0 := by linear_combination h1 - h2
  have hM0 : eval p.rep (formProd M) = 0 := by linear_combination hp - a * hN0
  obtain ⟨u, v, c, d, huv, hu, hv, hcd, -⟩ := core hW p.rep_nonzero hM0 hN0
  rw [LinearIndependent.pair_iff] at huv
  have h3 := huv c (a * d) (by
    funext k
    have := hg k
    rw [hu, hv] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination this)
  exact hcd ⟨h3.1, (mul_eq_zero.mp h3.2).resolve_left ha0⟩

theorem part1 (m n : ℕ) : ∃ (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ)),
    InGeneralPosition M N := by
  let t : Fin m ⊕ Fin n → ℂ := fun x => ((finSumFinEquiv x : Fin (m + n)) : ℕ)
  have ht : Function.Injective t := fun x y h =>
    finSumFinEquiv.injective (Fin.ext (Nat.cast_injective h))
  refine ⟨fun i k => t (Sum.inl i) ^ (k : ℕ), fun j k => t (Sum.inr j) ^ (k : ℕ), ?_⟩
  intro s hs
  convert vander t ht s hs using 2 with x
  rcases x with ⟨x | x, hx⟩ <;> rfl

theorem part2 (hm : 1 ≤ m) (hn : 1 ≤ n) (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ))
    (hW : InGeneralPosition M N) :
    (∀ p : PP, SingularOnCurve (formProd M) (formProd N) p ↔ IsTripleNode M N p) ∧
      ∃ S : Finset PP, 2 * S.card = m * n * (m + n - 2) ∧
        ∀ p, p ∈ S ↔ SingularOnCurve (formProd M) (formProd N) p := by
  have hs : ∀ p, SingularOnCurve (formProd M) (formProd N) p ↔
      Good (Z (Sum.elim M N) p.rep) := by
    intro p
    have := sing_iff (M := M) (N := N) hW 1 0 0 1 (by norm_num) p
    simpa only [C_1, C_0, one_mul, zero_mul, add_zero, zero_add] using this
  refine ⟨fun p => (hs p).trans (triple_iff M N p).symm, ?_⟩
  obtain ⟨S, h1, h2⟩ := ptset (M := M) (N := N) hW hm hn
  exact ⟨S, h1, fun p => (h2 p).trans (hs p).symm⟩

end OMA.Aux

open OMA.Aux OMA.S_mo_326941 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_326941.main := by
  refine ⟨part1, fun m n hm hn M N hW => part2 hm hn M N hW, fun l hl M N hW => ?_⟩
  obtain ⟨a, D, hD, ha⟩ := OMA.exists_der
    (Set.range (fun x : Fin l × Fin 4 => M x.1 x.2) ∪ Set.range (fun x : Fin l × Fin 4 => N x.1 x.2))
    ((Set.countable_range _).union (Set.countable_range _))
  have hM : ∀ i k, D (M i k) = 0 := fun i k => hD _ (Or.inl ⟨(i, k), rfl⟩)
  have hN : ∀ i k, D (N i k) = 0 := fun i k => hD _ (Or.inr ⟨(i, k), rfl⟩)
  have ha' : D (a + 1) = 1 := by rw [map_add, ha, Derivation.map_one_eq_zero, add_zero]
  have hs := sing_iff (M := M) (N := N) hW 1 a 1 (a + 1) (by ring_nf; norm_num)
  have hom : ∀ b : ℂ, (C 1 * formProd M + C b * formProd N).IsHomogeneous l := fun b => by
    refine IsHomogeneous.add ?_ ?_
    · simpa using (hom_fp M)
    · simpa using (isHomogeneous_C (Fin 4) b).mul (hom_fp N)
  have hsp : ∀ b : ℂ, (C 1 * formProd M + C b * formProd N) ∈
      Submodule.span ℂ ({formProd M, formProd N} : Set (MvPolynomial (Fin 4) ℂ)) := fun b => by
    rw [Submodule.mem_span_pair]
    exact ⟨1, b, by rw [smul_eq_C_mul, smul_eq_C_mul]⟩
  refine ⟨_, _, hom a, hom (a + 1), hsp a, hsp (a + 1), smooth hW D hM hN a ha,
    smooth hW D hM hN (a + 1) ha', fun p => ?_, fun p => (hs p).trans (triple_iff M N p).symm, ?_⟩
  · simp only [map_add, map_mul, eval_C, map_one, one_mul]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : eval p.rep (formProd N) = 0 := by linear_combination h2 - h1
      exact ⟨by linear_combination h1 - a * h3, h3⟩
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  · obtain ⟨S, h1, h2⟩ := ptset (M := M) (N := N) hW (by omega) (by omega)
    refine ⟨S, ?_, fun p => (h2 p).trans (hs p).symm⟩
    have e : l + l - 2 = 2 * (l - 1) := by omega
    rw [e] at h1
    have : 2 * S.card = 2 * (l ^ 2 * (l - 1)) := by rw [h1]; ring
    omega
