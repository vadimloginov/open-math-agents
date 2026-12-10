import OMAStatements.S_mo_426101
import Mathlib

-- Problem: mo-426101
-- Upstream: https://mathoverflow.net/questions/426101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_426101
open OMA.S_mo_426101
open RootPairing Module

variable {ι R M N : Type} [DecidableEq ι] [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

noncomputable def c (a : ι) (i : b.support) : ℤ :=
  b.toWeightBasisInt.repr (P.rootSpanMem ℤ a) i

omit [DecidableEq ι] in
lemma root_sum (a : ι) :
    P.root a = ∑ i : b.support, c b a i • P.root i := by
  have h := congrArg (fun x : P.rootSpan ℤ => (x : M))
    (b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ a))
  simpa [c, Submodule.coe_sum, Submodule.coe_smul] using h.symm

omit [DecidableEq ι] in
lemma c_sum {κ : Type} [Fintype κ] {a : ι} (f : κ → ℤ) (g : κ → ι)
    (h : P.root a = ∑ i, f i • P.root (g i)) (k : b.support) :
    c b a k = ∑ i, f i * c b (g i) k := by
  have hh : P.rootSpanMem ℤ a = ∑ i, f i • P.rootSpanMem ℤ (g i) := by
    apply Subtype.ext
    simpa [Submodule.coe_sum, Submodule.coe_smul] using h
  have he := congrArg (b.toWeightBasisInt.coord k) hh
  simp only [map_sum, map_smul, Basis.coord_apply, smul_eq_mul] at he
  exact he

lemma c_simple (i k : b.support) :
    c b i k = if i = k then 1 else 0 := by
  have h : P.rootSpanMem ℤ i = b.toWeightBasisInt i := by
    apply Subtype.ext
    simp
  rw [c, h, Basis.repr_self_apply]

lemma c_nonneg (a : ι) (ha : b.IsPos a) (k : b.support) : 0 ≤ c b a k := by
  obtain ⟨f, _, hf, he⟩ := b.exists_root_eq_sum_int a
  have hs : P.root a = ∑ i : b.support, f i • P.root i := by
    rw [b.support.sum_subtype (p := (· ∈ b.support)) (F := inferInstance) (by simp)] at he
    exact he
  have hc := c_sum b (fun i : b.support => f i) (fun i => (i : ι)) hs k
  simp only [c_simple] at hc
  rw [Finset.sum_eq_single k (by intro i _ hi; simp [hi]) (by simp)] at hc
  simp at hc
  rw [hc]
  rcases hf with hp | hn
  · exact hp.le k
  · rw [RootPairing.Base.isPos_iff, b.height_eq_sum he] at ha
    have hle : ∑ j ∈ b.support, f j ≤ 0 :=
      Finset.sum_nonpos (fun j _ => hn.le j)
    omega

omit [DecidableEq ι] in
lemma c_exists_ne_zero (a : ι) : ∃ i : b.support, c b a i ≠ 0 := by
  by_contra! h
  exact P.ne_zero a (by rw [root_sum b a]; simp [h])

lemma pos_of_c_nonneg (a : ι) (h : ∀ i, 0 ≤ c b a i) : b.IsPos a := by
  classical
  let f : ι → ℤ := fun i => if hi : i ∈ b.support then c b a ⟨i,hi⟩ else 0
  have he : P.root a = ∑ j ∈ b.support, f j • P.root j := by
    rw [b.support.sum_subtype (p := (· ∈ b.support)) (F := inferInstance) (by simp)]
    simpa [f] using root_sum b a
  rw [RootPairing.Base.isPos_iff, b.height_eq_sum he]
  apply Finset.sum_pos'
  · intro j hj
    simpa [f, hj] using h ⟨j,hj⟩
  · obtain ⟨i,hi⟩ := c_exists_ne_zero b a
    refine ⟨i, i.property, ?_⟩
    simpa [f, i.property] using (lt_of_le_of_ne (h i) (Ne.symm hi))

omit [DecidableEq ι] in
lemma levi_iff (K : Finset ι) (hK : K ⊆ b.support) (a : ι) :
    a ∈ leviRoots P K ↔ ∀ i : b.support, (i : ι) ∉ K → c b a i = 0 := by
  let S : Set b.support := {i | (i : ι) ∈ K}
  have him : (P.rootSpan ℤ).subtype '' (b.toWeightBasisInt '' S) = P.root '' (K : Set ι) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp⟩
    · rintro ⟨i,hi,rfl⟩
      have hi' : i ∈ b.support := hK hi
      refine ⟨b.toWeightBasisInt ⟨i,hi'⟩, ⟨⟨i,hi'⟩,hi,rfl⟩, ?_⟩
      simp
  have hm : a ∈ leviRoots P K ↔
      P.rootSpanMem ℤ a ∈ Submodule.span ℤ (b.toWeightBasisInt '' S) := by
    change P.root a ∈ Submodule.span ℤ (P.root '' (K : Set ι)) ↔ _
    rw [← him, ← Submodule.map_span, Submodule.mem_map]
    constructor
    · rintro ⟨x,hx,he⟩
      have he' : x = P.rootSpanMem ℤ a := Subtype.ext he
      simpa [he'] using hx
    · intro h
      exact ⟨P.rootSpanMem ℤ a, h, rfl⟩
  rw [hm, Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, S, Set.mem_ofPred_eq, c]
  exact ⟨fun h i hi => by_contra (fun hn => hi (h i hn)),
    fun h i hi => by_contra (fun hn => hi (h i hn))⟩

omit [DecidableEq ι] [CharZero R] in
lemma perm_cancel (w : P.weylGroup) (a : ι) :
    P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ a) = a := by
  change (P.weylGroupToPerm w * P.weylGroupToPerm w⁻¹) a = a
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

omit [DecidableEq ι] in
lemma perm_sum (w : P.weylGroup) (a : ι) :
    P.root (P.weylGroupToPerm w a) =
      ∑ i : b.support, c b a i • P.root (P.weylGroupToPerm w i) := by
  rw [← P.weylGroup_apply_root]
  conv_lhs => rw [root_sum b a]
  rw [Finset.smul_sum]
  simp_rw [smul_comm w (c b a _), P.weylGroup_apply_root]

omit [DecidableEq ι] in
lemma perm_c (w : P.weylGroup) (a : ι) (k : b.support) :
    c b (P.weylGroupToPerm w a) k =
      ∑ i : b.support, c b a i * c b (P.weylGroupToPerm w i) k :=
  c_sum b _ _ (perm_sum b w a) k

omit [DecidableEq ι] [CharZero R] in
lemma levi_neg (K : Finset ι) (a : ι) :
    letI := P.indexNeg; -a ∈ leviRoots P K ↔ a ∈ leviRoots P K := by
  let := P.indexNeg
  change P.root (-a) ∈ Submodule.span ℤ _ ↔ P.root a ∈ Submodule.span ℤ _
  simp

omit [DecidableEq ι] [CharZero R] in
lemma perm_neg (w : P.weylGroup) (a : ι) :
    letI := P.indexNeg
    P.weylGroupToPerm w (-a) = - P.weylGroupToPerm w a := by
  let := P.indexNeg
  apply P.root.injective
  have hr (i : ι) : P.root (-i) = -P.root i := by simp
  rw [hr, ← P.weylGroup_apply_root, hr, smul_neg, P.weylGroup_apply_root]


lemma term_nonneg (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup)
    (hw : ∀ i ∈ K, b.IsPos (P.weylGroupToPerm w i)) (a : ι)
    (ha : b.IsPos a) (hlev : a ∈ leviRoots P K) (i k : b.support) :
    0 ≤ c b a i * c b (P.weylGroupToPerm w i) k := by
  by_cases hi : (i : ι) ∈ K
  · exact mul_nonneg (c_nonneg b a ha i) (c_nonneg b _ (hw i hi) k)
  · rw [(levi_iff b K hK a).mp hlev i hi, zero_mul]

lemma perm_pos (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup)
    (hw : ∀ i ∈ K, b.IsPos (P.weylGroupToPerm w i)) (a : ι)
    (hlev : a ∈ leviRoots P K) :
    b.IsPos (P.weylGroupToPerm w a) ↔ b.IsPos a := by
  let := P.indexNeg
  have aux (a' : ι) (ha' : b.IsPos a') (hl : a' ∈ leviRoots P K) :
      b.IsPos (P.weylGroupToPerm w a') := by
    apply pos_of_c_nonneg b
    intro k
    rw [perm_c b]
    exact Finset.sum_nonneg (fun i _ => term_nonneg b K hK w hw a' ha' hl i k)
  refine ⟨fun ha => ?_, fun ha => aux a ha hlev⟩
  by_contra hn
  have hneg : b.IsPos (-a) := (RootPairing.Base.IsPos.neg_iff_not b a).2 hn
  have h := aux (-a) hneg ((levi_neg K a).2 hlev)
  rw [perm_neg] at h
  exact (RootPairing.Base.IsPos.neg_iff_not b _).1 h ha

lemma term_le_coord (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup)
    (hw : ∀ i ∈ K, b.IsPos (P.weylGroupToPerm w i)) (a : ι)
    (ha : b.IsPos a) (hlev : a ∈ leviRoots P K) (i k : b.support) :
    c b a i * c b (P.weylGroupToPerm w i) k ≤ c b (P.weylGroupToPerm w a) k := by
  rw [perm_c b w a k]
  exact Finset.single_le_sum (fun j _ => term_nonneg b K hK w hw a ha hlev j k)
    (Finset.mem_univ i)

lemma active_image_levi (K L : Finset ι) (hK : K ⊆ b.support) (hL : L ⊆ b.support)
    (w : P.weylGroup) (hw : ∀ i ∈ K, b.IsPos (P.weylGroupToPerm w i)) (a : ι)
    (ha : b.IsPos a) (hlev : a ∈ leviRoots P K)
    (hlev' : P.weylGroupToPerm w a ∈ leviRoots P L)
    (i : b.support) (hi : c b a i ≠ 0) :
    P.weylGroupToPerm w i ∈ leviRoots P L := by
  apply (levi_iff b L hL _).2
  intro k hk
  have hle := term_le_coord b K hK w hw a ha hlev i k
  rw [(levi_iff b L hL _).1 hlev' k hk] at hle
  have hge := term_nonneg b K hK w hw a ha hlev i k
  exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left hi

lemma preimage_simple (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup)
    (hw : ∀ i ∈ K, b.IsPos (P.weylGroupToPerm w i)) (a : ι)
    (ha : b.IsPos a) (hlev : a ∈ leviRoots P K) (k : b.support)
    (he : P.weylGroupToPerm w a = k) : a ∈ K := by
  obtain ⟨i, hi⟩ := c_exists_ne_zero b a
  have hiK : (i : ι) ∈ K := by
    by_contra h
    exact hi ((levi_iff b K hK a).1 hlev i h)
  have hci : 1 ≤ c b a i := by
    have := c_nonneg b a ha i
    omega
  have hzero (j : b.support) (hj : j ≠ k) : c b (P.weylGroupToPerm w i) j = 0 := by
    have hle := term_le_coord b K hK w hw a ha hlev i j
    rw [he, c_simple, if_neg (Ne.symm hj)] at hle
    have hge := term_nonneg b K hK w hw a ha hlev i j
    exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left hi
  have hkne : c b (P.weylGroupToPerm w i) k ≠ 0 := by
    obtain ⟨j,hj⟩ := c_exists_ne_zero b (P.weylGroupToPerm w i)
    by_contra hn
    by_cases hjk : j = k
    · exact hj (hjk ▸ hn)
    · exact hj (hzero j hjk)
  have hkpos : 1 ≤ c b (P.weylGroupToPerm w i) k := by
    have := c_nonneg b _ (hw i hiK) k
    omega
  have hle := term_le_coord b K hK w hw a ha hlev i k
  rw [he, c_simple, if_pos rfl] at hle
  have hkone : c b (P.weylGroupToPerm w i) k = 1 := by
    have h := mul_le_mul_of_nonneg_right hci (by omega : 0 ≤ c b (P.weylGroupToPerm w i) k)
    rw [one_mul] at h
    omega
  have hcoords (j : b.support) : c b (P.weylGroupToPerm w i) j = c b k j := by
    by_cases hj : j = k
    · subst j
      rw [hkone, c_simple, if_pos rfl]
    · rw [hzero j hj, c_simple, if_neg (Ne.symm hj)]
  have hroot : P.weylGroupToPerm w i = (k : ι) := by
    apply P.root.injective
    rw [root_sum b (P.weylGroupToPerm w i), root_sum b (k : ι)]
    simp_rw [hcoords]
  have hai : a = (i : ι) := (P.weylGroupToPerm w).injective (he.trans hroot.symm)
  simpa [hai] using hiK

omit [DecidableEq ι] [CharZero R] in
lemma mem_intersect (I J : Finset ι) (w : P.weylGroup) (a : ι) :
    a ∈ intersectType P I J w ↔ a ∈ I ∧ P.weylGroupToPerm w⁻¹ a ∈ J := by
  classical
  simp [intersectType]

omit [DecidableEq ι] [CharZero R] in
lemma intersect_subset (I J : Finset ι) (w : P.weylGroup) :
    intersectType P I J w ⊆ I := by
  intro i hi
  exact ((mem_intersect I J w i).1 hi).1

lemma levi_intersect (I J : Finset ι) (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    (w : P.weylGroup) (hw : IsDoubleReduced b I J w) (a : ι) :
    (a ∈ leviRoots P I ∧ P.weylGroupToPerm w⁻¹ a ∈ leviRoots P J) ↔
      a ∈ leviRoots P (intersectType P I J w) := by
  let := P.indexNeg
  have hK : intersectType P I J w ⊆ b.support := (intersect_subset I J w).trans hI
  have aux (a' : ι) (ha : b.IsPos a') (h₁ : a' ∈ leviRoots P I)
      (h₂ : P.weylGroupToPerm w⁻¹ a' ∈ leviRoots P J) :
      a' ∈ leviRoots P (intersectType P I J w) := by
    apply (levi_iff b _ hK _).2
    intro i hi
    by_contra hci
    have hiI : (i : ι) ∈ I := by
      by_contra h
      exact hci ((levi_iff b I hI a').1 h₁ i h)
    have him := active_image_levi b I J hI hJ w⁻¹ hw.1 a' ha h₁ h₂ i hci
    have hij := preimage_simple b J hJ w hw.2 _ (hw.1 i hiI) him i (perm_cancel w i)
    exact hi ((mem_intersect I J w i).2 ⟨hiI,hij⟩)
  constructor
  · rintro ⟨h₁,h₂⟩
    by_cases ha : b.IsPos a
    · exact aux a ha h₁ h₂
    · have hneg := (RootPairing.Base.IsPos.neg_iff_not b a).2 ha
      have hn₁ := (levi_neg I a).2 h₁
      have hn₂ : P.weylGroupToPerm w⁻¹ (-a) ∈ leviRoots P J := by
        rw [perm_neg]
        exact (levi_neg J _).2 h₂
      exact (levi_neg _ a).1 (aux (-a) hneg hn₁ hn₂)
  · intro h
    constructor
    · apply (levi_iff b I hI a).2
      intro i hi
      exact (levi_iff b _ hK a).1 h i (fun hk => hi (intersect_subset I J w hk))
    · change P.root (P.weylGroupToPerm w⁻¹ a) ∈ Submodule.span ℤ _
      rw [perm_sum b]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : (i : ι) ∈ intersectType P I J w
      · apply Submodule.smul_mem
        exact Submodule.subset_span ⟨_, ((mem_intersect I J w i).1 hi).2, rfl⟩
      · rw [(levi_iff b _ hK a).1 h i hi, zero_smul]
        exact Submodule.zero_mem _


section Counting
variable [Fintype ι]

noncomputable def count (p : ι → Prop) : ℕ :=
  letI := Classical.decPred p
  (Finset.univ.filter p).card

omit [DecidableEq ι] in
lemma count_congr (p q : ι → Prop) (h : ∀ i, p i ↔ q i) :
    count p = count q := by
  have he : p = q := funext (fun i => propext (h i))
  rw [he]

omit [DecidableEq ι] in
lemma count_union (p q : ι → Prop) (h : ∀ i, ¬ (p i ∧ q i)) :
    count (fun i => p i ∨ q i) = count p + count q := by
  classical
  unfold count
  have hh : @Finset.filter ι (fun i => p i ∨ q i) (Classical.decPred _) Finset.univ =
      @Finset.filter ι p (Classical.decPred _) Finset.univ ∪
      @Finset.filter ι q (Classical.decPred _) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [hh]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro i hp hq
  exact h i ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩

omit [DecidableEq ι] in
lemma count_union_le (p q : ι → Prop) :
    count (fun i => p i ∨ q i) ≤ count p + count q := by
  classical
  unfold count
  have hh : @Finset.filter ι (fun i => p i ∨ q i) (Classical.decPred _) Finset.univ =
      @Finset.filter ι p (Classical.decPred _) Finset.univ ∪
      @Finset.filter ι q (Classical.decPred _) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [hh]
  exact Finset.card_union_le _ _

omit [DecidableEq ι] in
lemma count_bijection (p q : ι → Prop) (f g : ι → ι)
    (h₁ : ∀ i, p i → q (f i)) (h₂ : ∀ i, q i → p (g i))
    (h₃ : ∀ i, g (f i) = i) (h₄ : ∀ i, f (g i) = i) :
    count p = count q := by
  classical
  unfold count
  apply Finset.card_bij' (fun i _ => f i) (fun i _ => g i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h₁ i hi
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h₂ i hi
  · intro i _
    exact h₃ i
  · intro i _
    exact h₄ i

omit [DecidableEq ι] in
lemma flag_formula (K : Finset ι) :
    flagDim b K + (posLeviFinset b K).card = (posRootFinset b).card := by
  let := P.indexNeg
  have h₁ : flagDim b K = count (fun a => ¬ b.IsPos a ∧ a ∉ leviRoots P K) := by
    change count (fun a => a ∉ parabolicRoots b K) = _
    apply count_congr
    intro a
    change ¬ (b.IsPos a ∨ a ∈ leviRoots P K) ↔ _
    tauto
  have h₂ : count (fun a => ¬ b.IsPos a ∧ a ∉ leviRoots P K) =
      count (fun a => b.IsPos a ∧ a ∉ leviRoots P K) := by
    apply count_bijection _ _ Neg.neg Neg.neg
    · intro a ha
      exact ⟨(RootPairing.Base.IsPos.neg_iff_not b a).2 ha.1,
        fun hl => ha.2 ((levi_neg K a).1 hl)⟩
    · intro a ha
      exact ⟨fun hp => (RootPairing.Base.IsPos.neg_iff_not b a).1 hp ha.1,
        fun hl => ha.2 ((levi_neg K a).1 hl)⟩
    · exact neg_neg
    · exact neg_neg
  rw [h₁, h₂]
  change count (fun a => b.IsPos a ∧ a ∉ leviRoots P K) +
    count (fun a => b.IsPos a ∧ a ∈ leviRoots P K) = count b.IsPos
  rw [← count_union]
  · apply count_congr
    intro a
    by_cases h : a ∈ leviRoots P K <;> simp [h]
  · intro a
    tauto

lemma orbit_formula (I J : Finset ι) (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    (w : P.weylGroup) (hw : IsDoubleReduced b I J w) :
    orbitDim b I J w = weylLength b w + flagDim b (intersectType P I J w) := by
  have he : ∀ a : ι, a ∈ leviRoots P I →
      (b.IsPos (P.weylGroupToPerm w⁻¹ a) ↔ b.IsPos a) :=
    fun a ha => perm_pos b I hI w⁻¹ hw.1 a ha
  have he' : ∀ a : ι, P.weylGroupToPerm w⁻¹ a ∈ leviRoots P J →
      (b.IsPos a ↔ b.IsPos (P.weylGroupToPerm w⁻¹ a)) := by
    intro a ha
    have hh := perm_pos b J hJ w hw.2 _ ha
    rw [perm_cancel] at hh
    exact hh
  change count (fun a => ¬ (a ∈ parabolicRoots b I ∧
    P.weylGroupToPerm w⁻¹ a ∈ parabolicRoots b J)) =
      count (fun a => b.IsPos a ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ a)) +
      count (fun a => a ∉ parabolicRoots b (intersectType P I J w))
  rw [← count_union]
  · apply count_congr
    intro a
    change ¬ ((b.IsPos a ∨ a ∈ leviRoots P I) ∧
      (b.IsPos (P.weylGroupToPerm w⁻¹ a) ∨ P.weylGroupToPerm w⁻¹ a ∈ leviRoots P J)) ↔
      (b.IsPos a ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ a)) ∨
      ¬ (b.IsPos a ∨ a ∈ leviRoots P (intersectType P I J w))
    rw [← levi_intersect b I J hI hJ w hw]
    specialize he a
    specialize he' a
    tauto
  · intro a
    change ¬ ((b.IsPos a ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ a)) ∧
      ¬ (b.IsPos a ∨ a ∈ leviRoots P (intersectType P I J w)))
    tauto

omit [DecidableEq ι] in
lemma orbit_upper (I J : Finset ι) (w : P.weylGroup) :
    orbitDim b I J w ≤ flagDim b I + flagDim b J := by
  change count (fun a => ¬ (a ∈ parabolicRoots b I ∧
    P.weylGroupToPerm w⁻¹ a ∈ parabolicRoots b J)) ≤
      count (fun a => a ∉ parabolicRoots b I) + count (fun a => a ∉ parabolicRoots b J)
  have he : count (fun a => P.weylGroupToPerm w⁻¹ a ∉ parabolicRoots b J) =
      count (fun a => a ∉ parabolicRoots b J) := by
    apply count_bijection _ _ (P.weylGroupToPerm w⁻¹) (P.weylGroupToPerm w)
    · intro i hi
      exact hi
    · intro i hi
      have h := perm_cancel w⁻¹ i
      rw [inv_inv] at h
      change P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w i) ∉ parabolicRoots b J
      rwa [h]
    · exact perm_cancel w
    · intro i
      simpa only [inv_inv] using perm_cancel w⁻¹ i
  rw [← he]
  have hc : count (fun a => ¬ (a ∈ parabolicRoots b I ∧
    P.weylGroupToPerm w⁻¹ a ∈ parabolicRoots b J)) =
      count (fun a => a ∉ parabolicRoots b I ∨
        P.weylGroupToPerm w⁻¹ a ∉ parabolicRoots b J) := by
    apply count_congr
    intro a
    tauto
  rw [hc]
  exact count_union_le _ _



omit [DecidableEq ι] [Fintype ι] in
lemma empty_levi (a : ι) : a ∉ leviRoots P ∅ := by
  change P.root a ∉ Submodule.span ℤ (P.root '' (∅ : Finset ι))
  simpa using P.ne_zero a

omit [DecidableEq ι] [Fintype ι] [CharZero R] in
lemma empty_intersect (w : P.weylGroup) : intersectType P ∅ ∅ w = ∅ := by
  ext a
  simp [mem_intersect]

omit [DecidableEq ι] [Fintype ι] [CharZero R] in
lemma one_perm (a : ι) : P.weylGroupToPerm 1 a = a := by
  rw [map_one]
  rfl

omit [Fintype ι] [CharZero R] in
lemma one_intersect (I J : Finset ι) : intersectType P I J 1 = I ∩ J := by
  ext a
  rw [mem_intersect, inv_one, one_perm, Finset.mem_inter]
  
omit [DecidableEq ι] [Fintype ι] in
lemma one_reduced (I J : Finset ι) (hI : I ⊆ b.support) (hJ : J ⊆ b.support) :
    IsDoubleReduced b I J 1 := by
  constructor
  · intro a ha
    rw [inv_one, one_perm]
    exact b.isPos_of_mem_support (hI ha)
  · intro a ha
    rw [one_perm]
    exact b.isPos_of_mem_support (hJ ha)

omit [DecidableEq ι] in
lemma one_length : weylLength b 1 = 0 := by
  change count (fun a => b.IsPos a ∧ ¬ b.IsPos (P.weylGroupToPerm (1 : P.weylGroup)⁻¹ a)) = 0
  unfold count
  simp only [inv_one, one_perm, and_not_self, Finset.filter_false, Finset.card_empty]

end Counting
end OMA.Aux_mo_426101

open OMA.S_mo_426101 OMA.Aux_mo_426101 in
theorem OMA.solution : type_of% @OMA.S_mo_426101.main := by
  intro ι R M N _ _ _ _ _ _ _ _ P b I J hI hJ
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have h := orbit_formula b I J hI hJ w hw
    have hf := flag_formula b (intersectType P I J w)
    refine ⟨levi_intersect b I J hI hJ w hw, h, ?_, ?_, orbit_upper b I J w⟩
    · omega
    · omega
  · intro w
    have hw : IsDoubleReduced b ∅ ∅ w := by simp [IsDoubleReduced]
    refine ⟨hw, ?_⟩
    have hf := orbit_formula b ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) w hw
    rw [empty_intersect] at hf
    have he := flag_formula b ∅
    have hz : (posLeviFinset b ∅).card = 0 := by
      change count (fun a => b.IsPos a ∧ a ∈ leviRoots P ∅) = 0
      have hh : count (fun a => b.IsPos a ∧ a ∈ leviRoots P ∅) =
          count (fun _ : ι => False) := by
        apply count_congr
        intro a
        simp [empty_levi]
      rw [hh]
      simp [count]
    omega
  · have hw := one_reduced b I J hI hJ
    have hl := one_length b
    have hf := orbit_formula b I J hI hJ 1 hw
    rw [hl, one_intersect, zero_add] at hf
    exact ⟨hw, hl, hf⟩
