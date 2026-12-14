import OMAStatements.S_mo_403982
import Mathlib

-- Problem: mo-403982
-- Upstream: https://mathoverflow.net/questions/403982
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_403982 IsLocalRing
namespace OMA.Aux_mo_403982

variable (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M]

lemma oneRes (r : R) : r • (1 : ResidueField R) = residue R r := by
  change residue R r * 1 = _
  exact mul_one _

lemma inj : Function.Injective (evalMap R M) := by
  intro f g h
  change f 1 = g 1 at h
  ext a
  obtain ⟨r, rfl⟩ := residue_surjective a
  rw [← oneRes, map_smul, map_smul, h]

lemma ran : LinearMap.range (evalMap R M) = socle R M := by
  ext m
  constructor
  · rintro ⟨f, rfl⟩ r hr
    change r • f 1 = _
    rw [← map_smul, oneRes, (residue_eq_zero_iff r).mpr hr, map_zero]
  · intro hm
    let l : R →ₗ[R] M := (LinearMap.id : R →ₗ[R] R).smulRight m
    have hl : maximalIdeal R ≤ l.ker := fun r hr => hm r hr
    refine ⟨(maximalIdeal R).liftQ l hl, ?_⟩
    change (1 : R) • m = m
    exact one_smul _ _

lemma incl : socle R M ≤ localCohomZero R M := by
  intro m hm
  exact ⟨1, by rw [pow_one]; exact hm⟩

lemma resEnd :
    Nonempty ((ResidueField R →ₗ[R] ResidueField R) ≃+* ResidueField R) ∧
    Function.Bijective (evalMap R (ResidueField R)) := by
  have h : Function.Bijective (evalMap R (ResidueField R)) := by
    refine ⟨inj _ _, fun a => ?_⟩
    change a ∈ LinearMap.range _
    rw [ran]
    intro r hr
    change residue R r * a = 0
    rw [(residue_eq_zero_iff r).mpr hr, zero_mul]
  let e : (ResidueField R →ₗ[R] ResidueField R) →+* ResidueField R :=
    { (evalMap R (ResidueField R)).toAddMonoidHom with
      map_one' := rfl
      map_mul' := by
        intro f g
        change f (g 1) = f 1 * g 1
        obtain ⟨r, hr⟩ := residue_surjective (g 1)
        rw [← hr, ← oneRes, map_smul, oneRes, mul_comm]
        rfl }
  exact ⟨⟨RingEquiv.ofBijective e h⟩, h⟩

variable {d : ℕ}

lemma signErase (s : Finset (Fin d)) (i j : Fin d) (hi : i ∈ s) (h : i < j) :
    koszulSign i s * koszulSign j (s.erase i) =
    -(koszulSign j s * koszulSign i (s.erase j)) := by
  unfold koszulSign
  rw [Finset.filter_erase, Finset.filter_erase,
    Finset.erase_eq_of_notMem (show j ∉ s.filter (· < i) by simp [not_lt.mpr h.le])]
  have hc := Finset.card_erase_add_one (show i ∈ s.filter (· < j) from Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [← hc, pow_succ]
  ring

omit [IsLocalRing R] in
lemma codApp (x : Fin d → R) (p : ℕ) (f : KoszulCochain d M p)
    (I : {s : Finset (Fin d) // s.card = p+1}) :
    koszulCodiff x M p f I = ∑ i ∈ I.val.attach,
      koszulSign i.val I.val • (x i.val • f ⟨I.val.erase i.val, by
        rw [Finset.card_erase_of_mem i.property,I.property]; rfl⟩) := rfl

omit [IsLocalRing R] in
lemma square (x : Fin d → R) (p : ℕ) (f : KoszulCochain d M p) :
    koszulCodiff x M (p + 1) (koszulCodiff x M p f) = 0 := by
  funext I
  let A := (i : ↥I.val) × ↥(I.val.erase i.val)
  let swap : A → A := fun ⟨i,j⟩ =>
    ⟨⟨j, (Finset.mem_erase.mp j.property).2⟩,
      ⟨i, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp j.property).1.symm,i.property⟩⟩⟩
  simp only [codApp, Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => swap a) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    have hj := Finset.mem_erase.mp j.property
    have hs : koszulSign i.val I.val * koszulSign j.val (I.val.erase i.val) =
        -(koszulSign j.val I.val * koszulSign i.val (I.val.erase j.val)) := by
      rcases lt_or_gt_of_ne hj.1 with h|h
      · rw [signErase _ _ _ hj.2 h, neg_neg]
      · exact signErase _ _ _ i.property h
    dsimp only [swap]
    rw [smul_comm (x i.val) (koszulSign _ _), smul_comm (x j.val) (koszulSign _ _),
      ← mul_smul, ← mul_smul (koszulSign j.val I.val), hs, neg_smul, smul_comm (x i.val) (x j.val)]
    apply neg_add_eq_zero.mpr
    congr 4
    exact Subtype.ext Finset.erase_right_comm
  · rintro ⟨i,j⟩ _ _ he
    exact (Finset.mem_erase.mp j.property).1 (congrArg (fun a : A => a.1.val) he)
  · intro a _
    simp
  · rintro ⟨i,j⟩ _
    rfl

omit [IsLocalRing R] in
lemma direct (B ι : Type) [Fintype B] [DecidableEq ι]
    (N : ι → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Nonempty ((Π₀ i : ι, B → N i) ≃ₗ[R] (B → Π₀ i : ι, N i)) := by
  classical
  let l : (Π₀ i : ι, B → N i) →ₗ[R] (B → Π₀ i : ι, N i) :=
    { toFun := fun f b => DFinsupp.mapRange (fun _ g => g b) (fun _ => rfl) f
      map_add' := by intros; funext b; ext i; rfl
      map_smul' := by intros; funext b; ext i; rfl }
  refine ⟨LinearEquiv.ofBijective l ⟨?_, ?_⟩⟩
  · intro f g h
    ext i b
    exact congrArg (fun z : B → Π₀ i : ι, N i => z b i) h
  · intro f
    let s := Finset.univ.biUnion fun b => (f b).support
    refine ⟨DFinsupp.mk s (fun i b => f b i.val), ?_⟩
    funext b
    ext i
    change (DFinsupp.mk (β := fun i => B → N i) s (fun j a => f a j.val)) i b = _
    rw [DFinsupp.mk_apply]
    split
    · rfl
    · rename_i h
      exact Eq.symm (by
        by_contra hn
        exact h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,DFinsupp.mem_support_iff.mpr hn⟩))

omit [IsLocalRing R] in
lemma singleApp (x : Fin d → R) (f : KoszulCochain d M 0) (i : Fin d) :
    koszulCodiff x M 0 f ⟨{i},rfl⟩ = x i • f ⟨∅,rfl⟩ := by
  rw [codApp]
  have he : ({i} : Finset (Fin d)).attach = {⟨i,by simp⟩} := by
    ext a
    simp [Subtype.ext_iff, Finset.mem_singleton.mp a.property]
  rw [he, Finset.sum_singleton]
  simp [koszulSign, Finset.filter_singleton]

lemma kernel (x : Fin d → R) (hx : maximalIdeal R = Ideal.span (Set.range x)) :
    LinearMap.ker (koszulCodiff x M 0) =
        Submodule.comap (LinearMap.proj (R := R) (φ := fun _ : { I : Finset (Fin d) // I.card = 0 } => M)
          ⟨∅, Finset.card_empty⟩) (socle R M) := by
  ext f
  change koszulCodiff x M 0 f = 0 ↔ ∀ r ∈ maximalIdeal R, r • f ⟨∅,rfl⟩ = 0
  rw [hx]
  constructor
  · intro h
    let l := (LinearMap.id : R →ₗ[R] R).smulRight (f ⟨∅,rfl⟩)
    change Ideal.span (Set.range x) ≤ l.ker
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change x i • f ⟨∅,rfl⟩ = 0
    rw [← singleApp, h]
    rfl
  · intro h
    funext I
    obtain ⟨s,hs⟩ := I
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    rw [singleApp]
    exact h _ (Ideal.subset_span (Set.mem_range_self i))

variable (k : Type) [Field k]
abbrev D := OMA.S_mo_403982.DualNum k
def eps : D k := ⟨0,1⟩

lemma epsmul (a : D k) : eps k * a = ⟨0,a.re⟩ :=
  congrArg₂ OMA.S_mo_403982.DualNum.mk (zero_mul _) (by
    change 0 * a.im + 1 * a.re = a.re
    simp)

lemma epsSq : eps k ^ 2 = 0 := by rw [sq, epsmul]; rfl

lemma spanE (a : D k) : a ∈ Ideal.span {eps k} ↔ a.re = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b,rfl⟩
    rw [epsmul]
  · intro h
    refine ⟨⟨a.im,0⟩, ?_⟩
    rw [epsmul]
    cases a
    exact congrArg₂ OMA.S_mo_403982.DualNum.mk h rfl

lemma maxE : maximalIdeal (D k) = Ideal.span {eps k} := by
  apply le_antisymm
  · intro a ha
    rw [spanE]
    by_contra h
    apply (show ¬ IsUnit a from ha)
    refine IsUnit.of_mul_eq_one ⟨a.re⁻¹, -(a.im * (a.re⁻¹ * a.re⁻¹))⟩ ?_
    refine congrArg₂ OMA.S_mo_403982.DualNum.mk (mul_inv_cancel₀ h) ?_
    calc a.re * -(a.im * (a.re⁻¹ * a.re⁻¹)) + a.im * a.re⁻¹
        = -(a.re * a.re⁻¹) * (a.im * a.re⁻¹) + a.im * a.re⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ h]; ring
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = eps k)
    apply (residue_eq_zero_iff _).mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [← map_pow, epsSq, map_zero]

lemma annE (a : D k) : eps k * a = 0 ↔ a.re = 0 := by
  rw [epsmul]
  exact ⟨fun h => congrArg OMA.S_mo_403982.DualNum.im h,
    fun h => congrArg₂ OMA.S_mo_403982.DualNum.mk rfl h⟩

lemma socE : socle (D k) (D k) = Ideal.span {eps k} := by
  ext a
  rw [spanE, ← annE]
  constructor
  · intro h
    exact h _ (by rw [maxE]; exact Ideal.subset_span (by simp))
  · intro h r hr
    rw [maxE, Ideal.mem_span_singleton] at hr
    obtain ⟨b,rfl⟩ := hr
    change eps k * b * a = 0
    rw [mul_comm _ b, mul_assoc,h,mul_zero]

lemma dimD : Module.finrank k (D k) = 2 := by
  let e : D k ≃ₗ[k] k × k :=
    { toFun := fun a => (a.re,a.im)
      invFun := fun a => ⟨a.1,a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]
  simp

lemma dimHom : Module.finrank k (ResidueField (D k) →ₗ[D k] D k) = 1 := by
  let l : (ResidueField (D k) →ₗ[D k] D k) →ₗ[k] k :=
    { toFun := fun f => (f 1).im
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz (f : ResidueField (D k) →ₗ[D k] D k) : (f 1).re = 0 := by
    rw [← spanE, ← socE, ← ran]
    exact ⟨f,rfl⟩
  have hb : Function.Bijective l := by
    constructor
    · intro f g h
      apply inj (D k) (D k)
      exact congrArg₂ OMA.S_mo_403982.DualNum.mk ((hz f).trans (hz g).symm) h
    · intro c
      have hm : (⟨0,c⟩ : D k) ∈ LinearMap.range (evalMap (D k) (D k)) := by
        rw [ran,socE,spanE]
      obtain ⟨f,h⟩ := hm
      exact ⟨f,congrArg OMA.S_mo_403982.DualNum.im h⟩
  rw [(LinearEquiv.ofBijective l hb).finrank_eq, Module.finrank_self]

lemma dimRes : Module.finrank k (ResidueField (D k)) = 1 := by
  let l : k →ₗ[k] ResidueField (D k) :=
    (LinearMap.id : k →ₗ[k] k).smulRight 1
  have hl (c : k) : l c = residue (D k) ⟨c,0⟩ := by
    change c • (1 : ResidueField (D k)) = _
    rw [Algebra.smul_def, mul_one]
    rfl
  have hb : Function.Bijective l := by
    constructor
    · intro a b h
      rw [hl,hl,← sub_eq_zero,← map_sub,residue_eq_zero_iff,maxE,spanE] at h
      exact sub_eq_zero.mp h
    · intro a
      obtain ⟨b,rfl⟩ := residue_surjective a
      refine ⟨b.re, ?_⟩
      rw [hl,← sub_eq_zero,← map_sub,residue_eq_zero_iff,maxE,spanE]
      exact sub_self _
  rw [← (LinearEquiv.ofBijective l hb).finrank_eq, Module.finrank_self]

end OMA.Aux_mo_403982
open OMA.Aux_mo_403982

theorem OMA.solution : type_of% @OMA.S_mo_403982.main := by
  refine ⟨?_, fun R _ _ => resEnd R, fun _ R _ _ x M _ _ => square R M x,
    ?_, fun _ R _ _ x M _ _ => kernel R M x, ?_, ?_, ?_, ?_⟩
  · intro R _ _ M _ _
    refine ⟨incl R M, inj R M, ran R M, ?_, ?_⟩
    · intro f
      apply incl
      rw [← ran]
      exact ⟨f,rfl⟩
    · constructor
      · intro h
        apply le_antisymm _ (incl R M)
        rw [← ran]
        exact fun x hx => h x hx
      · intro h x hx
        rw [h, ← ran] at hx
        exact hx
  · intro d R _ _ x hx
    have hc (p : ℕ) : Module.finrank (ResidueField R)
        (KoszulCochain d (ResidueField R) p) = Nat.choose d p := by
      unfold KoszulCochain
      rw [Module.finrank_pi, Fintype.card_finset_len, Fintype.card_fin]
    refine ⟨?_,hc,?_⟩
    · intro p f
      funext I
      rw [codApp]
      apply Finset.sum_eq_zero
      intro i _
      have hz (a : ResidueField R) : x i.val • a = 0 := by
        change residue R (x i.val) * a = 0
        rw [(residue_eq_zero_iff _).mpr (hx _), zero_mul]
      rw [hz,smul_zero]
    · simp only [hc]
      exact Nat.sum_range_choose d
  · intro d p R ι _ _ N _ _
    exact direct R {s : Finset (Fin d) // s.card = p} ι N
  · intro R _ _ h M _ _
    have hs (m : M) : m ∈ socle R M := by
      intro r hr
      rw [h,Ideal.mem_bot] at hr
      rw [hr,zero_smul]
    refine ⟨top_unique fun m _ => incl R M (hs m), inj R M, fun m => ?_⟩
    have hm := hs m
    rw [← ran] at hm
    exact hm
  · intro R _ _ _ h
    obtain ⟨f,hf⟩ := h 1
    have hm : (1 : R) ∈ socle R R := by rw [← ran]; exact ⟨f,hf⟩
    apply bot_unique
    intro r hr
    simpa using hm r hr
  · intro k _
    refine ⟨epsSq k,maxE k,?_,socE k,dimD k,?_,dimHom k,?_,?_,dimRes k⟩
    · apply top_unique
      intro a _
      refine ⟨2, fun r hr => ?_⟩
      rw [maxE, Ideal.span_singleton_pow, epsSq, Ideal.span_singleton_eq_bot.mpr rfl,
        Ideal.mem_bot] at hr
      rw [hr,zero_smul]
    · rw [(LinearMap.ringLmapEquivSelf (D k) k (D k)).finrank_eq, dimD]
    · intro h
      have hm : (1 : D k) ∈ LinearMap.range (evalMap (D k) (D k)) := h 1
      rw [ran, socE, spanE] at hm
      exact one_ne_zero hm
    · intro i
      ext a
      change eps k * a = 0 ↔ ∃ b, eps k * b = a
      rw [annE, ← spanE, Ideal.mem_span_singleton]
      exact exists_congr fun _ => eq_comm
