import OMAStatements.S_mo_159396
import Mathlib

-- Problem: mo-159396
-- Upstream: https://mathoverflow.net/questions/159396
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_159396

open OMA.S_mo_159396
open Function Finset Equiv

universe u v
variable {Λ : Type u} [DecidableEq Λ] (F : CoverPresheaf.{u,v} Λ)

private theorem im_comp_subset {a b : Type*} [Fintype a] [Fintype b]
    (t : b → Λ) (f : a → b) : image (t ∘ f) univ ⊆ image t univ :=
  image_subset_iff.mpr fun i _ => mem_image_of_mem t (mem_univ (f i))

private theorem im_perm {m : ℕ} (t : Fin m → Λ) (π : Perm (Fin m)) :
    image (t ∘ π) univ = image t univ := by
  ext x
  simp only [mem_image, mem_univ, true_and, comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨π i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨π.symm i, by simp⟩

private def ev {p : ℕ} (ω : Cochain F p) (I : Finset Λ)
    (t : Fin (p+1) → Λ) (h : image t univ ⊆ I) : F.sec I :=
  F.res h (ω t)

private theorem ev_eq {p : ℕ} (ω : Cochain F p) (I : Finset Λ)
    {s t : Fin (p+1) → Λ} (h : s = t) (hs : image s univ ⊆ I) (ht : image t univ ⊆ I) :
    ev F ω I s hs = ev F ω I t ht := by subst t; rfl

private theorem ev_self {p : ℕ} (ω : Cochain F p) (t : Fin (p+1) → Λ) :
    ev F ω (image t univ) t (Subset.rfl) = ω t := F.res_refl _

private theorem ev_inj {p : ℕ} (ω η : Cochain F p) (t : Fin (p+1) → Λ)
    (I : Finset Λ) (h : image t univ = I)
    (he : ev F ω I t h.subset = ev F η I t h.subset) : ω t = η t := by
  subst I
  simpa only [ev_self] using he

private theorem ev_perm {p : ℕ} (ω : Cochain F p) (hω : IsAlt F p ω)
    (I : Finset Λ) (t : Fin (p+1) → Λ) (π : Perm (Fin (p+1)))
    (h : image t univ ⊆ I) (h' : image (t ∘ π) univ ⊆ I) :
    ev F ω I (t ∘ π) h' = (Perm.sign π : ℤ) • ev F ω I t h := by
  unfold ev
  rw [hω.2, map_zsmul, F.res_trans]

private theorem ev_d {p : ℕ} (ω : Cochain F p) (I : Finset Λ)
    (t : Fin (p+2) → Λ) (h : image t univ ⊆ I) :
    ev F (dCochain F p ω) I t h =
      ∑ j : Fin (p+2), ((-1 : ℤ)^ (j : ℕ)) •
        ev F ω I (t ∘ j.succAbove) ((im_comp_subset t j.succAbove).trans h) := by
  simp only [ev, dCochain, map_sum, map_zsmul, F.res_trans]

private theorem dd {p : ℕ} (ω : Cochain F p) :
    dCochain F (p+1) (dCochain F p ω) = 0 := by
  funext t
  let I := image t univ
  let a (ij : Fin (p+3) × Fin (p+2)) : F.sec I :=
    ((-1 : ℤ) ^ ((ij.1 : ℕ)+(ij.2 : ℕ))) •
      ev F ω I (t ∘ ij.1.succAbove ∘ ij.2.succAbove)
        ((im_comp_subset _ _).trans (im_comp_subset _ _))
  change dCochain F (p+1) (dCochain F p ω) t = (0 : F.sec I)
  rw [← ev_self F (dCochain F (p+1) (dCochain F p ω)) t, ev_d]
  simp only [ev_d, Finset.smul_sum, smul_smul, ← pow_add]
  change (∑ i : Fin (p+3), ∑ j : Fin (p+2), a (i,j)) = 0
  rw [← Fintype.sum_prod_type]
  let swapPair (ij : Fin (p+3) × Fin (p+2)) :=
    (ij.1.succAbove ij.2, ij.2.predAbove ij.1)
  apply Finset.sum_involution (fun ij _ => swapPair ij)
  · rintro ⟨i,j⟩ _
    change a (i,j) + a (i.succAbove j, j.predAbove i) = 0
    unfold a
    dsimp only
    rw [Fin.neg_one_pow_succAbove_add_predAbove, neg_smul]
    have he : (t ∘ i.succAbove ∘ j.succAbove) =
        t ∘ (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove := by
      funext k
      exact congrArg t (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
    rw [ev_eq F ω I he]
    exact add_neg_cancel _
  · rintro ⟨i,j⟩ _ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · intros; exact mem_univ _
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)


private theorem sign_sq {m : ℕ} (π : Perm (Fin m)) :
    (Perm.sign π : ℤ) * (Perm.sign π : ℤ) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]

private theorem pow_sq (k : ℕ) :
    (-1 : ℤ)^k * (-1 : ℤ)^k = 1 := by
  rw [← mul_pow]; norm_num

private theorem face_perm {m : ℕ} (π : Perm (Fin (m+1))) (j : Fin (m+1)) :
    ∃ ρ : Perm (Fin m),
      (∀ k, π (j.succAbove k) = (π j).succAbove (ρ k)) ∧
      (-1 : ℤ)^(j : ℕ) * (Perm.sign ρ : ℤ) =
        (Perm.sign π : ℤ) * (-1 : ℤ)^(π j : ℕ) := by
  let τ : Perm (Fin (m+1)) := (π j).cycleRange * π * j.cycleRange⁻¹
  have hzero : τ 0 = 0 := by simp [τ, Perm.mul_apply]
  obtain ⟨⟨a, ρ⟩, ha⟩ := Equiv.Perm.decomposeFin.symm.surjective τ
  have ha0 : a = 0 := by
    have h := congrArg (fun q : Perm (Fin (m+1)) => q 0) ha
    simpa [hzero] using h
  subst a
  refine ⟨ρ, ?_, ?_⟩
  · intro k
    have he := congrArg (fun q : Perm (Fin (m+1)) => q k.succ) ha
    simp only [Perm.decomposeFin_symm_apply_succ, swap_self, refl_apply, τ,
      Perm.mul_apply, Perm.inv_def, Fin.cycleRange_symm_succ] at he
    apply (π j).cycleRange.injective
    simpa using he.symm
  · have h := congrArg (fun q : Perm (Fin (m+1)) => (Perm.sign q : ℤ)) ha
    simp [τ] at h
    calc
      (-1 : ℤ)^(j : ℕ) * (Perm.sign ρ : ℤ) =
          ((-1 : ℤ)^(j : ℕ) * (-1 : ℤ)^(j : ℕ)) *
            ((Perm.sign π : ℤ) * (-1 : ℤ)^(π j : ℕ)) := by rw [h]; ring
      _ = _ := by rw [pow_sq, one_mul]


private def term {p : ℕ} (ω : Cochain F p) (I : Finset Λ)
    (t : Fin (p+2) → Λ) (h : image t univ ⊆ I) (j : Fin (p+2)) : F.sec I :=
  (-1 : ℤ) ^ (j : ℕ) • ev F ω I (t ∘ j.succAbove) ((im_comp_subset _ _).trans h)

private theorem term_perm {p : ℕ} (ω : Cochain F p) (hω : IsAlt F p ω)
    (I : Finset Λ) (t : Fin (p+2) → Λ) (π : Perm (Fin (p+2)))
    (h : image t univ ⊆ I) (h' : image (t ∘ π) univ ⊆ I) (j : Fin (p+2)) :
    term F ω I (t ∘ π) h' j = (Perm.sign π : ℤ) • term F ω I t h (π j) := by
  obtain ⟨ρ, hρ, hs⟩ := face_perm π j
  have he : (t ∘ π) ∘ j.succAbove = (t ∘ (π j).succAbove) ∘ ρ := by
    funext k
    exact congrArg t (hρ k)
  unfold term
  rw [ev_eq F ω I he _ ((im_comp_subset _ _).trans ((im_comp_subset _ _).trans h)),
    ev_perm F ω hω I _ _ ((im_comp_subset _ _).trans h), smul_smul, smul_smul, hs]

private theorem d_alt {p : ℕ} (ω : Cochain F p) (hω : IsAlt F p ω) :
    IsAlt F (p+1) (dCochain F p ω) := by
  constructor
  · intro t ht
    classical
    rw [Function.Injective] at ht
    push Not at ht
    obtain ⟨a,b,hab,hne⟩ := ht
    let I := image t univ
    let f := term F ω I t (Subset.rfl)
    have htπ : t ∘ Equiv.swap a b = t := by
      funext k
      by_cases hka : k = a
      · subst k; simpa using hab.symm
      by_cases hkb : k = b
      · subst k; simpa using hab
      simp [Equiv.swap_apply_of_ne_of_ne hka hkb]
    have hs : image (t ∘ Equiv.swap a b) univ ⊆ I := (im_perm t _).subset
    have ht_eq : term F ω I (t ∘ Equiv.swap a b) hs a = f a := by
      unfold f term
      rw [ev_eq F ω I (congrArg (fun s => s ∘ a.succAbove) htπ)]
    have hc : f a = - f b := by
      have h := term_perm F ω hω I t (Equiv.swap a b) (Subset.rfl)
        hs a
      simp only [Perm.sign_swap hne, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
        Equiv.swap_apply_left] at h
      exact ht_eq.symm.trans h
    have hz (j : Fin (p+2)) (hja : j ≠ a) (hjb : j ≠ b) : f j = 0 := by
      obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hja.symm
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hjb.symm
      have hn : ¬ Function.Injective (t ∘ j.succAbove) := by
        intro h
        have hh : a' = b' := h (by simpa [ha', hb'] using hab)
        exact hne (ha'.symm.trans (hh ▸ hb'))
      simp [f, term, ev, hω.1 _ hn]
    rw [← ev_self F (dCochain F p ω) t, ev_d]
    change ∑ j, f j = 0
    apply Finset.sum_ninvolution (Equiv.swap a b)
    · intro j
      by_cases hja : j = a
      · subst j; simp [hc]
      by_cases hjb : j = b
      · subst j; simp [hc]
      simp [Equiv.swap_apply_of_ne_of_ne hja hjb, hz j hja hjb]
    · intro j hj he
      by_cases hja : j = a
      · subst j; exact hne (by simpa using he.symm)
      by_cases hjb : j = b
      · subst j; exact hne (by simpa using he)
      exact hj (hz j hja hjb)
    · intro j; exact mem_univ _
    · intro j; simp
  · intro t π
    let I := image (t ∘ π) univ
    have h : image t univ ⊆ I := (im_perm t π).symm.subset
    rw [← ev_self F (dCochain F p ω) (t ∘ π), ev_d]
    change (∑ j, term F ω I (t ∘ π) (Subset.rfl) j) =
        (Perm.sign π : ℤ) • ev F (dCochain F p ω) I t h
    rw [ev_d, Finset.smul_sum]
    simp_rw [term_perm F ω hω I t π h]
    exact Equiv.sum_comp π (fun j => (Perm.sign π : ℤ) • term F ω I t h j)


variable {n : ℕ} (L : Fin n ≃ Λ)

omit [DecidableEq Λ] in
private theorem sorted_comp {p : ℕ} (t : Fin (p+1) → Λ) (ht : Injective t) :
    L ∘ sortedEmb L t ht = t ∘ Tuple.sort (L.symm ∘ t) := by
  funext i
  change L (L.symm (t (Tuple.sort (L.symm ∘ t) i))) = _
  simp

omit [DecidableEq Λ] in
private theorem sort_ord {p : ℕ} (s : Fin (p+1) ↪o Fin n) :
    Tuple.sort (L.symm ∘ (L ∘ s)) = Equiv.refl _ := by
  apply Tuple.sort_eq_refl_iff_monotone.mpr
  simpa only [← comp_assoc, Equiv.symm_comp_self, id_comp] using s.monotone

omit [DecidableEq Λ] in
private theorem sorted_ord {p : ℕ} (s : Fin (p+1) ↪o Fin n) :
    sortedEmb L (L ∘ s) (L.injective.comp s.injective) = s := by
  ext1 i
  change L.symm (L (s (Tuple.sort (L.symm ∘ (L ∘ s)) i))) = s i
  rw [sort_ord]
  simp

omit [DecidableEq Λ] in
private theorem sort_mul {p : ℕ} (t : Fin (p+1) → Λ) (ht : Injective t)
    (π : Perm (Fin (p+1))) :
    Tuple.sort (L.symm ∘ (t ∘ π)) = π⁻¹ * Tuple.sort (L.symm ∘ t) := by
  have h := Tuple.comp_perm_comp_sort_eq_comp_sort (f := L.symm ∘ t) (σ := π)
  rw [comp_assoc L.symm t π] at h
  ext1 i
  apply π.injective
  apply (L.symm.injective.comp ht)
  simpa [Perm.mul_apply, Perm.inv_def] using congrFun h i

omit [DecidableEq Λ] in
private theorem sorted_perm {p : ℕ} (t : Fin (p+1) → Λ) (ht : Injective t)
    (π : Perm (Fin (p+1))) :
    sortedEmb L (t ∘ π) (ht.comp π.injective) = sortedEmb L t ht := by
  ext1 i
  have h₁ := congrFun (sorted_comp L (t ∘ π) (ht.comp π.injective)) i
  have h₂ := congrFun (sorted_comp L t ht) i
  rw [sort_mul L t ht π] at h₁
  exact L.injective (h₁.trans (by
    simpa [Perm.mul_apply, Perm.inv_def] using h₂.symm))

private def ordEv {p : ℕ} (c : OrdCochain F L p) (I : Finset Λ)
    (s : Fin (p+1) ↪o Fin n) (h : image (L ∘ s) univ ⊆ I) : F.sec I :=
  F.res h (c s)

private theorem ordEv_eq {p : ℕ} (c : OrdCochain F L p) (I : Finset Λ)
    {s t : Fin (p+1) ↪o Fin n} (h : s = t) (hs : image (L ∘ s) univ ⊆ I)
    (ht : image (L ∘ t) univ ⊆ I) :
    ordEv F L c I s hs = ordEv F L c I t ht := by subst t; rfl

private theorem ev_toAlt {p : ℕ} (c : OrdCochain F L p) (I : Finset Λ)
    (t : Fin (p+1) → Λ) (ht : Injective t) (h : image t univ ⊆ I) :
    ev F (toAlt F L p c) I t h =
      (Perm.sign (Tuple.sort (L.symm ∘ t)) : ℤ) •
        ordEv F L c I (sortedEmb L t ht)
          ((show image (L ∘ sortedEmb L t ht) univ ⊆ image t univ by
            rw [sorted_comp, im_perm]).trans h) := by
  simp only [ev, toAlt, dif_pos ht, map_zsmul, ordEv]
  have hs : image (L ∘ sortedEmb L t ht) univ ⊆ image t univ := by
    rw [sorted_comp, im_perm]
  exact congrArg (fun x : F.sec I => (Perm.sign (Tuple.sort (L.symm ∘ t)) : ℤ) • x)
    (F.res_trans hs h (c (sortedEmb L t ht)))

private theorem toAlt_alt {p : ℕ} (c : OrdCochain F L p) :
    IsAlt F p (toAlt F L p c) := by
  constructor
  · intro t ht
    simp [toAlt, ht]
  · intro t π
    let I := image (t ∘ π) univ
    have h : image t univ ⊆ I := (im_perm t π).symm.subset
    by_cases ht : Injective t
    · have ht' := ht.comp π.injective
      rw [← ev_self F (toAlt F L p c) (t ∘ π)]
      change ev F (toAlt F L p c) I (t ∘ π) (Subset.rfl) =
        (Perm.sign π : ℤ) • ev F (toAlt F L p c) I t h
      rw [ev_toAlt F L c I _ ht', ev_toAlt F L c I _ ht,
        ordEv_eq F L c I (sorted_perm L t ht π) _ ((show image (L ∘ sortedEmb L t ht) univ ⊆ image t univ by rw [sorted_comp, im_perm]).trans h), sort_mul L t ht π]
      simp only [map_mul, Perm.sign_inv, Units.val_mul, smul_smul]
    · have ht' : ¬ Injective (t ∘ π) := fun hi =>
        ht (hi.of_comp_right π.surjective)
      simp [toAlt, ht, ht']

private theorem of_to {p : ℕ} (c : OrdCochain F L p) :
    ofAlt F L p (toAlt F L p c) = c := by
  funext s
  change toAlt F L p c (L ∘ s) = c s
  rw [← ev_self F (toAlt F L p c) (L ∘ s),
    ev_toAlt F L c _ _ (L.injective.comp s.injective),
    ordEv_eq F L c _ (sorted_ord L s) _ (Subset.rfl), sort_ord]
  simp [ordEv, F.res_refl]

private theorem to_of {p : ℕ} (ω : Cochain F p) (hω : IsAlt F p ω) :
    toAlt F L p (ofAlt F L p ω) = ω := by
  funext t
  by_cases ht : Injective t
  · let I := image t univ
    let π := Tuple.sort (L.symm ∘ t)
    rw [← ev_self F (toAlt F L p (ofAlt F L p ω)) t, ev_toAlt F L _ I _ ht]
    change (Perm.sign π : ℤ) •
      ev F ω I (L ∘ sortedEmb L t ht) _ = ω t
    rw [ev_eq F ω I (sorted_comp L t ht) _ ((im_perm t π).subset),
      ev_perm F ω hω I t π (Subset.rfl), smul_smul, sign_sq, one_zsmul, ev_self]
  · rw [hω.1 _ ht]
    simp [toAlt, ht]

private theorem of_d {p : ℕ} (ω : Cochain F p) :
    dOrd F L p (ofAlt F L p ω) = ofAlt F L (p+1) (dCochain F p ω) := by
  rfl

private theorem d_to {p : ℕ} (c : OrdCochain F L p) :
    dCochain F p (toAlt F L p c) = toAlt F L (p+1) (dOrd F L p c) := by
  rw [← to_of F L _ (d_alt F _ (toAlt_alt F L c)), ← of_d, of_to]

private theorem dd_ord {p : ℕ} (c : OrdCochain F L p) :
    dOrd F L (p+1) (dOrd F L p c) = 0 := by
  calc
    _ = dOrd F L (p+1) (dOrd F L p (ofAlt F L p (toAlt F L p c))) := by rw [of_to]
    _ = ofAlt F L (p+2) (dCochain F (p+1) (dCochain F p (toAlt F L p c))) := by
      rw [of_d, of_d]
    _ = 0 := by rw [dd]; rfl

private theorem unsigned0 (L' : Fin n ≃ Λ) (c : OrdCochain F L 0) :
    toAlt F L' 0 (relabelUnsigned0 F L L' c) = toAlt F L 0 c := by
  have he : relabelUnsigned0 F L L' c = relabelSigned F L L' 0 c := by
    funext s
    unfold relabelUnsigned0 relabelSigned ofAlt toAlt
    rw [dif_pos (L'.injective.comp s.injective)]
    have hπ : Tuple.sort (L.symm ∘ (L' ∘ s)) = 1 := by
      ext1 i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have hs : sortedEmb L (L' ∘ s) (L'.injective.comp s.injective) =
        OrderEmbedding.ofStrictMono (fun _ => L.symm (L' (s 0)))
          (fun a b hab => absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) (ne_of_lt hab)) := by
      ext1 i
      rw [Fin.eq_zero i]
      change L.symm (L' (s (Tuple.sort (L.symm ∘ (L' ∘ s)) 0))) = _
      rw [hπ]
      rfl
    simp only [hπ, map_one, Units.val_one, one_zsmul]
    exact ordEv_eq F L c _ hs.symm _ _
  rw [he, relabelSigned, to_of F L' _ (toAlt_alt F L c)]


private def coeff (I : Finset (Fin 2)) (k : ℤ) : p1Ominus2.sec I →+ ℤ where
  toFun f := f.val k
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coeff_res {I J : Finset (Fin 2)} (h : I ⊆ J)
    (f : p1Ominus2.sec I) (k : ℤ) :
    coeff J k (p1Ominus2.res h f) = coeff I k f := rfl

private theorem im_fin2 (t : Fin 2 → Fin 2) (ht : Injective t) :
    image t univ = univ := by
  have hs := Finite.injective_iff_surjective.mp ht
  ext i
  simp only [mem_univ, iff_true, mem_image, true_and]
  exact hs i

private theorem p1_eval (M : Fin 2 ≃ Fin 2) (t : Fin 2 → Fin 2) (ht : Injective t)
    (k : ℤ) :
    coeff _ k (toAlt p1Ominus2 M 1 (p1Cocycle M) t) =
      (Perm.sign (Tuple.sort (M.symm ∘ t)) : ℤ) * (if k = -1 then 1 else 0) := by
  unfold toAlt
  rw [dif_pos ht, map_zsmul]
  change (Perm.sign (Tuple.sort (M.symm ∘ t)) : ℤ) •
    (if (0 : Fin 2) ∈ image (M ∘ sortedEmb M t ht) univ ∧
          (1 : Fin 2) ∈ image (M ∘ sortedEmb M t ht) univ ∧ k = -1 then (1 : ℤ) else 0) = _
  rw [im_fin2 _ (M.injective.comp (sortedEmb M t ht).injective)]
  simp

private theorem swap01_sort :
    Tuple.sort ((Equiv.swap (0 : Fin 2) 1 : Perm (Fin 2)) : Fin 2 → Fin 2) =
      Equiv.swap 0 1 := by
  symm
  apply Tuple.eq_sort_iff.mpr
  constructor
  · have he : ((Equiv.swap (0 : Fin 2) 1 : Perm (Fin 2)) : Fin 2 → Fin 2) ∘
        (Equiv.swap 0 1 : Perm (Fin 2)) = id := by
      funext i
      simp
    rw [he]
    exact monotone_id
  · intro i j hij h
    exact (hij.ne ((Equiv.swap (0 : Fin 2) 1).injective
      ((Equiv.swap (0 : Fin 2) 1).injective h))).elim

private theorem sort_swap_comp (t : Fin 2 → Fin 2) (ht : Injective t) :
    (Perm.sign (Tuple.sort ((Equiv.swap (0 : Fin 2) 1).symm ∘ t)) : ℤ) =
      -(Perm.sign (Tuple.sort ((Equiv.refl (Fin 2)).symm ∘ t)) : ℤ) := by
  have hs := Finite.injective_iff_surjective.mp ht
  let π := Equiv.ofBijective t ⟨ht, hs⟩
  have he : (↑π : Fin 2 → Fin 2) = t := rfl
  rw [← he]
  have h₁ := sort_mul (Equiv.swap (0 : Fin 2) 1) (id : Fin 2 → Fin 2) injective_id π
  have h₂ := sort_mul (Equiv.refl (Fin 2)) (id : Fin 2 → Fin 2) injective_id π
  simp only [id_comp, comp_id] at h₁ h₂
  rw [h₁, h₂]
  have h₃ : Tuple.sort ((Equiv.refl (Fin 2)).symm : Fin 2 → Fin 2) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr monotone_id
  have h₄ : Tuple.sort ((Equiv.swap (0 : Fin 2) 1).symm : Fin 2 → Fin 2) = Equiv.swap 0 1 := by
    simpa only [Equiv.symm_swap] using swap01_sort
  rw [h₃, h₄]
  simp [Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

private theorem p1_neg :
    toAlt p1Ominus2 (Equiv.swap 0 1) 1 (p1Cocycle (Equiv.swap 0 1)) =
      - toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1 (p1Cocycle (Equiv.refl (Fin 2))) := by
  funext t
  by_cases ht : Injective t
  · apply Subtype.ext
    funext k
    change coeff _ k (toAlt p1Ominus2 (Equiv.swap 0 1) 1 _ t) =
      -(coeff _ k (toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1 _ t))
    rw [p1_eval _ _ ht, p1_eval _ _ ht, sort_swap_comp _ ht, neg_mul]
  · change toAlt p1Ominus2 (Equiv.swap 0 1) 1 _ t =
      -(toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1 _ t)
    simp [toAlt, ht]

private theorem d_zero_coeff (ω : Cochain p1Ominus2 0) :
    coeff _ (-1) (dCochain p1Ominus2 0 ω id) = 0 := by
  unfold dCochain
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul, coeff_res]
  have h : coeff _ (-1) (ω (id ∘ j.succAbove)) = 0 := by
    fin_cases j
    · have hf := (ω (id ∘ (0 : Fin 2).succAbove)).property
      exact hf.2.1 (by decide) (by decide) (-1) (by decide)
    · have hf := (ω (id ∘ (1 : Fin 2).succAbove)).property
      exact hf.1 (by decide) (by decide) (-1) (by decide)
  exact congrArg (fun x : ℤ => (-1 : ℤ)^(j : ℕ) • x) h |>.trans (smul_zero _)

private theorem p1_pos_coeff :
    coeff _ (-1) (toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1
      (p1Cocycle (Equiv.refl (Fin 2))) id) = 1 := by
  rw [p1_eval _ _ injective_id]
  have hs : Tuple.sort ((Equiv.refl (Fin 2)).symm ∘ id) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr monotone_id
  rw [hs]
  simp

private theorem p1_not_boundary (ω : Cochain p1Ominus2 0) :
    dCochain p1Ominus2 0 ω ≠ toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1
      (p1Cocycle (Equiv.refl (Fin 2))) := by
  intro h
  have he := congrArg (fun c : Cochain p1Ominus2 1 => coeff _ (-1) (c id)) h
  rw [d_zero_coeff, p1_pos_coeff] at he
  omega

private theorem p1_diff_not_boundary (ω : Cochain p1Ominus2 0) :
    dCochain p1Ominus2 0 ω ≠ toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1
      (p1Cocycle (Equiv.refl (Fin 2))) -
        toAlt p1Ominus2 (Equiv.swap 0 1) 1 (p1Cocycle (Equiv.swap 0 1)) := by
  intro h
  rw [p1_neg] at h
  have he := congrArg (fun c : Cochain p1Ominus2 1 => coeff _ (-1) (c id)) h
  change coeff _ (-1) (dCochain p1Ominus2 0 ω id) =
    coeff _ (-1) (toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1 _ id -
      - toAlt p1Ominus2 (Equiv.refl (Fin 2)) 1 _ id) at he
  rw [d_zero_coeff, map_sub, map_neg, p1_pos_coeff] at he
  omega

end OMA.Aux_mo_159396

open OMA.S_mo_159396 OMA.Aux_mo_159396 in
theorem OMA.solution : type_of% @OMA.S_mo_159396.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ _ F n L p
    exact ⟨dd_ord F L, dd F, d_alt F⟩
  · intro Λ _ F n L p
    exact ⟨toAlt_alt F L, of_to F L, to_of F L, d_to F L, fun ω _ => of_d F L ω⟩
  · intro Λ _ F n L L' p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      unfold relabelSigned
      rw [to_of F L' _ (toAlt_alt F L c), of_to]
    · intro c
      unfold relabelSigned
      rw [of_d, d_to]
    · intro c
      exact to_of F L' _ (toAlt_alt F L c)
    · intro c s
      unfold relabelSigned ofAlt toAlt
      rw [dif_pos (L'.injective.comp s.injective)]
      rfl
  · intro Λ _ F n L L' c
    exact unsigned0 F L L' c
  · exact ⟨p1_neg, p1_not_boundary, p1_diff_not_boundary⟩
