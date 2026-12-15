import OMAStatements.S_mo_41642
import Mathlib

-- Problem: mo-41642
-- Upstream: https://mathoverflow.net/questions/41642
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex

namespace OMA.Aux_mo_41642

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

noncomputable abbrev seq (p q : ℤ) :=
  ShortComplex.mk (K.iCycles p) (K.toCycles p q) (by
    rw [← cancel_mono (K.iCycles q), Category.assoc, toCycles_i, iCycles_d, zero_comp])

lemma ses (hK : K.Acyclic) (p q : ℤ) (hpq : p + 1 = q) :
    (seq K p q).ShortExact := by
  have a : (ComplexShape.up ℤ).next p = q := by simp [hpq]
  have b : (ComplexShape.up ℤ).prev q = p := by simp; omega
  have c : (ComplexShape.up ℤ).next q = q + 1 := by simp
  have e := (K.exactAt_iff' p q (q+1) b c).mp (hK q)
  have ep : Epi (K.toCycles p q) := by
    have := e.epi_toCycles
    rw [← epi_comp_iff_of_isIso _ (K.cyclesIsoSc' p q (q+1) b c).hom, K.toCycles_cyclesIsoSc'_hom]
    assumption
  let T := ShortComplex.mk _ _ (K.iCycles_d p q)
  let φ : seq K p q ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (K.iCycles q)
    (by simp [seq,T]) (by simp [seq,T])
  have : Epi φ.τ₁ := by change Epi (𝟙 (K.cycles p)); infer_instance
  have : IsIso φ.τ₂ := by change IsIso (𝟙 (K.X p)); infer_instance
  have : Mono φ.τ₃ := by change Mono (K.iCycles q); infer_instance
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (T.exact_of_f_is_kernel (K.cyclesIsKernel p q a))) (inferInstanceAs (Mono (K.iCycles p))) ep

lemma contract (hK : K.Acyclic) (hi : ∀ i, Injective (K.X i))
    (d : ℕ) (hd : ∀ i, HasInjectiveDimensionLE (K.cycles i) d) :
    ∃ s : Cochain K K (-1), δ (-1) 0 s = Cochain.ofHom (𝟙 K) := by
  induction d with
  | succ d ih =>
    apply ih
    intro i
    exact (ses K hK (i-1) i (by omega)).hasInjectiveDimensionLT_X₃ (d+1)
      (hasInjectiveDimensionLT_of_ge (K.X (i-1)) 1 _ (by omega)) (hd _)
  | zero =>
    have hc (i : ℤ) : Injective (K.cycles i) :=
      injective_iff_hasInjectiveDimensionLT_one.mpr (hd i)
    let t (i j : ℤ) (h : i+1=j) : (seq K i j).Splitting :=
      have : Injective (seq K i j).X₁ := hc i
      (ses K hK i j h).splittingOfInjective
    let r (i : ℤ) : K.X i ⟶ K.cycles i := (t i (i+1) rfl).r
    let s (i j : ℤ) (h : i+1=j) : K.cycles j ⟶ K.X i := (t i j h).s
    have hr (i : ℤ) : K.iCycles i ≫ r i = 𝟙 _ := (t i _ rfl).f_r
    have hs (i j : ℤ) (h : i+1=j) : s i j h ≫ K.d i j = K.iCycles j := by
      have u : s i j h ≫ K.toCycles i j = 𝟙 _ := (t i j h).s_g
      rw [← K.toCycles_i i j, ← Category.assoc, u, Category.id_comp]
    refine ⟨Cochain.mk (fun p q h => r p ≫ s q p (by omega)), ?_⟩
    apply Cochain.ext
    intro p q hpq
    obtain rfl : p = q := by omega
    rw [δ_v (-1) 0 (by decide) _ p p hpq (p-1) (p+1) rfl rfl]
    simp only [Cochain.mk_v, Int.negOnePow_zero, one_smul, Category.assoc, hs,
      Cochain.ofHom_v, HomologicalComplex.id_f]
    rw [← K.toCycles_i p (p+1), Category.assoc, ← Category.assoc (K.iCycles _), hr,
      Category.id_comp]
    exact (t p _ rfl).id

variable {K} {J Q I : CochainComplex C ℤ}

abbrev pre {n : ℤ} (f : K ⟶ J) (z : Cochain J I n) :=
  (Cochain.ofHom f).comp z (zero_add n)

lemma pv {n : ℤ} (f : K ⟶ J) (z : Cochain J I n) (p q : ℤ) (h : p+n=q) :
    (pre f z).v p q h = f.f p ≫ z.v p q h := by
  simp [pre, Cochain.zero_cochain_comp_v]

def Van (K I : CochainComplex C ℤ) : Prop :=
  ∀ (n : ℤ) (z : Cochain K I n), δ n (n+1) z = 0 →
    ∃ y : Cochain K I (n-1), δ (n-1) n y = z

lemma vanContract (s : Cochain K K (-1)) (hs : δ (-1) 0 s = Cochain.ofHom (𝟙 K)) :
    Van K I := by
  intro n z hz
  refine ⟨n.negOnePow • s.comp z (by omega), ?_⟩
  rw [δ_units_smul, δ_comp _ _ _ 0 (n+1) n (by omega) (by decide) rfl, hz, hs,
    Cochain.comp_zero, zero_add, Cochain.id_comp, smul_smul, Int.units_mul_self, one_smul]

lemma step (hi : ∀ i, Injective (I.X i)) (f : K ⟶ J) (g : J ⟶ Q)
    (w : f ≫ g = 0) (he : ∀ p, (ShortComplex.mk (f.f p) (g.f p)
      (by rw [← comp_f,w,zero_f])).ShortExact)
    (hj : Van J I) (hq : Van Q I) : Van K I := by
  intro n z hz
  have hm (p : ℤ) : Mono (f.f p) := (he p).mono_f
  have hg (p : ℤ) : Epi (g.f p) := (he p).epi_g
  let a : Cochain J I n := Cochain.mk fun p q h => Injective.factorThru (z.v p q h) (f.f p)
  have ha : pre f a = z := by
    apply Cochain.ext
    intro p q h
    rw [pv]
    simp [a]
  have hb : pre f (δ n (n+1) a) = 0 := by
    rw [pre, ← δ_ofHom_comp, ← pre, ha, hz]
  have hv (p q : ℤ) (h : p+(n+1)=q) :
      f.f p ≫ (δ n (n+1) a).v p q h = 0 := by
    rw [← pv, hb, Cochain.zero_v]
  let b : Cochain Q I (n+1) := Cochain.mk fun p q h =>
    (he p).exact.desc _ (hv p q h)
  have hbg : pre g b = δ n (n+1) a := by
    apply Cochain.ext
    intro p q h
    rw [pv]
    exact (he p).exact.g_desc _ (hv p q h)
  have db : δ (n+1) (n+1+1) b = 0 := by
    have u : pre g (δ (n+1) (n+1+1) b) = 0 := by
      rw [pre, ← δ_ofHom_comp, ← pre, hbg, δ_δ]
    apply Cochain.ext
    intro p q h
    rw [← cancel_epi (g.f p), ← pv, u, Cochain.zero_v, Cochain.zero_v, comp_zero]
  obtain ⟨c,hc⟩ : ∃ c : Cochain Q I n, δ n (n+1) c = b := by
    have u := hq _ b db
    rw [show n+1-1=n by omega] at u
    exact u
  have hu : δ n (n+1) (a - pre g c) = 0 := by
    rw [δ_sub, pre, δ_ofHom_comp, hc, ← pre, hbg, sub_self]
  obtain ⟨y,hy⟩ := hj _ _ hu
  refine ⟨pre f y, ?_⟩
  rw [pre, δ_ofHom_comp, hy, Cochain.comp_sub, ← pre, ha, sub_eq_self]
  apply Cochain.ext
  intro p q h
  have e : f.f p ≫ g.f p = 0 := by rw [← comp_f,w,zero_f]
  rw [← pre, pv, pv, ← Category.assoc, e, zero_comp, Cochain.zero_v]

lemma reduce [EnoughInjectives C] (hi : ∀ i, Injective (I.X i))
    (D : ℕ) (hD : ∀ X : C, HasInjectiveDimensionLE X D)
    (d : ℕ) (hK : K.Acyclic) (hd : ∀ i, HasInjectiveDimensionLE (K.X i) d) :
    Van K I := by
  induction d generalizing K with
  | zero =>
    obtain ⟨s,hs⟩ := contract K hK
      (fun i => injective_iff_hasInjectiveDimensionLT_one.mpr (hd i)) D (fun _ => hD _)
    exact vanContract s hs
  | succ d ih =>
    let J := mappingCone (𝟙 (cm5b.I K))
    let f : K ⟶ J := cm5b.i (0 : K ⟶ K) ≫ biprod.fst
    have hm (p : ℤ) : Mono (f.f p) := by
      let u : J.X p ⟶ Injective.under (K.X p) :=
        (mappingCone.snd (𝟙 (cm5b.I K))).v p p (add_zero p)
      have hf : f.f p ≫ u = Injective.ι (K.X p) := by
        unfold f
        rw [comp_f, Category.assoc]
        exact cm5b.i_f_comp (0 : K ⟶ K) p
      exact mono_of_mono_fac hf
    have : Mono f := mono_of_mono_f f hm
    have hj (p : ℤ) : Injective (J.X p) := by unfold J; infer_instance
    have ht : Nonempty (Homotopy (𝟙 J) 0) := by
      unfold J
      exact ⟨mappingCone.liftHomotopy _ _ _ (mappingCone.snd _) 0 (by simp) (by simp)⟩
    obtain ⟨t⟩ := ht
    have hf : QuasiIso f := by
      rw [quasiIso_iff]
      intro p
      rw [quasiIsoAt_iff_isIso_homologyMap]
      apply ((K.exactAt_iff_isZero_homology p).mp (hK p)).isIso
      rw [IsZero.iff_id_eq_zero]
      simpa using t.homologyMap_eq p
    have se : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
    have ev (p : ℤ) := se.map (HomologicalComplex.eval C (ComplexShape.up ℤ) p)
    refine step hi f (cokernel.π f) (cokernel.condition f) ev ?_ ?_
    · apply vanContract (Cochain.ofHomotopy t)
      simp [δ_ofHomotopy]
    · apply ih (se.acyclic_X₃ hf)
      intro p
      exact (ev p).hasInjectiveDimensionLT_X₃ (d+1)
        (hasInjectiveDimensionLT_of_ge (J.X p) 1 _ (by omega)) (hd p)

end OMA.Aux_mo_41642

theorem OMA.solution : type_of% @OMA.S_mo_41642.main := by
  intro C _ _ _ h I hi
  obtain ⟨d,hd⟩ := h
  constructor
  intro K f hk
  obtain ⟨y,hy⟩ := OMA.Aux_mo_41642.reduce hi d hd d hk (fun _ => hd _)
    0 (Cochain.ofHom f) (δ_ofHom f)
  exact ⟨(Cochain.equivHomotopy f 0).symm ⟨y, by rw [Cochain.ofHom_zero, add_zero]; exact hy.symm⟩⟩
