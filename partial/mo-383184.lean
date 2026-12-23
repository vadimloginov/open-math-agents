import OMAStatements.S_mo_383184
import Mathlib
-- ID: mo-383184
-- UTC: 2026-12-23T00:43:00Z
-- SHA: a908c19c9be489fa5d6641419fcda4f569f3f5ca
-- Model: GPT-6

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules OMA.S_mo_383184

local notation "pb" => Scheme.Modules.pullback

theorem OMA.partial_1 {T Y X : Scheme.{0}} (g : T ⟶ Y) (f : Y ⟶ X)
    (L : X.Modules) (s : Γ(L, ⊤)) :
    Hom.app ((pullbackComp g f).inv.app L) ⊤ (pullSection (g ≫ f) L s) =
      pullSection g ((pb f).obj L) (pullSection f L s) := by
  have H := unit_conjugateEquiv ((pullbackPushforwardAdjunction f).comp
    (pullbackPushforwardAdjunction g)) (pullbackPushforwardAdjunction (g ≫ f))
    (pullbackComp g f).inv L
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at H
  exact congrArg (fun k => Hom.app k ⊤ s) H.symm

theorem OMA.partial_2 {Y X : Scheme.{0}} (f : Y ⟶ X) [IsIso f] (L : X.Modules) :
    Function.Bijective (pullSection f L) := by
  let i : pb f ⋙ pb (inv f) ≅ 𝟭 _ := pullbackComp _ _ ≪≫
    pullbackCongr (IsIso.inv_hom_id f) ≪≫ pullbackId _
  let j : pb (inv f) ⋙ pb f ≅ 𝟭 _ := pullbackComp _ _ ≪≫
    pullbackCongr (IsIso.hom_inv_id f) ≪≫ pullbackId _
  let E := CategoryTheory.Equivalence.mk (pb f) (pb (inv f)) i.symm j
  let : (pb f).IsEquivalence := E.isEquivalence_functor
  have := (pullbackPushforwardAdjunction f).unit_isIso_of_L_fully_faithful
  exact ConcreteCategory.bijective_of_isIso (Hom.app ((pullbackPushforwardAdjunction f).unit.app L) ⊤)

theorem OMA.partial_3 {T X Y : Scheme.{0}} (p : Y ⟶ X) (L : X.Modules)
    (M : Y.Modules) (e : (pb p).obj L ≅ M) (g : T ⟶ Y) (h : T ⟶ X) (w : g ≫ p = h) :
    ∃ i : (pb h).obj L ≅ (pb g).obj M, ∀ s : Γ(L, ⊤),
      Hom.app i.hom ⊤ (pullSection h L s) =
        pullSection g M (Hom.app e.hom ⊤ (pullSection p L s)) := by
  subst h
  refine ⟨(pullbackComp g p).symm.app L ≪≫ (pb g).mapIso e, ?_⟩
  intro s
  change Hom.app ((pb g).map e.hom) ⊤
    (Hom.app ((pullbackComp g p).inv.app L) ⊤ (pullSection (g ≫ p) L s)) = _
  rw [OMA.partial_1]
  exact congrArg (fun k => Hom.app k ⊤ (pullSection p L s))
    ((pullbackPushforwardAdjunction g).unit.naturality e.hom).symm

theorem OMA.partial_4 {X Y S R : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ R)
    (p : Y ⟶ X) [IsIso p] (q : R ⟶ S) [Mono q] (w : g ≫ q = p ≫ f)
    (L : X.Modules) (M : Y.Modules) (e : (pb p).obj L ≅ M)
    (H : VeryAmpleOnAffineBase g M) : VeryAmpleOnAffineBase f L := by
  have sur : Function.Surjective (fun s : Γ(L, ⊤) => Hom.app e.hom ⊤ (pullSection p L s)) :=
    (ConcreteCategory.bijective_of_isIso (Hom.app e.hom ⊤)).2.comp (OMA.partial_2 p L).2
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := p.surjective x
    obtain ⟨s,hs⟩ := H.1 y
    obtain ⟨r,rfl⟩ := sur s
    let j := Spec.map (p.residueFieldMap y)
    obtain ⟨i,hi⟩ := OMA.partial_3 p L M e (Y.fromSpecResidueField y)
      (j ≫ X.fromSpecResidueField (p y)) (p.SpecMap_residueFieldMap_fromSpecResidueField y).symm
    refine ⟨r, fun hr => hs ?_⟩
    rw [← hi]
    have h0 := OMA.partial_1 j (X.fromSpecResidueField (p y)) L r
    rw [hr] at h0
    have hh : pullSection (j ≫ X.fromSpecResidueField (p y)) L r = 0 := by
      apply (ConcreteCategory.bijective_of_isIso
        (Hom.app ((pullbackComp j (X.fromSpecResidueField (p y))).inv.app L) ⊤)).1
      rw [h0]
      simp [pullSection]
      exact map_zero (Hom.app ((pullbackPushforwardAdjunction j).unit.app _) ⊤).hom
    rw [hh]
    simp
  · rintro T a b hab ⟨i,hi⟩
    let u := a ≫ inv p
    let v := b ≫ inv p
    have hu : u ≫ p = a := by simp [u]
    have hv : v ≫ p = b := by simp [v]
    obtain ⟨A,hA⟩ := OMA.partial_3 p L M e u a hu
    obtain ⟨B,hB⟩ := OMA.partial_3 p L M e v b hv
    suffices u = v by rw [← hu, ← hv, this]
    apply H.2 T u v
    · apply (cancel_mono q).mp
      simp only [Category.assoc, w, u, v, IsIso.inv_hom_id_assoc, hab]
    refine ⟨A.symm ≪≫ i ≪≫ B, ?_⟩
    intro s
    obtain ⟨r,rfl⟩ := sur s
    rw [← hA, ← hB]
    change Hom.app (A.hom ≫ A.inv ≫ i.hom ≫ B.hom) ⊤ (pullSection a L r) = _
    rw [Iso.hom_inv_id_assoc]
    change Hom.app B.hom ⊤ (Hom.app i.hom ⊤ (pullSection a L r)) = _
    rw [hi]

theorem OMA.partial_5 {X S : Scheme.{0}} (f : X ⟶ S) (L : X.Modules)
    (s : S) [IsOpenImmersion (S.fromSpecResidueField s)]
    (H : let i := S.fromSpecResidueField s
         VeryAmpleOnAffineBase (pullback.snd f i) ((pb (pullback.fst f i)).obj L)) :
    ∃ V : S.Opens, s ∈ V ∧ IsAffineOpen V ∧
      VeryAmpleOnAffineBase (pullback.snd f V.ι) ((pb (pullback.fst f V.ι)).obj L) := by
  let i := S.fromSpecResidueField s
  let V := i.opensRange
  refine ⟨V, ⟨IsLocalRing.closedPoint (S.residueField s), S.fromSpecResidueField_apply _ _⟩,
    isAffineOpen_opensRange i, ?_⟩
  let q := i.isoOpensRange.hom
  let p := pullback.map f i f V.ι (𝟙 X) q (𝟙 S)
    (by simp) (by rw [Category.comp_id]; exact i.isoOpensRange_hom_ι.symm)
  have he : p ≫ pullback.fst f V.ι = pullback.fst f i := by
    unfold p Limits.pullback.map
    rw [Limits.pullback.lift_fst, Category.comp_id]
  refine OMA.partial_4 _ (pullback.snd f i) p q (by
    unfold p Limits.pullback.map
    rw [Limits.pullback.lift_snd]) _ _
    ((pullbackComp p (pullback.fst f V.ι)).app L ≪≫ (pullbackCongr he).app L) H

theorem OMA.partial_6 {X S : Scheme.{0}} (f : X ⟶ S) (L : X.Modules)
    (s : S) (hs : ∀ U : S.Opens, s ∈ U → U = ⊤)
    (h : RelativelyVeryAmple f L) : VeryAmpleOnAffineBase f L := by
  obtain ⟨V,hV,_,H⟩ := h s
  rw [hs V hV] at H
  let i := (⊤ : S.Opens).ι
  have : IsIso i := (isIso_iff_isOpenImmersion_and_surjective i).mpr
    ⟨inferInstance, ⟨fun x => ⟨⟨x, trivial⟩, rfl⟩⟩⟩
  exact OMA.partial_4 f (pullback.snd f i) (pullback.fst f i) i
    pullback.condition.symm L _ (Iso.refl _) H

open LaurentPolynomial
open scoped DualNumber

-- Use the charts t = Y/X, u = Z/X and t' = X/Y, v = Z/Y of Z^4 = 0.
-- The proposed transition is t(1 + ε u^3/t). Its inverse is t⁻¹(1 - ε u^3/t).
-- Multiplication by t(1 - ε u^3/t) gives t A - ε u^3 A = t² B(1/t,u/t).
-- The coefficient of u^3 therefore gives the following Laurent identity.
theorem OMA.partial_7 {k : Type} [Field k]
    (A₀ A₃ B₃ : Polynomial (DualNumber k))
    (h : A₃.toLaurent * T 1 - A₀.toLaurent * C DualNumber.eps =
      invert B₃.toLaurent * T (-1)) :
    TrivSqZeroExt.fst (A₀.coeff 0) = 0 := by
  have left (p : Polynomial (DualNumber k)) : (p.toLaurent * T 1).coeff 0 = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,add_mul,AddMonoidAlgebra.coeff_add]; simp [hp,hq]
    | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T,mul_assoc,← T_add]
      have ne : (n : ℤ) + 1 ≠ 0 := by omega
      rw [← single_eq_C_mul_T]; rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg ne]
  have right (p : Polynomial (DualNumber k)) : (invert p.toLaurent * T (-1)).coeff 0 = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,add_mul,AddMonoidAlgebra.coeff_add]; simp [hp,hq]
    | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T,map_mul,invert_C,invert_T,mul_assoc,← T_add]
      have ne : -(n : ℤ) + -1 ≠ 0 := by omega
      rw [← single_eq_C_mul_T]; rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg ne]
  have middle (p : Polynomial (DualNumber k)) :
      (p.toLaurent * C DualNumber.eps).coeff 0 = p.coeff 0 * DualNumber.eps := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add,add_mul,AddMonoidAlgebra.coeff_add,Polynomial.coeff_add]
      simp [hp,hq]
    | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T,← single_eq_C_mul_T, ← single_eq_C,
        AddMonoidAlgebra.single_mul_single]
      rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
      simp [Polynomial.coeff_monomial,ite_mul]
  have H := congrArg (fun p : LaurentPolynomial (DualNumber k) => p.coeff 0) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,left,right,middle,zero_sub,neg_eq_zero] at H
  simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd H

theorem OMA.partial_8 (k : Type) [Field k] :
    Subsingleton (PrimeSpectrum (DualNumber k)) := by
  have H (P : PrimeSpectrum (DualNumber k)) (x : DualNumber k) :
      x ∈ P.asIdeal ↔ TrivSqZeroExt.fst x = 0 := by
    constructor
    · intro hx
      by_contra hn
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)))
    · intro h
      apply P.isPrime.mem_of_pow_mem (n := 2)
      have : x^2 = 0 := by
        rw [sq]
        ext <;> simp [h]
      rw [this]
      exact Ideal.zero_mem _
  constructor
  intro P Q
  apply PrimeSpectrum.ext
  ext x
  exact (H P x).trans (H Q x).symm

set_option maxHeartbeats 800000 in
theorem OMA.partial_9 {k : Type} [Field k]
    (A B : Polynomial (Polynomial (DualNumber k)))
    (Q : Polynomial (LaurentPolynomial (DualNumber k)))
    (glue : A.map Polynomial.toLaurent * Polynomial.C (T 1) -
      (A.map Polynomial.toLaurent * Polynomial.C (C DualNumber.eps)) * Polynomial.X^3 =
      (B.map (invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent)).comp
        (Polynomial.C (T (-1)) * Polynomial.X) * Polynomial.C (T 2) + Q * Polynomial.X^4) :
    TrivSqZeroExt.fst ((A.coeff 0).coeff 0) = 0 := by
  have scale_aux {R : Type} [Semiring R] (p : Polynomial R) (r : R) :
      (p.comp (Polynomial.C r * Polynomial.X)).coeff 3 = p.coeff 3 * r^3 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.add_comp,Polynomial.coeff_add,hp,hq,Polynomial.coeff_add,add_mul]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_comp,
        Polynomial.X_pow_comp,(Polynomial.commute_X _).symm.mul_pow,← Polynomial.C_pow,← mul_assoc,
        ← map_mul,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst n; rfl
      · simp
  have scale (p : Polynomial (LaurentPolynomial (DualNumber k))) :
      (p.comp (Polynomial.C (T (-1)) * Polynomial.X)).coeff 3 = p.coeff 3 * T (-3) := by
    have e : (T (-1) : LaurentPolynomial (DualNumber k))^3 = T (-3) := by rw [T_pow]; norm_num
    exact (scale_aux p (T (-1))).trans (congrArg (fun r => p.coeff 3 * r) e)
  have H := congrArg (fun p : Polynomial (LaurentPolynomial (DualNumber k)) => p.coeff 3) glue
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_C,Polynomial.coeff_map,scale,RingHom.comp_apply] at H
  norm_num only [if_true,if_false,Nat.reduceSub,add_zero] at H
  apply OMA.partial_7 (A.coeff 0) (A.coeff 3) (B.coeff 3)
  rw [mul_assoc, ← T_add] at H
  exact H

-- To finish, construct the proper quartic over the dual numbers, its glued line
-- bundle, and the evaluation at [1:0:0]. Identify the special fibre with the
-- plane quartic and verify very ampleness of its O(1) using the supplied definition.
theorem OMA.partial_10 (k : Type) [Field k]
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (DualNumber k))) (L : X.Modules)
    (hf : IsProper f) (hl : LineBundle L) (x : X)
    (hF : let S := Spec (CommRingCat.of (DualNumber k))
          let i := S.fromSpecResidueField (IsLocalRing.closedPoint (DualNumber k))
          VeryAmpleOnAffineBase (pullback.snd f i) ((pb (pullback.fst f i)).obj L))
    (hcharts : ∀ s : Γ(L, ⊤), ∃ (A B : Polynomial (Polynomial (DualNumber k)))
        (Q : Polynomial (LaurentPolynomial (DualNumber k))),
      (A.map Polynomial.toLaurent * Polynomial.C (T 1) -
        (A.map Polynomial.toLaurent * Polynomial.C (C DualNumber.eps)) * Polynomial.X^3 =
        (B.map (invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent)).comp
          (Polynomial.C (T (-1)) * Polynomial.X) * Polynomial.C (T 2) + Q * Polynomial.X^4) ∧
      (TrivSqZeroExt.fst ((A.coeff 0).coeff 0) = 0 →
        pullSection (X.fromSpecResidueField x) L s = 0)) :
    ¬ (type_of% @OMA.S_mo_383184.main) := by
  intro H
  let c := IsLocalRing.closedPoint (DualNumber k)
  have he := H X _ f L hf hl (by
    intro s
    have e : s = c := (OMA.partial_8 k).elim s c
    rw [e]
    exact hF)
  have hv := OMA.partial_6 f L c (fun U h => (IsLocalRing.closedPoint_mem_iff U).mp h) he
  obtain ⟨s,hs⟩ := hv.1 x
  obtain ⟨A,B,Q,h,h'⟩ := hcharts s
  exact hs (h' (OMA.partial_9 A B Q h))

