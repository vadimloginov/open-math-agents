import OMAStatements.S_mo_423142
import Mathlib

-- Problem: mo-423142
-- Upstream: https://mathoverflow.net/questions/423142
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_423142
open OMA.S_mo_423142
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

lemma uniq (I : Ideal R) (hr : 1 ≤ r) (e : M ≃ₗ[R] (Fin r → R ⧸ I)) :
    I = annIdeal R M := by
  ext a
  constructor
  · intro ha m
    apply e.injective
    rw [map_smul, map_zero]
    funext i
    change Ideal.Quotient.mk I a * e m i = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
  · intro ha
    have h := congrArg e (ha (e.symm (fun _ => 1)))
    rw [map_smul, e.apply_symm_apply, map_zero] at h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h' := congrFun h ⟨0, hr⟩
    change Ideal.Quotient.mk I a * 1 = 0 at h'
    simpa using h'

lemma lower (p : (Fin r → R) →ₗ[R] M) (hr : 1 ≤ r) :
    annIdeal R M ≤ entryIdeal p.ker := by
  intro a ha
  apply Ideal.subset_span
  refine ⟨a • (fun _ => (1 : R)), LinearMap.mem_ker.mpr ?_, ⟨0, hr⟩, ?_⟩
  · rw [map_smul, ha]
  · simp

lemma entries (p : (Fin r → R) →ₗ[R] M) (I : Ideal R) :
    entryIdeal p.ker ≤ I ↔ ∀ v ∈ p.ker, ∀ i, v i ∈ I := by
  rw [entryIdeal, Ideal.span_le]
  constructor
  · exact fun h v hv i => h ⟨v,hv,i,rfl⟩
  · rintro h _ ⟨v,hv,i,rfl⟩
    exact h v hv i

lemma presentation (hr : 1 ≤ r) :
    Nonempty (M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M)) ↔
      ∃ p : (Fin r → R) →ₗ[R] M, Function.Surjective p ∧ entryIdeal p.ker = annIdeal R M := by
  let I := annIdeal R M
  let q : (Fin r → R) →ₗ[R] (Fin r → R ⧸ I) :=
    LinearMap.pi fun i => I.mkQ.comp (LinearMap.proj i)
  have qs : Function.Surjective q := by
    intro w
    choose v hv using fun i => I.mkQ_surjective (w i)
    exact ⟨v, funext hv⟩
  have qk (v) : v ∈ q.ker ↔ ∀ i, v i ∈ I := by
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.toLinearMap.comp q, e.symm.surjective.comp qs,
      le_antisymm ((entries _ _).mpr ?_) (lower _ hr)⟩
    intro v hv
    apply (qk v).mp
    apply LinearMap.mem_ker.mpr
    apply e.symm.injective
    rw [map_zero]
    exact LinearMap.mem_ker.mp hv
  · rintro ⟨p,hp,he⟩
    have hk : p.ker = q.ker := by
      ext v
      rw [qk]
      constructor
      · exact (entries p I).mp he.le v
      · intro hv
        apply LinearMap.mem_ker.mpr
        have hd : (∑ i, v i • (Pi.single i (1 : R) : Fin r → R)) = v := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        rw [← hd, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hv i]
    exact ⟨(p.quotKerEquivOfSurjective hp).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective qs))⟩

lemma fiber (p : (Fin r → R) →ₗ[R] M) (hp : Function.Surjective p) :
    HasConstFiberRank p ↔ entryIdeal p.ker ≤ (annIdeal R M).radical := by
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  exact ⟨fun h P hP => (entries p P).mpr (h.2 P hP.2 hP.1),
    fun h => ⟨hp, fun P hP hle => (entries p P).mp (h P ⟨hle,hP⟩)⟩⟩

abbrev D := ZMod 4 × ZMod 2

lemma annD : annIdeal ℤ D = Ideal.span {(4 : ℤ)} := by
  ext a
  rw [Ideal.mem_span_singleton]
  constructor
  · intro h
    have ha := congrArg Prod.fst (h ((1 : ZMod 4), (0 : ZMod 2)))
    change a • (1 : ZMod 4) = 0 at ha
    rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
    exact ha
  · rintro ⟨b,rfl⟩ ⟨x,y⟩
    apply Prod.ext
    · change (4 * b) • x = 0
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, show (4 : ZMod 4) = 0 by decide, zero_mul, zero_mul]
    · change (4 * b) • y = 0
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, show (4 : ZMod 2) = 0 by decide, zero_mul, zero_mul]

lemma constD : ∃ p : (Fin 2 → ℤ) →ₗ[ℤ] D, HasConstFiberRank p := by
  let p : (Fin 2 → ℤ) →ₗ[ℤ] D :=
    { toFun := fun v => (v 0, v 1)
      map_add' := by intros; simp
      map_smul' := by intros; simp [zsmul_eq_mul] }
  refine ⟨p, ?_, ?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
    obtain ⟨b,hb⟩ := ZMod.intCast_surjective y
    exact ⟨![a,b], Prod.ext ha hb⟩
  · intro P hP hle v hv i
    rw [annD, Ideal.span_singleton_le_iff_mem] at hle
    have ht : (2 : ℤ) ∈ P := by
      rcases hP.mem_or_mem (show (2 : ℤ) * 2 ∈ P by norm_num; exact hle) with h | h <;> exact h
    rw [LinearMap.mem_ker] at hv
    have hleMultiples (J : Ideal ℤ) {a b : ℤ} (ha : a ∈ J) (hd : a ∣ b) : b ∈ J :=
      by obtain ⟨c,rfl⟩ := hd; exact J.mul_mem_right c ha
    fin_cases i
    · exact hleMultiples P hle ((ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) 4).mp
        (congrArg Prod.fst hv))
    · exact hleMultiples P ht ((ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) 2).mp
        (congrArg Prod.snd hv))

lemma noFree (r : ℕ) : ¬ IsFreeOverSubscheme ℤ D r := by
  rintro ⟨I,⟨e⟩⟩
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_fun, Nat.card_fin, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, ZMod.card] at hc
  by_cases hr : 1 ≤ r
  · rw [uniq I hr e, annD, Nat.card_congr (Int.quotientSpanEquivZMod 4).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card] at hc
    change 4 * 2 = 4 ^ r at hc
    rcases r with _ | _ | r
    · omega
    · norm_num at hc
    · rw [pow_add] at hc
      omega
  · rw [show r = 0 by omega, pow_zero] at hc
    omega
end OMA.Aux_mo_423142

open OMA.S_mo_423142 OMA.Aux_mo_423142

theorem OMA.solution : type_of% @OMA.S_mo_423142.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, annD, constD, noFree⟩
  · rintro R M _ _ _ I r hr ⟨e⟩
    exact uniq I hr e
  · intro R M _ _ _ r hr
    have h : IsFreeOverSubscheme R M r ↔
        Nonempty (M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M)) := by
      constructor
      · rintro ⟨I,⟨e⟩⟩
        rw [← uniq I hr e]
        exact ⟨e⟩
      · exact fun he => ⟨_,he⟩
    exact ⟨h, h.trans (presentation hr)⟩
  · intro R M _ _ _ r p hp
    exact fiber p hp
  · intro R M _ _ _ r hr
    constructor
    · rintro ⟨I,hi,⟨e⟩⟩
      have hu := uniq I hr e
      subst I
      obtain ⟨p,hp,he⟩ := (presentation hr).mp ⟨e⟩
      exact ⟨hi,p,(fiber p hp).mpr (by rw [hi,he])⟩
    · rintro ⟨hi,p,hp⟩
      have he := (fiber p hp.1).mp hp
      rw [hi] at he
      exact ⟨_,hi,(presentation hr).mpr ⟨p,hp.1,le_antisymm he (lower p hr)⟩⟩
