import OMAStatements.S_mo_427555
import Mathlib

-- Problem: mo-427555
-- Upstream: https://mathoverflow.net/questions/427555
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_427555
open OMA.S_mo_427555
open scoped RestrictedProduct

section
variable {A : Type*} [CommRing A]

lemma kill (e : A) (x : A ⧸ Ideal.span ({e} : Set A)) : e • x = 0 := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton e)), zero_mul]

lemma nonfree (e : A) (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1)
    (n : ℕ) : IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A)) := by
  classical
  constructor
  intro f
  let I := Ideal.span ({e} : Set A)
  let J := Ideal.span ({1-e} : Set A)
  rcases subsingleton_or_nontrivial (Fin n) with hs | hn
  · let x : SplitCover e := (0, 1, 0)
    let y : SplitCover e := (0, 0, 1)
    have hx : (1-e) • x = 0 := by
      apply f.injective
      rw [map_smul, map_zero]
      funext i
      have hh : f x i • y = f y i • x := by
        apply f.injective
        rw [map_smul, map_smul]
        funext j
        rw [Subsingleton.elim j i]
        exact mul_comm _ _
      have hz : f x i • (1 : A ⧸ I) = f y i • (0 : A ⧸ I) :=
        congrArg (fun z : SplitCover e => z.2.2) hh
      rw [smul_zero, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at hz
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      change (1-e) * f x i = 0
      rw [ha, ← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]
    have hz : (1-e) • (1 : A ⧸ I) = 0 := congrArg (fun z : SplitCover e => z.2.1) hx
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at hz
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    apply h1
    have hh : e * (1-e) = 1-e := by rw [ha, ← mul_assoc, he.eq]
    rw [mul_sub, mul_one, he.eq, sub_self] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  · obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin n)
    let z : SplitCover e := (1,0,0)
    have gen (u : Fin n → A) : ∃ a : A, a • f z = e • u := by
      obtain ⟨w,rfl⟩ := f.surjective u
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (I := J) (e • w.1)
      refine ⟨a, ?_⟩
      rw [← map_smul, ← map_smul]
      apply congrArg f
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change a • (1 : A ⧸ J) = e • w.1
        rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, ha]
      · exact (smul_zero a).trans (kill e w.2.1).symm
      · exact (smul_zero a).trans (kill e w.2.2).symm
    obtain ⟨a,ha⟩ := gen (Pi.single i 1)
    obtain ⟨b,hb⟩ := gen (Pi.single j 1)
    have ai := congrFun ha i
    have aj := congrFun ha j
    have bi := congrFun hb i
    have bj := congrFun hb j
    simp [hij, Ne.symm hij] at ai aj bi bj
    apply h0
    calc
      e = e * e := he.eq.symm
      _ = (a * f z i) * (b * f z j) := by rw [ai,bj]
      _ = (a * f z j) * (b * f z i) := by ring
      _ = 0 := by rw [aj, zero_mul]
end

open RestrictedProduct PrimeSpectrum

lemma general :
    ∀ {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
        (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
        (O : ∀ i, S i),
        let A := Πʳ i, [F i, O i]
        Nonempty (Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
        (Nontrivial ι → ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
        (∀ v : ι,
          let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
          Function.Surjective ev ∧
          (RingHom.ker ev).IsMaximal ∧
          Nonempty (A ⧸ RingHom.ker ev ≃+* F v) ∧
          ∃ hp : (RingHom.ker ev).IsPrime,
            IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
        (Nontrivial ι →
          ∃ e : A, IsIdempotentElem e ∧
            ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A))) := by
  classical
  intro ι F instF S instS instO O
  let A := Πʳ i, [F i, O i]
  let ev (v : ι) : A →+* F v := evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
  have sur (v : ι) : Function.Surjective (ev v) :=
    fun a => ⟨single O v a, single_eq_same O v a⟩
  have mx (v : ι) := RingHom.ker_isMaximal_of_surjective (ev v) (sur v)
  let p (v : ι) : PrimeSpectrum A := ⟨_, (mx v).isPrime⟩
  let d (v : ι) : A := single O v 1
  have diag (v : ι) : ev v (d v) = 1 := single_eq_same O v 1
  have off {v w : ι} (h : v ≠ w) : ev w (d v) = 0 := by
    change (single O v (1 : F v)) w = 0
    simp [single_eq_of_ne' O _ h]
  have idem (v : ι) : IsIdempotentElem (d v) := by
    change d v * single O v 1 = single O v 1
    rw [← mul_single, mul_one]
    exact congrArg (single O v) (diag v)
  have iso (v : ι) : IsClopen ({p v} : Set (PrimeSpectrum A)) := by
    refine PrimeSpectrum.isClopen_iff.mpr ⟨d v, idem v, ?_⟩
    ext q
    rw [Set.mem_singleton_iff]
    change q = p v ↔ d v ∉ q.asIdeal
    constructor
    · rintro rfl
      change ¬ ev v (d v) = 0
      rw [diag]
      exact one_ne_zero
    · intro h
      apply PrimeSpectrum.ext
      symm
      apply (mx v).eq_of_le q.isPrime.ne_top
      intro x hx
      change ev v x = 0 at hx
      have hz : x * d v = 0 := by
        change x * single O v 1 = 0
        rw [← mul_single, mul_one]
        change single O v (ev v x) = 0
        rw [hx]
        simp
      exact (q.isPrime.mem_or_mem (show x * d v ∈ q.asIdeal by rw [hz]; exact q.asIdeal.zero_mem)).resolve_right h
  refine ⟨?_, ?_, fun v => ⟨sur v, mx v, ⟨RingHom.quotientKerEquivOfSurjective (sur v)⟩,
    (mx v).isPrime, iso v⟩, ?_⟩
  · let D := {x : A // IsIdempotentElem x}
    let c (s : Set ι) : A := ⟨fun i => if i ∈ s then 1 else 0,
      Filter.Eventually.of_forall fun i => by by_cases h : i ∈ s <;> simp [h]⟩
    have val (s : Set ι) (i : ι) : ev i (c s) = if i ∈ s then 1 else 0 := rfl
    have ci (s : Set ι) : IsIdempotentElem (c s) := by
      apply RestrictedProduct.ext
      intro i
      change ev i (c s * c s) = ev i (c s)
      rw [map_mul, val]
      split <;> simp
    refine ⟨OrderIso.trans (β := D) ?_ PrimeSpectrum.isIdempotentElemEquivClopens⟩
    refine { toFun := fun s => ⟨c s, ci s⟩
             invFun := fun x => {i | ev i x.val = 1}
             left_inv := ?_
             right_inv := ?_
             map_rel_iff' := ?_ }
    · intro s
      ext i
      simp [val]
    · intro x
      apply Subtype.ext
      apply RestrictedProduct.ext
      intro i
      change ev i (c {j | ev j x.val = 1}) = ev i x.val
      rw [val]
      simp only [Set.mem_ofPred]
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp (x.property.map (ev i)) with h | h <;> simp [h]
    · intro s t
      change c s * c t = c s ↔ s ⊆ t
      constructor
      · intro h i hi
        have hh := congrArg (ev i) h
        simp [val,hi] at hh
        exact hh
      · intro h
        apply RestrictedProduct.ext
        intro i
        change ev i (c s * c t) = ev i (c s)
        by_cases hi : i ∈ s
        · simp [val, hi, h hi]
        · simp [val, hi]
  · intro hn hc
    obtain ⟨v,w,h⟩ := exists_pair_ne ι
    have hp : p w = p v := Set.mem_singleton_iff.mp
      (show p w ∈ ({p v} : Set (PrimeSpectrum A)) by
        rw [(iso v).eq_univ (Set.singleton_nonempty _)]
        trivial)
    have hm : d v ∈ (p w).asIdeal := off h
    rw [hp] at hm
    exact one_ne_zero ((diag v).symm.trans (show ev v (d v) = 0 from hm))
  · intro hn
    obtain ⟨v,w,h⟩ := exists_pair_ne ι
    refine ⟨d v, idem v, nonfree _ (idem v) ?_ ?_⟩
    · intro hz
      have hh := diag v
      rw [hz, map_zero] at hh
      exact zero_ne_one hh
    · intro hz
      have hh := off h
      rw [hz, map_one] at hh
      exact one_ne_zero hh

end OMA.Aux_mo_427555

open OMA.Aux_mo_427555

theorem OMA.solution : type_of% @OMA.S_mo_427555.main := by
  constructor
  · exact @general
  · intro R _ _ K _ _ _
    exact general (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletion K)
      _ (fun v => v.adicCompletionIntegers K)
