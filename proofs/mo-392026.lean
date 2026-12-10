import OMAStatements.S_mo_392026
import Mathlib

-- Problem: mo-392026
-- Upstream: https://mathoverflow.net/questions/392026
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_392026
open MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K] {d : ℕ} {M : Type}
  [AddCommGroup M] [Module K M] [Module (MvPolynomial (Fin d) K) M]
  [IsScalarTower K (MvPolynomial (Fin d) K) M]
  {q : ℕ} (u : Fin q → M)

noncomputable def box (n : ℕ) : Submodule K M :=
  Submodule.span K {x | ∃ (a : Fin d →₀ ℕ) (j : Fin q), (∀ i, a i ≤ n) ∧
    x = monomial a (1 : K) • u j}

omit [IsScalarTower K (MvPolynomial (Fin d) K) M] in
theorem box_mono {n m : ℕ} (h : n ≤ m) : box (K := K) (d := d) u n ≤ box (K := K) (d := d) u m := by
  apply Submodule.span_le.mpr
  rintro x ⟨a,j,ha,rfl⟩
  exact Submodule.subset_span ⟨a,j,fun i => (ha i).trans h,rfl⟩

omit [IsScalarTower K (MvPolynomial (Fin d) K) M] in
theorem box_rank (n : ℕ) : Module.rank K (box (K := K) (d := d) u n) ≤ ((q * (n+1)^d : ℕ) : Cardinal) := by
  classical
  let f : Fin q × (Fin d → Fin (n+1)) → M := fun p =>
    monomial (Finsupp.equivFunOnFinite.symm (fun i => (p.2 i : ℕ))) (1 : K) • u p.1
  have h : {x | ∃ (a : Fin d →₀ ℕ) (j : Fin q), (∀ i, a i ≤ n) ∧
    x = monomial a (1 : K) • u j} = Set.range f := by
    ext x
    constructor
    · rintro ⟨a,j,ha,rfl⟩
      refine ⟨(j,fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩), ?_⟩
      simp [f]
    · rintro ⟨⟨j,a⟩,rfl⟩
      refine ⟨_,j,?_,rfl⟩
      intro i
      exact Nat.le_of_lt_succ (a i).isLt
  rw [box,h]
  refine (rank_span_le _).trans (Cardinal.mk_range_le.trans ?_)
  simp

theorem monomial_box {a : Fin d →₀ ℕ} {n b : ℕ} (ha : ∀ i, a i ≤ b)
    {x : M} (hx : x ∈ box (K := K) (d := d) u n) : monomial a (1 : K) • x ∈ box (K := K) (d := d) u (b+n) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,j,hc,rfl⟩ := hx
    rw [← mul_smul, monomial_mul, one_mul]
    exact Submodule.subset_span ⟨a+c,j,fun i => Nat.add_le_add (ha i) (hc i),rfl⟩
  | zero => simp
  | add x y hx hy ihx ihy => rw [smul_add]; exact (box (K := K) (d := d) u _).add_mem ihx ihy
  | smul k x hx ih =>
    rw [smul_comm (monomial a (1 : K)) k]
    exact (box (K := K) (d := d) u _).smul_mem k ih

theorem exists_mem_box (hu : Submodule.span (MvPolynomial (Fin d) K) (Set.range u) = ⊤)
    (x : M) : ∃ n, x ∈ box (K := K) (d := d) u n := by
  classical
  have hx : x ∈ Submodule.span (MvPolynomial (Fin d) K) (Set.range u) := by rw [hu]; trivial
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  let N := ∑ j, ∑ a ∈ (c j).support, ∑ i, a i
  refine ⟨N, ?_⟩
  rw [← hc]
  apply Submodule.sum_mem
  intro j hj
  rw [(c j).as_sum, Finset.sum_smul]
  apply Submodule.sum_mem
  intro a ha
  have h : ∀ i, a i ≤ N := by
    intro i
    exact (Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (f := fun a : Fin d →₀ ℕ => ∑ i, a i) (fun _ _ => Nat.zero_le _) ha).trans
        (Finset.single_le_sum (f := fun j => ∑ a ∈ (c j).support, ∑ i, a i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  rw [show monomial a (coeff a (c j)) = C (coeff a (c j)) * monomial a 1 by rw [C_mul_monomial, mul_one], ← MvPolynomial.algebraMap_eq, mul_smul, algebraMap_smul]
  exact (box (K := K) (d := d) u N).smul_mem _ (Submodule.subset_span ⟨a,j,h,rfl⟩)

end OMA.Aux_mo_392026

namespace OMA.Aux_mo_392026
open MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K] {d s r : ℕ} {M : Type}
  [AddCommGroup M] [Module K M] [Module (MvPolynomial (Fin d) K) M]
  [IsScalarTower K (MvPolynomial (Fin d) K) M]
  [Module (MvPolynomial (Fin s) K) M] [IsScalarTower K (MvPolynomial (Fin s) K) M]
  [SMulCommClass (MvPolynomial (Fin s) K) (MvPolynomial (Fin d) K) M]
  {q : ℕ} (u : Fin q → M)

theorem X_box {D : ℕ}
    (hD : ∀ (i : Fin s) (j : Fin q), X (R := K) i • u j ∈ box (d := d) (K := K) u D)
    (i : Fin s) {n : ℕ} {x : M} (hx : x ∈ box (d := d) (K := K) u n) :
    X (R := K) i • x ∈ box (d := d) (K := K) u (n+D) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,j,ha,rfl⟩ := hx
    rw [smul_comm (X (R := K) i)]
    exact monomial_box u ha (hD i j)
  | zero => simp
  | add x y hx hy ihx ihy => rw [smul_add]; exact (box _ _).add_mem ihx ihy
  | smul k x hx ih => rw [smul_comm (X (R := K) i) k]; exact (box _ _).smul_mem k ih

theorem all_monomial_box {D : ℕ}
    (hD : ∀ (i : Fin s) (j : Fin q), X (R := K) i • u j ∈ box (d := d) (K := K) u D)
    (a : Fin s →₀ ℕ) (n : ℕ) (x : M) (hx : x ∈ box (d := d) (K := K) u n) :
    monomial a (1 : K) • x ∈ box (d := d) (K := K) u ((∑ i, a i)*D+n) := by
  classical
  induction a using Finsupp.induction_linear generalizing n x with
  | zero => simpa using hx
  | add a b iha ihb =>
    rw [← show monomial a (1 : K) * monomial b 1 = monomial (a+b) 1 by rw [monomial_mul, one_mul],
      mul_smul]
    have h := iha _ _ (ihb n x hx)
    simpa only [Finsupp.add_apply, Finset.sum_add_distrib, add_mul, add_assoc] using h
  | single i k =>
    rw [← X_pow_eq_monomial]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', mul_smul]
      convert X_box u hD i ih using 2; ring

theorem growth {l : ℕ} (m : Fin l → M) (part : Fin s → Fin r)
    (hu : Submodule.span (MvPolynomial (Fin d) K) (Set.range u) = ⊤) :
    ∃ C : ℕ, ∀ (lam : Fin r → ℕ) (e : ℕ), d ≤ e →
      Module.rank K (OMA.S_mo_392026.filt (K := K) part m lam) ≤
      ((C * (1 + ∑ i, lam i)^e : ℕ) : Cardinal) := by
  classical
  choose N hN using fun j => exists_mem_box u hu (m j)
  choose B hB using fun (i : Fin s) (j : Fin q) => exists_mem_box u hu (X (R := K) i • u j)
  let D := (∑ j, N j) + ∑ i, ∑ j, B i j
  have hDm (j : Fin l) : m j ∈ box (d := d) (K := K) u D :=
    box_mono u ((Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_right _ _)) (hN j)
  have hDB (i : Fin s) (j : Fin q) : X (R := K) i • u j ∈ box (d := d) (K := K) u D :=
    box_mono u ((Finset.single_le_sum (f := B i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, B i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))) (hB i j)
  refine ⟨q*(D+1)^d, fun lam e he => ?_⟩
  let L := ∑ i, lam i
  have hf : OMA.S_mo_392026.filt (K := K) part m lam ≤ box (d := d) (K := K) u (D*(1+L)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,a,ha,rfl⟩
    have ha' : ∑ i, a i ≤ L := by
      rw [← Finset.sum_fiberwise Finset.univ part (fun i => a i)]
      exact Finset.sum_le_sum fun i _ => ha i
    apply box_mono (K := K) (d := d) u ?_ (all_monomial_box u hDB a D (m j) (hDm j))
    calc
      (∑ i, a i)*D+D ≤ L*D+D := Nat.add_le_add_right (Nat.mul_le_mul_right _ ha') _
      _ = D*(1+L) := by ring
  refine (Submodule.rank_mono hf).trans ((box_rank u (D*(1+L))).trans ?_)
  exact_mod_cast (calc
    q * (D*(1+L)+1)^d ≤ q * ((D+1)*(1+L))^d := by
      gcongr
      rw [Nat.add_mul D 1, one_mul]; omega
    _ = q*(D+1)^d*(1+L)^d := by rw [mul_pow, mul_assoc]
    _ ≤ q*(D+1)^d*(1+L)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he))

end OMA.Aux_mo_392026

namespace OMA.Aux_mo_392026

theorem dim_lower {K : Type} [Field K] {d : ℕ} {A : Type} [CommRing A]
    [Algebra (MvPolynomial (Fin d) K) A] [Module.Finite (MvPolynomial (Fin d) K) A]
    (hg : Function.Injective (algebraMap (MvPolynomial (Fin d) K) A)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim A := by
  let P := MvPolynomial (Fin d) K
  let : Algebra.IsIntegral P A := Algebra.IsIntegral.of_finite P A
  have hdim : ringKrullDim P = d := by
    simp [P, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  obtain ⟨c,hc⟩ := Order.le_krullDim_iff.mp (show (d : WithBot ℕ∞) ≤ ringKrullDim P from hdim.ge)
  have hker : Ideal.comap (algebraMap P A) ⊥ ≤ c.head.asIdeal := by
    intro x hx
    have hz : algebraMap P A x = 0 := by simpa using hx
    have : x = 0 := hg (by simpa using hz)
    simp [this]
  obtain ⟨Q,_,hQ,hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral c.head.asIdeal (⊥ : Ideal A) hker
  let : Q.IsPrime := hQ
  let : Q.LiesOver c.head.asIdeal := (Ideal.liesOver_iff _ _).mpr hQc.symm
  obtain ⟨L,hL,_,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp c Q
  exact Order.le_krullDim_iff.mpr ⟨L,hL.trans hc⟩

end OMA.Aux_mo_392026

theorem OMA.solution : type_of% @OMA.S_mo_392026.main := by
  classical
  intro K _ s r part M _ _ _ _ l m hm
  let S := MvPolynomial (Fin s) K
  by_cases hM : Subsingleton M
  · let := hM
    exact ⟨0, fun lam e he => by simp⟩
  let : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
  let : Module.Finite S M := ⟨hm ▸ Submodule.fg_span (Set.finite_range m)⟩
  let I := Module.annihilator S M
  let A := S ⧸ I
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr ((Module.annihilator_eq_top_iff (R := S) (M := M)).not.mpr hM)
  obtain ⟨d,g,hg,hgf⟩ := exists_finite_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := g.toRingHom.toAlgebra
  let : Module P A := Algebra.toModule
  let : Module.Finite P A := hgf
  have hdim := OMA.Aux_mo_392026.dim_lower (K := K) (d := d) (A := A) hg
  let ht := Module.isTorsionBySet_annihilator S M
  let : Module A M := ht.module
  let : Module.Finite A M := Module.Finite.of_surjective ht.semilinearMap Function.surjective_id
  let : IsScalarTower K A M := ht.isScalarTower
  let : Module P M := Module.compHom M g.toRingHom
  let : IsScalarTower P A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : Module.Finite P M := Module.Finite.trans A M
  let : IsScalarTower K P M := IsScalarTower.of_algebraMap_smul (fun k x => by
    change g (algebraMap K P k) • x = k • x
    rw [g.commutes, algebraMap_smul])
  let : SMulCommClass S P M := ⟨fun a b x => by
    change (Ideal.Quotient.mk I a) • (g b • x) = g b • ((Ideal.Quotient.mk I a) • x)
    exact smul_comm _ _ _⟩
  obtain ⟨q,u,hu⟩ := Module.Finite.exists_fin (R := P) (M := M)
  obtain ⟨C,hC⟩ := OMA.Aux_mo_392026.growth (K := K) (d := d) (s := s) u m part hu
  refine ⟨C,fun lam e he => hC lam e ?_⟩
  have h : (d : WithBot ℕ∞) ≤ e := hdim.trans (by
    rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    exact he)
  exact_mod_cast h
