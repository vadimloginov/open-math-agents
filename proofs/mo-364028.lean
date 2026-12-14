import OMAStatements.S_mo_364028
import Mathlib

-- Problem: mo-364028
-- Upstream: https://mathoverflow.net/questions/364028
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped ComplexConjugate
open Polynomial


namespace OMA.Aux_mo_364028
open OMA.S_mo_364028 IntermediateField

lemma closedUnderConj {n : ℕ} {ζ : ℂ} (hn : 0 < n) (h : IsPrimitiveRoot ζ n)
    {z : ℂ} (hz : z ∈ cyclotomic ζ) : conj z ∈ cyclotomic ζ := by
  refine adjoin_induction ℚ (p := fun x _ => conj x ∈ cyclotomic ζ) ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain rfl : x = ζ := hx
    rw [← Complex.inv_eq_conj (h.norm'_eq_one hn.ne')]
    exact inv_mem (subset_adjoin ℚ _ (Set.mem_singleton _))
  · intro q
    change conj (q : ℂ) ∈ cyclotomic ζ
    rw [map_ratCast]
    exact (cyclotomic ζ).algebraMap_mem q
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [map_inv₀]
    exact inv_mem hx
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

lemma magSq (z : ℂ) : magnitude z ^ 2 = z * conj z := by
  rw [magnitude, ← Complex.ofReal_pow, Complex.sq_norm, Complex.mul_conj]

lemma rootIff (L : IntermediateField ℚ ℂ) (z : ℂ) :
    HasSquareRoot L (z * conj z) ↔ magnitude z ∈ L := by
  constructor
  · rintro ⟨y, hy⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((magSq z).trans hy.symm) with e | e
    · rw [e]
      exact y.property
    · rw [e]
      exact neg_mem y.property
  · exact fun h => ⟨⟨_, h⟩, magSq z⟩

lemma vanishes {L : IntermediateField ℚ ℂ} {z : ℂ} {a : L}
    (ha : (a : ℂ) = z * conj z) :
    aeval (magnitude z) (X ^ 2 - C a) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C, magSq, ← ha]
  exact sub_self _

lemma quadratic {L : IntermediateField ℚ ℂ} {z : ℂ} {a : L}
    (ha : (a : ℂ) = z * conj z) (h : ¬ HasSquareRoot L (z * conj z)) :
    Irreducible (X ^ 2 - C a) ∧ minpoly L (magnitude z) = X ^ 2 - C a := by
  have hi : Irreducible (X ^ 2 - C a) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    exact h ⟨b, (congrArg (fun t : L => (t : ℂ)) hb).trans ha⟩
  exact ⟨hi, (minpoly.eq_of_irreducible_of_monic hi (vanishes ha)
    (monic_X_pow_sub_C a (by decide))).symm⟩

lemma extendBasis {L : IntermediateField ℚ ℂ} {z : ℂ} (hz : z * conj z ∈ L)
    {ι : Type} (b : Module.Basis ι ℚ L) :
    ∃ c : Module.Basis (ι × Fin (stepDegree L z)) ℚ (stepField L z),
      ∀ j, (c j : ℂ) = (b j.1 : ℂ) * magnitude z ^ j.2.val := by
  classical
  let a : L := ⟨_, hz⟩
  have ha : (a : ℂ) = z * conj z := rfl
  have hi : IsIntegral L (magnitude z) :=
    ⟨_, monic_X_pow_sub_C a (by decide : 2 ≠ 0), vanishes ha⟩
  let pb := adjoin.powerBasis hi
  have hd : pb.dim = stepDegree L z := by
    change (minpoly L (magnitude z)).natDegree = _
    unfold stepDegree
    split
    · rename_i h
      let y : L := ⟨_, (rootIff L z).mp h⟩
      change (minpoly L (algebraMap L ℂ y)).natDegree = 1
      rw [minpoly.eq_X_sub_C, natDegree_X_sub_C]
    · rename_i h
      rw [(quadratic ha h).2, natDegree_X_pow_sub_C]
  let c := b.smulTower (pb.basis.reindex (finCongr hd))
  refine ⟨c, ?_⟩
  intro j
  change (c j : ℂ) = _
  unfold c
  rw [Module.Basis.smulTower_apply, Module.Basis.reindex_apply, pb.basis_eq_pow]
  rfl

lemma stepEq (L : IntermediateField ℚ ℂ) (z : ℂ) :
    stepField L z = L ⊔ adjoin ℚ {magnitude z} :=
  restrictScalars_adjoin_eq_sup ℚ L {magnitude z}

lemma fields (L : IntermediateField ℚ ℂ) (zs : List ℂ) :
    towerField L zs = L ⊔ adjoin ℚ (magnitude '' {z | z ∈ zs}) := by
  induction zs generalizing L with
  | nil => simp [towerField]
  | cons z zs ih =>
    have e : {x | x ∈ z :: zs} = insert z {x | x ∈ zs} := by ext; simp
    rw [towerField, ih, stepEq, sup_assoc,
      ← adjoin_union, e, Set.image_insert_eq, Set.singleton_union]

lemma bases (zs : List ℂ) (L : IntermediateField ℚ ℂ)
    (hzs : ∀ z ∈ zs, z * conj z ∈ L) (ι : Type) (b : Module.Basis ι ℚ L) :
    ∃ c : Module.Basis (towerIndex ι L zs) ℚ (towerField L zs),
      (∀ j, (c j : ℂ) = towerValues L (fun i => (b i : ℂ)) zs j) ∧
      (∀ i, ∃ j, (c j : ℂ) = (b i : ℂ)) := by
  induction zs generalizing L ι with
  | nil => exact ⟨b, fun _ => rfl, fun i => ⟨i, rfl⟩⟩
  | cons z zs ih =>
    obtain ⟨d, hd⟩ := extendBasis (hzs z (by simp)) b
    have le : L ≤ stepField L z := by
      rw [stepEq]
      exact le_sup_left
    obtain ⟨c, hc, he⟩ := ih (stepField L z)
      (fun x hx => le (hzs x (List.mem_cons_of_mem _ hx))) _ d
    refine ⟨c, ?_, ?_⟩
    · have eq := funext hd
      intro j
      exact (hc j).trans (congrArg (fun v => towerValues (stepField L z) v zs j) eq)
    · intro i
      have hp : 0 < stepDegree L z := by
        unfold stepDegree
        split <;> decide
      obtain ⟨j, hj⟩ := he (i, ⟨0, hp⟩)
      exact ⟨j, hj.trans ((hd _).trans (by simp))⟩

end OMA.Aux_mo_364028

open OMA.S_mo_364028 OMA.Aux_mo_364028 IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_364028.main := by
  intro n ζ hn h
  have prod : ∀ z ∈ cyclotomic ζ, z * conj z ∈ cyclotomic ζ :=
    fun _ hz => mul_mem hz (closedUnderConj hn h hz)
  constructor
  · intro L hl z hz
    exact ⟨⟨_, hl (prod z hz)⟩, rfl, magSq z, rootIff L z, quadratic rfl⟩
  · intro zs hz
    refine ⟨?_, bases zs (cyclotomic ζ) (fun z hm => prod z (hz z hm))⟩
    rw [fields, OMA.S_mo_364028.cyclotomic, ← adjoin_union, Set.singleton_union]
