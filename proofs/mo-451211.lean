import OMAStatements.S_mo_451211
import Mathlib

-- Problem: mo-451211
-- Upstream: https://mathoverflow.net/questions/451211
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_451211
open OMA.S_mo_451211 MvPolynomial Finset
variable {n : ℕ} {k : Type} [Field k]

lemma fibers (a b : Fin n → k) :
    vietaMap n k b = vietaMap n k a ↔ ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ := by
  classical
  constructor
  · intro h
    have hm : univ.val.map b = univ.val.map a := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map b),
        ← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map a),
        Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
      simp only [Multiset.card_map, ← Finset.card_def, card_univ, Fintype.card_fin]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have he : (univ.val.map b).esymm j = (univ.val.map a).esymm j := by
        rw [← aeval_esymm_eq_multiset_esymm (σ := Fin n) (R := k),
          ← aeval_esymm_eq_multiset_esymm (σ := Fin n) (R := k)]
        cases j with
        | zero => simp
        | succ i =>
          exact congrFun h ⟨i, by simp only [mem_range] at hj; omega⟩
      rw [he]
    have hc (x : k) : Fintype.card {i // b i = x} = Fintype.card {i // a i = x} := by
      have hh := congrArg (Multiset.count x) hm
      rw [Multiset.count_map, Multiset.count_map] at hh
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa only [eq_comm (a := x), card_def, filter_val] using hh
    let e := fun x => Fintype.equivOfCardEq (hc x)
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ, rfl⟩
    funext i
    unfold vietaMap
    rw [← eval_rename, esymm_isSymmetric _ _ _ σ]

def pairs (n : ℕ) := univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

def act (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

lemma inside (σ : Equiv.Perm (Fin n)) (p) (hp : p ∈ pairs n) : act σ p ∈ pairs n := by
  simp [pairs] at hp
  have hn := σ.injective.ne hp.ne
  unfold act
  split <;> simp [pairs] <;> order

lemma undo (σ : Equiv.Perm (Fin n)) (p) (hp : p ∈ pairs n) : act σ.symm (act σ p) = p := by
  simp [pairs] at hp
  unfold act
  split <;> simp [hp, hp.not_gt]

lemma symmD : IsSymmetric (discriminantPoly n k) := by
  intro σ
  unfold discriminantPoly
  rw [map_prod]
  refine prod_bij' (fun p _ => act σ p) (fun p _ => act σ.symm p)
    (inside σ) (inside σ.symm) (undo σ) (undo σ.symm) ?_
  intro p _
  unfold act
  split <;> simp [sub_sq_comm]

lemma free (a : Fin n → k) :
    eval a (discriminantPoly n k) ≠ 0 ↔
      ∀ σ : Equiv.Perm (Fin n), a ∘ σ = a → σ = 1 := by
  simp only [discriminantPoly, map_prod, prod_ne_zero_iff, mem_filter, mem_univ,
    true_and, map_pow, map_sub, eval_X, ne_eq, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h σ hs
    apply Equiv.ext
    intro i
    have e : a (σ i) = a i := congrFun hs i
    rcases lt_trichotomy (σ i) i with hl | he | hg
    · exact (h (σ i, i) hl e).elim
    · exact he
    · exact (h (i, σ i) hg e.symm).elim
  · rintro h ⟨i,j⟩ hij he
    change a i = a j at he
    have hs : a ∘ Equiv.swap i j = a := by
      funext x
      by_cases hi : x = i
      · simp [hi, he]
      by_cases hj : x = j
      · simp [hj, he]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    have hh := DFunLike.congr_fun (h _ hs) i
    exact hij.ne (by simpa using hh.symm)

noncomputable abbrev action (n : ℕ) (k : Type) [Field k] :
    MulSemiringAction (Equiv.Perm (Fin n)) (MvPolynomial (Fin n) k) where
  smul σ p := rename σ p
  one_smul p := rename_id_apply p
  mul_smul σ τ p := (rename_rename τ σ p).symm
  smul_zero σ := map_zero (rename σ)
  smul_add σ := map_add (rename σ)
  smul_one σ := map_one (rename σ)
  smul_mul σ := map_mul (rename σ)

end OMA.Aux_mo_451211

open OMA.Aux_mo_451211 OMA.S_mo_451211 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_451211.main := by
  intro n k inst
  have hb := esymmAlgHom_fin_bijective k n
  have hr : AlgHom.range (vietaHom n k) = symmetricSubalgebra (Fin n) k := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact (esymmAlgHom (Fin n) k n q).property
    · intro hp
      obtain ⟨q, hq⟩ := hb.2 ⟨p, hp⟩
      exact ⟨q, congrArg Subtype.val hq⟩
  refine ⟨Subtype.val_injective.comp hb.1, hr, ?_, ?_⟩
  · have hd : discriminantPoly n k ∈ AlgHom.range (vietaHom n k) := by
      rw [hr]
      exact symmD
    obtain ⟨d, hd⟩ := hd
    refine ⟨d, ?_, hd, fibers, fun a => ?_⟩
    · intro hz
      rw [hz, map_zero] at hd
      apply absurd hd.symm
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hp).2.ne))
    · have he : (aeval a).comp (vietaHom n k) = aeval (vietaMap n k a) := by
        ext i
        simp [vietaHom, esymmAlgHom, vietaMap, aeval_eq_eval]
      rw [← free, ← hd]
      exact Iff.of_eq (congrArg (fun f : MvPolynomial (Fin n) k →ₐ[k] k => f d ≠ 0) he).symm
  · let G := Equiv.Perm (Fin n)
    let B := MvPolynomial (Fin n) k
    let L := FractionRing B
    let := action n k
    let : FaithfulSMul G B := ⟨by
      intro σ τ h
      apply Equiv.ext
      intro i
      have hh : rename σ (X i : B) = rename τ (X i : B) := h (X i)
      rw [rename_X, rename_X] at hh
      exact X_injective hh⟩
    let := IsFractionRing.mulSemiringAction G B L
    let := IsFractionRing.faithfulSMul G B L
    refine ⟨FixedPoints.subfield G L, ?_, ?_, ⟨FixedPoints.toAlgAutMulEquiv G L⟩⟩
    · intro p
      rw [hr]
      change (∀ σ : G, σ • algebraMap B L p = algebraMap B L p) ↔ IsSymmetric p
      simp only [← algebraMap.coe_smul', (IsFractionRing.injective B L).eq_iff]
      rfl
    · rw [FixedPoints.finrank_eq_card]
      simp [G, Fintype.card_perm]
