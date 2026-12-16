import OMAStatements.S_mo_300822
import Mathlib

-- Problem: mo-300822
-- Upstream: https://mathoverflow.net/questions/300822
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMAX
open scoped RealInnerProductSpace
open Module

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Ctx {n r : ℕ} (P : RootPairing (Fin r) ℝ (E n) (E n)) where
  q : E n
  th : RootPairing.Aut P
  b : P.Base
  hM : ∀ i x, P.coroot' i x * ⟪P.root i, P.root i⟫ = 2 * ⟪P.root i, x⟫
  hq : ∀ i, ⟪P.root i, q⟫ ≠ 0
  hb : ∀ i, b.IsPos i ↔ 0 < ⟪P.root i, q⟫
  thth : th * th = 1
  thI : ∀ x y : E n, ⟪th • x, th • y⟫ = ⟪x, y⟫
  thq : th • q = q

variable {n r : ℕ} {P : RootPairing (Fin r) ℝ (E n) (E n)}

abbrev T (P : RootPairing (Fin r) ℝ (E n) (E n)) (i : Fin r) : RootPairing.Aut P :=
  RootPairing.Equiv.reflection P i

lemma T_smul (i : Fin r) (x : E n) : T P i • x = x - P.coroot' i x • P.root i := by
  change P.reflection i x = _
  rw [RootPairing.reflection_apply]

lemma aext {a b : RootPairing.Aut P} (h : ∀ x : E n, a • x = b • x) : a = b :=
  RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext h)

lemma root_smul (a : RootPairing.Aut P) (i : Fin r) : P.root (a • i) = a • P.root i :=
  (RootPairing.Hom.root_weightMap_apply _ _ _ _).symm

lemma TT (i : Fin r) : T P i * T P i = 1 := by
  rw [mul_eq_one_iff_inv_eq, RootPairing.Equiv.reflection_inv P i]

lemma Tinv (i : Fin r) : (T P i)⁻¹ = T P i := RootPairing.Equiv.reflection_inv P i

lemma TTs (i : Fin r) (x : E n) : T P i • T P i • x = x := by rw [← mul_smul, TT, one_smul]

lemma TTi (i j : Fin r) : T P i • T P i • j = j := by rw [← mul_smul, TT, one_smul]

lemma sm (a : RootPairing.Aut P) (t : ℝ) (x : E n) : a • (t • x) = t • (a • x) :=
  map_smul (RootPairing.Equiv.weightHom P a) t x

lemma rpos (P : RootPairing (Fin r) ℝ (E n) (E n)) (i : Fin r) :
    0 < ⟪P.root i, P.root i⟫ := real_inner_self_pos.2 (P.ne_zero i)

def Iso (a : RootPairing.Aut P) : Prop := ∀ x y : E n, ⟪a • x, a • y⟫ = ⟪x, y⟫

lemma Iso.mul {a b : RootPairing.Aut P} (ha : Iso a) (hb : Iso b) : Iso (a * b) := by
  intro x y; rw [mul_smul, mul_smul, ha, hb]

lemma Iso.inv {a : RootPairing.Aut P} (ha : Iso a) : Iso a⁻¹ := by
  intro x y; rw [← ha, smul_inv_smul, smul_inv_smul]

lemma Iso.adj {a : RootPairing.Aut P} (ha : Iso a) (x y : E n) : ⟪x, a • y⟫ = ⟪a⁻¹ • x, y⟫ := by
  rw [← ha (a⁻¹ • x) y, smul_inv_smul]

lemma exneg (P : RootPairing (Fin r) ℝ (E n) (E n)) (i : Fin r) :
    ∃ j, P.root j = - P.root i := ⟨P.reflectionPerm i i, by simp⟩

lemma Troot (i : Fin r) : T P i • P.root i = - P.root i := by
  change P.reflection i (P.root i) = _
  simp

lemma TTm (i : Fin r) (a : RootPairing.Aut P) : T P i * (T P i * a) = a := by
  rw [← mul_assoc, TT, one_mul]

lemma mem_perp {i : Fin r} {x : E n} : x ∈ LinearMap.ker (P.coroot' i) ↔ T P i • x = x := by
  rw [LinearMap.mem_ker, T_smul, sub_eq_self, smul_eq_zero, or_iff_left (P.ne_zero i)]

lemma perp_ge (i : Fin r) (K : Submodule ℝ (E n)) :
    finrank ℝ K ≤ finrank ℝ (K ⊓ LinearMap.ker (P.coroot' i) : Submodule ℝ (E n)) + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((P.coroot' i).domRestrict K)
  have h2 : finrank ℝ (LinearMap.range ((P.coroot' i).domRestrict K)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range ((P.coroot' i).domRestrict K))
  have h3 : finrank ℝ (LinearMap.ker ((P.coroot' i).domRestrict K)) ≤
      finrank ℝ (K ⊓ LinearMap.ker (P.coroot' i) : Submodule ℝ (E n)) := by
    rw [← Submodule.finrank_map_subtype_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  omega

lemma perp_lt {i : Fin r} {K : Submodule ℝ (E n)} (h : P.root i ∈ K) :
    finrank ℝ (K ⊓ LinearMap.ker (P.coroot' i) : Submodule ℝ (E n)) < finrank ℝ K := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro he
  rw [← he] at h
  have := mem_perp.1 h.2
  rw [Troot] at this
  have h3 : (2 : ℝ) • P.root i = 0 := by
    rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel _
  exact P.ne_zero i ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

lemma fin_conj {i : Fin r} {K L : Submodule ℝ (E n)} (h : ∀ x, x ∈ K ↔ T P i • x ∈ L) :
    finrank ℝ K = finrank ℝ L := by
  let e := RootPairing.Equiv.weightHom P (T P i)
  have : L = K.map e.toLinearMap := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · intro hy
      exact ⟨T P i • y, (h _).2 (by rw [TTs]; exact hy), TTs i y⟩
    · rintro ⟨x, hx, rfl⟩
      exact (h x).1 hx
  rw [this]
  exact (LinearEquiv.finrank_map_eq e K).symm

namespace Ctx
variable (C : Ctx P)
include C

lemma co_pos {i : Fin r} {x : E n} (h : 0 < ⟪P.root i, x⟫) : 0 < P.coroot' i x := by
  have h1 := C.hM i x
  have h2 := rpos P i
  by_contra h3
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h3)) h2.le]

lemma co_eq (i : Fin r) (x : E n) :
    P.coroot' i x = 2 * ⟪P.root i, x⟫ / ⟪P.root i, P.root i⟫ := by
  rw [eq_div_iff (rpos P i).ne', C.hM]

lemma isoT (i : Fin r) : Iso (T P i) := by
  intro x y
  rw [T_smul, T_smul]
  have h1 := C.hM i x
  have h2 := C.hM i y
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (P.root i) x]
  linear_combination (P.coroot' i y / 2) * h1 + (P.coroot' i x / 2) * h2

lemma conj {a : RootPairing.Aut P} (ha : Iso a) {i j : Fin r} (h : P.root j = a • P.root i) :
    a * T P i = T P j * a := by
  apply aext; intro x
  rw [mul_smul, mul_smul, T_smul, T_smul, smul_sub, sm, h]
  congr 2
  rw [C.co_eq, C.co_eq, h, ha, ha]

lemma Tneg {i j : Fin r} (h : P.root j = - P.root i) : T P j = T P i := by
  apply aext; intro x
  rw [T_smul, T_smul, C.co_eq, C.co_eq, h, inner_neg_left, inner_neg_neg, smul_neg, ← neg_smul]
  congr 2; ring

lemma ne0 {a : RootPairing.Aut P} (ha : Iso a) (i : Fin r) : ⟪P.root i, a • C.q⟫ ≠ 0 := by
  rw [ha.adj, ← root_smul]; exact C.hq _

open Classical in
noncomputable def Nn (a : RootPairing.Aut P) : Finset (Fin r) :=
  Finset.univ.filter fun i => 0 < ⟪P.root i, C.q⟫ ∧ ⟪P.root i, a • C.q⟫ < 0

noncomputable def len (a : RootPairing.Aut P) : ℕ := (C.Nn a).card

lemma memN {a : RootPairing.Aut P} {i : Fin r} :
    i ∈ C.Nn a ↔ 0 < ⟪P.root i, C.q⟫ ∧ ⟪P.root i, a • C.q⟫ < 0 := by
  classical
  simp [Nn]

lemma Tadj (i : Fin r) (x y : E n) : ⟪x, T P i • y⟫ = ⟪T P i • x, y⟫ := by
  rw [(C.isoT i).adj, Tinv]

lemma len_lt {a : RootPairing.Aut P} {i : Fin r}
    (h1 : 0 < ⟪P.root i, C.q⟫) (h2 : 0 < ⟪P.root i, a • C.q⟫) : C.len a < C.len (T P i * a) := by
  classical
  let f : Fin r → Fin r := fun j => if 0 < ⟪P.root (T P i • j), C.q⟫ then T P i • j else j
  have hTT : ∀ j : Fin r, T P i • T P i • j = j := TTi i
  have hinj : Set.InjOn f (C.Nn a) := by
    intro x hx y hy hxy
    have hx' := (C.memN.1 hx).1
    have hy' := (C.memN.1 hy).1
    simp only [f] at hxy
    split_ifs at hxy with g1 g2 g2
    · exact MulAction.injective _ hxy
    · exact absurd (by rw [← hxy, hTT]; exact hx') g2
    · exact absurd (by rw [hxy, hTT]; exact hy') g1
    · exact hxy
  rw [len, ← Finset.card_image_of_injOn hinj]
  apply Finset.card_lt_card
  have hsub : (C.Nn a).image f ⊆ C.Nn (T P i * a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hx1, hx2⟩ := C.memN.1 hx
    rw [C.memN, mul_smul, C.Tadj, ← root_smul]
    simp only [f]
    split_ifs with g
    · exact ⟨g, by rw [hTT]; exact hx2⟩
    · refine ⟨hx1, ?_⟩
      rw [root_smul, T_smul, inner_sub_left, real_inner_smul_left] at g ⊢
      have : 0 < P.coroot' i (P.root x) := by
        by_contra h3
        nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h3)) h1.le]
      nlinarith [mul_pos this h2]
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨i, ?_, ?_⟩
  · rw [C.memN, mul_smul, C.Tadj, Troot, inner_neg_left]
    exact ⟨h1, by linarith⟩
  · intro hi
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 hi
    obtain ⟨hx1, hx2⟩ := C.memN.1 hx
    simp only [f] at hxi
    split_ifs at hxi with g
    · have : x = T P i • i := (hTT x).symm.trans (congrArg (fun j => T P i • j) hxi)
      rw [this, root_smul, Troot, inner_neg_left] at hx1
      linarith
    · rw [hxi] at hx2; linarith

lemma simple_pos {i : Fin r} (hi : i ∈ C.b.support) : 0 < ⟪P.root i, C.q⟫ :=
  (C.hb i).1 (RootPairing.Base.isPos_of_mem_support hi)

noncomputable def sig (a : RootPairing.Aut P) : RootPairing.Aut P := C.th * a⁻¹ * C.th

lemma thinv : C.th⁻¹ = C.th := by rw [inv_eq_iff_mul_eq_one, C.thth]

lemma isoth : Iso C.th := C.thI

lemma sigsig (a : RootPairing.Aut P) : C.sig (C.sig a) = a := by
  have h := C.thth
  simp only [sig, mul_inv_rev, inv_inv, C.thinv]
  calc C.th * (C.th * (a * C.th)) * C.th = (C.th * C.th) * a * (C.th * C.th) := by group
    _ = a := by rw [h]; simp

lemma iso_sig {a : RootPairing.Aut P} (ha : Iso a) : Iso (C.sig a) :=
  (C.isoth.mul ha.inv).mul C.isoth

lemma len_sig_le {a : RootPairing.Aut P} (ha : Iso a) : C.len a ≤ C.len (C.sig a) := by
  classical
  choose ng hng using exneg P
  refine Finset.card_le_card_of_injOn (fun j => ng ((C.th * a⁻¹) • j)) ?_ ?_
  · intro j hj
    obtain ⟨h1, h2⟩ := C.memN.1 hj
    refine C.memN.2 ?_
    rw [hng, root_smul, inner_neg_left, inner_neg_left, sig, mul_smul _ C.th C.q, C.thq,
      (C.isoth.mul ha.inv)]
    refine ⟨?_, by linarith⟩
    have : ⟪(C.th * a⁻¹) • P.root j, C.q⟫ = ⟪P.root j, a • C.q⟫ := by
      rw [ha.adj, mul_smul]
      nth_rewrite 1 [← C.thq]
      exact C.thI _ _
    rw [this]; linarith
  · intro x _ y _ hxy
    have := congrArg P.root hxy
    simp only [hng, neg_inj] at this
    exact MulAction.injective _ (P.root.injective this)

lemma len_sig {a : RootPairing.Aut P} (ha : Iso a) : C.len (C.sig a) = C.len a := by
  refine le_antisymm ?_ (C.len_sig_le ha)
  have := C.len_sig_le (C.iso_sig ha)
  rwa [C.sigsig] at this

def S (a b : RootPairing.Aut P) : Prop :=
  ∃ i, 0 < ⟪P.root i, C.q⟫ ∧ 0 < ⟪P.root i, a • C.q⟫ ∧ b = T P i * a

def Le : RootPairing.Aut P → RootPairing.Aut P → Prop := Relation.ReflTransGen C.S

omit C in
lemma S.iso {C : Ctx P} {a b : RootPairing.Aut P} (h : C.S a b) (ha : Iso a) : Iso b := by
  obtain ⟨i, -, -, rfl⟩ := h; exact (C.isoT i).mul ha

omit C in
lemma Le.iso {C : Ctx P} {a b : RootPairing.Aut P} (h : C.Le a b) (ha : Iso a) : Iso b := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact h.iso ih

lemma S_sig {a b : RootPairing.Aut P} (ha : Iso a) (h : C.S a b) : C.S (C.sig a) (C.sig b) := by
  obtain ⟨i, h1, h2, rfl⟩ := h
  have hi : Iso (C.th * a⁻¹) := C.isoth.mul ha.inv
  refine ⟨(C.th * a⁻¹) • i, ?_, ?_, ?_⟩
  · rw [root_smul, mul_smul]
    nth_rewrite 1 [← C.thq]
    rw [C.thI, ← ha.adj]; exact h2
  · rw [root_smul, sig, mul_smul _ C.th C.q, C.thq, hi]; exact h1
  · rw [sig, mul_inv_rev, Tinv, ← mul_assoc, C.conj hi (root_smul _ _), sig]
    simp only [mul_assoc]

lemma Le_sig {a b : RootPairing.Aut P} (ha : Iso a) (h : C.Le a b) :
    C.Le (C.sig a) (C.sig b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h1 h2 ih => exact ih.tail (C.S_sig (Le.iso h1 ha) h2)

open Classical in
noncomputable def dn (i : Fin r) (a : RootPairing.Aut P) : RootPairing.Aut P :=
  if ⟪P.root i, a • C.q⟫ < 0 then T P i * a else a

lemma dn_neg {i : Fin r} {a : RootPairing.Aut P} (h : ⟪P.root i, a • C.q⟫ < 0) :
    C.dn i a = T P i * a := by classical exact if_pos h
lemma dn_pos {i : Fin r} {a : RootPairing.Aut P} (h : 0 < ⟪P.root i, a • C.q⟫) :
    C.dn i a = a := by classical exact if_neg (by linarith)

lemma inT (i : Fin r) (a : RootPairing.Aut P) :
    ⟪P.root i, (T P i * a) • C.q⟫ = - ⟪P.root i, a • C.q⟫ := by
  rw [mul_smul, C.Tadj, Troot, inner_neg_left]

lemma iso_dn {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) : Iso (C.dn i a) := by
  unfold dn; split_ifs
  · exact (C.isoT i).mul ha
  · exact ha

noncomputable def F (i : Fin r) (a : RootPairing.Aut P) : RootPairing.Aut P :=
  C.sig (C.dn i (C.sig (C.dn i a)))

lemma F_asc {i : Fin r} {a : RootPairing.Aut P} (ht : C.sig a = a)
    (h : 0 < ⟪P.root i, a • C.q⟫) : C.F i a = a := by
  rw [F, C.dn_pos h, ht, C.dn_pos h, ht]

lemma thths (x : E n) : C.th • C.th • x = x := by rw [← mul_smul, C.thth, one_smul]

lemma tw {a : RootPairing.Aut P} (ht : C.sig a = a) (x : E n) :
    a • C.th • a • C.th • x = x := by
  nth_rewrite 1 [← ht]
  rw [sig, mul_smul, mul_smul, C.thths, inv_smul_smul, C.thths]

lemma twinv {a : RootPairing.Aut P} (ht : C.sig a = a) (x : E n) :
    a⁻¹ • x = C.th • a • C.th • x := by
  rw [inv_smul_eq_iff]; exact (C.tw ht x).symm

lemma sigT' (i : Fin r) (c : RootPairing.Aut P) :
    C.sig (T P i * c) = C.sig c * (C.th * T P i * C.th) := by
  apply aext; intro x
  simp only [sig, mul_inv_rev, Tinv, mul_smul, C.thths]

lemma sigT (i : Fin r) (a : RootPairing.Aut P) (ht : C.sig a = a) :
    C.sig (T P i * a) = a * (C.th * T P i * C.th) := by rw [C.sigT', ht]

lemma sigTT (i : Fin r) (a : RootPairing.Aut P) (ht : C.sig a = a) :
    C.sig (T P i * (a * (C.th * T P i * C.th))) = T P i * (a * (C.th * T P i * C.th)) := by
  rw [← C.sigT i a ht, C.sigT', C.sigsig, C.sigT i a ht, mul_assoc]

lemma in2 {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a) :
    ⟪P.root i, (a * (C.th * T P i * C.th)) • C.q⟫ =
      ⟪P.root (T P i • a • C.th • i), C.q⟫ := by
  simp only [mul_smul, root_smul, C.thq]
  rw [ha.adj, C.isoth.adj, C.thinv, C.Tadj, C.twinv ht, C.thths]

lemma in1 {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a) :
    ⟪P.root i, a • C.q⟫ = ⟪P.root (a • C.th • i), C.q⟫ := by
  simp only [root_smul]
  rw [ha.adj, C.twinv ht]
  nth_rewrite 1 [← C.thq]
  exact C.thI _ _

noncomputable def N (a : RootPairing.Aut P) : Submodule ℝ (E n) :=
  Module.End.eigenspace (RootPairing.Equiv.weightHom P (a * C.th)).toLinearMap (-1)

lemma memE {a : RootPairing.Aut P} {x : E n} : x ∈ C.N a ↔ a • C.th • x = - x := by
  rw [N, Module.End.mem_eigenspace_iff, neg_one_smul, ← mul_smul]; rfl

noncomputable def rho (a : RootPairing.Aut P) : ℕ := C.len a + finrank ℝ (C.N a)

lemma adj2 {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a) (x y : E n) :
    ⟪x, a • C.th • y⟫ = ⟪a • C.th • x, y⟫ := by
  rw [ha.adj, C.isoth.adj, C.thinv, C.twinv ht, C.thths]

lemma N_mult {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hm : a • C.th • P.root i = - P.root i) :
    C.N (T P i * a) = C.N a ⊓ LinearMap.ker (P.coroot' i) := by
  ext x
  rw [Submodule.mem_inf, C.memE, C.memE, mem_perp, mul_smul]
  have key : P.coroot' i (a • C.th • x) = - P.coroot' i x := by
    rw [C.co_eq, C.co_eq, C.adj2 ha ht, hm, inner_neg_left]; ring
  constructor
  · intro h
    have h1 : a • C.th • x = - (T P i • x) := by
      rw [← TTs i (a • C.th • x), h, smul_neg]
    have h2 : P.coroot' i x = 0 := by
      have h3 := key
      rw [h1, T_smul, map_neg, map_sub, map_smul] at h3
      have : P.coroot' i (P.root i) = 2 := by simp
      rw [this, smul_eq_mul] at h3
      linarith
    have h4 : T P i • x = x := by rw [T_smul, h2, zero_smul, sub_zero]
    exact ⟨by rw [h1, h4], h4⟩
  · rintro ⟨h1, h2⟩
    rw [h1, smul_neg, h2]

lemma N_conj {i : Fin r} {a : RootPairing.Aut P} {x : E n} :
    x ∈ C.N (T P i * (a * (C.th * T P i * C.th))) ↔ T P i • x ∈ C.N a := by
  rw [C.memE, C.memE]
  simp only [mul_smul]
  rw [C.thths]
  constructor
  · intro h
    rw [← TTs i (a • C.th • T P i • x), h, smul_neg]
  · intro h
    rw [h, smul_neg, TTs]

def Wd (a : RootPairing.Aut P) : Prop :=
  ∃ L : List (Fin r), (∀ i ∈ L, i ∈ C.b.support) ∧ a = (L.map (T P)).prod

lemma Wd_one : C.Wd 1 := ⟨[], by simp, by simp⟩
lemma Wd_simple {i : Fin r} (hi : i ∈ C.b.support) : C.Wd (T P i) := ⟨[i], by simpa, by simp⟩
lemma Wd_mul {a b : RootPairing.Aut P} (ha : C.Wd a) (hb : C.Wd b) : C.Wd (a * b) := by
  obtain ⟨L, h1, rfl⟩ := ha
  obtain ⟨M, h2, rfl⟩ := hb
  refine ⟨L ++ M, ?_, by simp⟩
  intro i hi
  rcases List.mem_append.1 hi with h | h
  · exact h1 i h
  · exact h2 i h

lemma iso_prod (L : List (Fin r)) : Iso (L.map (T P)).prod := by
  induction L with
  | nil => intro x y; simp
  | cons i L ih => rw [List.map_cons, List.prod_cons]; exact (C.isoT i).mul ih

lemma Wd_iso {a : RootPairing.Aut P} (ha : C.Wd a) : Iso a := by
  obtain ⟨L, _, rfl⟩ := ha; exact C.iso_prod L

lemma len_mono {a b : RootPairing.Aut P} (h : C.Le a b) : a = b ∨ C.len a < C.len b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail h1 h2 ih =>
    obtain ⟨i, g1, g2, rfl⟩ := h2
    have := C.len_lt g1 g2
    rcases ih with rfl | ih
    · exact Or.inr this
    · exact Or.inr (ih.trans this)

lemma Le_inner {a b : RootPairing.Aut P} (h : C.Le a b) :
    a = b ∨ ⟪b • C.q, C.q⟫ < ⟪a • C.q, C.q⟫ := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail c d h1 h2 ih =>
    obtain ⟨i, g1, g2, rfl⟩ := h2
    have : ⟪(T P i * c) • C.q, C.q⟫ < ⟪c • C.q, C.q⟫ := by
      rw [mul_smul, T_smul, inner_sub_left, real_inner_smul_left]
      linarith [mul_pos (C.co_pos g2) g1]
    rcases ih with rfl | ih
    · exact Or.inr this
    · exact Or.inr (this.trans ih)

lemma excl {v w : RootPairing.Aut P} (hv : Iso v) (tv : C.sig v = v) (hw : Iso w)
    (tw' : C.sig w = w) (h : C.Le v w) (hne : v ≠ w) : ¬ C.N w ≤ C.N v := by
  intro hN
  have h1 := (C.Le_inner h).resolve_left hne
  have hB : w • C.th • w • C.q = C.q := by
    have := C.tw tw' C.q
    rwa [C.thq] at this
  have hx : C.q - w • C.q ∈ C.N w := by
    rw [C.memE, smul_sub, smul_sub, hB, C.thq]; abel
  have hA := C.memE.1 (hN hx)
  rw [smul_sub, smul_sub, C.thq] at hA
  have e1 : ⟪v • C.th • w • C.q, C.q⟫ = ⟪w • C.q, v • C.q⟫ := by
    have := C.adj2 hv tv (w • C.q) C.q
    rw [C.thq] at this
    exact this.symm
  have e2 := congrArg (fun x => ⟪x, C.q⟫) hA
  have e3 := congrArg (fun x => ⟪x, w • C.q⟫) hA
  simp only [inner_sub_left, inner_neg_left, e1] at e2 e3
  have e4 : ⟪w • C.q, w • C.q⟫ = ⟪C.q, C.q⟫ := hw _ _
  have h2 := real_inner_self_nonneg (x := (v • C.q + v • C.th • w • C.q) - (C.q + w • C.q))
  have h3 : ⟪v • C.th • w • C.q, v • C.th • w • C.q⟫ = ⟪C.q, C.q⟫ := by
    rw [hv, C.thI, e4]
  have h4 : ⟪v • C.q, v • C.q⟫ = ⟪C.q, C.q⟫ := hv _ _
  have h5 : ⟪v • C.q, v • C.th • w • C.q⟫ = ⟪C.q, w • C.q⟫ := by
    rw [hv]
    nth_rewrite 1 [← C.thq]
    exact C.thI _ _
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right] at h2
  have e6 := real_inner_comm (v • C.q) (w • C.q)
  have e7 := real_inner_comm (w • C.q) C.q
  have e8 := real_inner_comm (v • C.q) C.q
  have e9 := real_inner_comm (v • C.th • w • C.q) C.q
  have e10 := real_inner_comm (v • C.th • w • C.q) (w • C.q)
  have e11 := real_inner_comm (v • C.th • w • C.q) (v • C.q)
  linarith

lemma clos {x : E n} (hx : x ∈ AddSubmonoid.closure (P.root '' C.b.support)) (f : E n → ℝ)
    (h0 : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y)
    (h : ∀ i ∈ C.b.support, 0 ≤ f (P.root i)) : 0 ≤ f x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact h i hi
  | zero => rw [h0]
  | add x y _ _ h1 h2 => rw [hadd]; linarith

lemma pos_mem {i : Fin r} (h : 0 < ⟪P.root i, C.q⟫) :
    P.root i ∈ AddSubmonoid.closure (P.root '' C.b.support) := by
  refine (C.b.root_mem_or_neg_mem i).resolve_right ?_
  intro h1
  have := C.clos h1 (fun x => ⟪x, C.q⟫) (inner_zero_left _) (fun x y => inner_add_left _ _ _)
    (fun i hi => (C.simple_pos hi).le)
  simp only [inner_neg_left] at this
  linarith

lemma exists_desc {a : RootPairing.Aut P} (h : C.len a ≠ 0) :
    ∃ i ∈ C.b.support, ⟪P.root i, a • C.q⟫ < 0 := by
  by_contra hc
  have hc' : ∀ i ∈ C.b.support, 0 ≤ ⟪P.root i, a • C.q⟫ :=
    fun i hi => not_lt.1 (fun h => hc ⟨i, hi, h⟩)
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  obtain ⟨h1, h2⟩ := C.memN.1 hj
  have := C.clos (C.pos_mem h1) (fun x => ⟪x, a • C.q⟫) (inner_zero_left _)
    (fun x y => inner_add_left _ _ _) hc'
  linarith

section reduced
variable [P.IsReduced] [P.IsCrystallographic]

lemma sp {i j : Fin r} (hi : i ∈ C.b.support) (hj : 0 < ⟪P.root j, C.q⟫) (hij : j ≠ i) :
    0 < ⟪P.root (T P i • j), C.q⟫ := by
  have : T P i • j = P.reflectionPerm i j := by
    apply P.root.injective
    rw [root_smul, RootPairing.root_reflectionPerm]; rfl
  rw [this, ← C.hb]
  exact RootPairing.Base.IsPos.reflectionPerm ((C.hb j).2 hj) hi hij

lemma len_succ {a : RootPairing.Aut P} {i : Fin r} (hi : i ∈ C.b.support)
    (h2 : 0 < ⟪P.root i, a • C.q⟫) : C.len (T P i * a) = C.len a + 1 := by
  classical
  have h1 := C.simple_pos hi
  have hTT : ∀ j : Fin r, T P i • T P i • j = j := TTi i
  have : C.Nn (T P i * a) = insert i ((C.Nn a).image (fun j => T P i • j)) := by
    ext j
    rw [Finset.mem_insert, Finset.mem_image, C.memN, mul_smul, C.Tadj, ← root_smul]
    constructor
    · rintro ⟨g1, g2⟩
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr ⟨T P i • j, C.memN.2 ⟨C.sp hi g1 hji, g2⟩, hTT j⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · rw [root_smul, Troot, inner_neg_left]; exact ⟨h1, by linarith⟩
      · obtain ⟨hx1, hx2⟩ := C.memN.1 hx
        rw [hTT]
        refine ⟨C.sp hi hx1 ?_, hx2⟩
        rintro rfl; linarith
  rw [len, this, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (MulAction.injective _)]
  · rfl
  · intro h
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 h
    have hx1 := (C.memN.1 hx).1
    have : x = T P i • i := (hTT x).symm.trans (congrArg (fun j => T P i • j) hxi)
    rw [this, root_smul, Troot, inner_neg_left] at hx1
    linarith

lemma S_dn {i : Fin r} (hi : i ∈ C.b.support) {a b : RootPairing.Aut P} (ha : Iso a)
    (h : C.S a b) : C.Le (C.dn i a) (C.dn i b) := by
  have hbI := h.iso ha
  have hS := h
  obtain ⟨j, h1, h2, hb⟩ := h
  have h0 := C.simple_pos hi
  by_cases hji : j = i
  · subst hji
    rw [C.dn_pos h2, C.dn_neg (by rw [hb, C.inT]; linarith), hb, TTm]
    exact Relation.ReflTransGen.refl
  · have hS' : C.S (T P i * a) (T P i * b) := by
      refine ⟨T P i • j, C.sp hi h1 hji, ?_, ?_⟩
      · rw [root_smul, mul_smul, C.isoT]; exact h2
      · rw [hb, ← mul_assoc, C.conj (C.isoT i) (root_smul _ _), mul_assoc]
    rcases lt_or_gt_of_ne (C.ne0 ha i) with ga | ga <;>
    rcases lt_or_gt_of_ne (C.ne0 hbI i) with gb | gb
    · rw [C.dn_neg ga, C.dn_neg gb]; exact .single hS'
    · rw [C.dn_neg ga, C.dn_pos gb]
      exact (Relation.ReflTransGen.single (b := a)
        ⟨i, h0, by rw [C.inT]; linarith, (TTm i a).symm⟩).tail hS
    · rw [C.dn_pos ga, C.dn_neg gb]
      exact (Relation.ReflTransGen.single (b := T P i * a) ⟨i, h0, ga, rfl⟩).tail hS'
    · rw [C.dn_pos ga, C.dn_pos gb]; exact .single hS

lemma Le_dn {i : Fin r} (hi : i ∈ C.b.support) {a b : RootPairing.Aut P} (ha : Iso a)
    (h : C.Le a b) : C.Le (C.dn i a) (C.dn i b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h1 h2 ih => exact ih.trans (C.S_dn hi (Le.iso h1 ha) h2)

lemma Le_F {i : Fin r} (hi : i ∈ C.b.support) {a b : RootPairing.Aut P} (ha : Iso a)
    (h : C.Le a b) : C.Le (C.F i a) (C.F i b) :=
  C.Le_sig (C.iso_dn (C.iso_sig (C.iso_dn ha)))
    (C.Le_dn hi (C.iso_sig (C.iso_dn ha)) (C.Le_sig (C.iso_dn ha) (C.Le_dn hi ha h)))

omit [P.IsReduced] [P.IsCrystallographic] in
lemma F_mult{i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0)
    (hm : a • C.th • P.root i = - P.root i) : C.F i a = T P i * a := by
  rw [F, C.dn_neg h, C.dn_pos, C.sigsig]
  rw [C.sigT i a ht, C.in2 ha ht]
  simp only [root_smul]
  rw [hm, smul_neg, Troot, neg_neg]
  exact C.simple_pos hi

lemma conj_neg {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0)
    (hm : a • C.th • P.root i ≠ - P.root i) :
    ⟪P.root i, (a * (C.th * T P i * C.th)) • C.q⟫ < 0 := by
  rw [C.in2 ha ht]
  rw [C.in1 ha ht] at h
  obtain ⟨j, hj⟩ := exneg P (a • C.th • i)
  have h1 : 0 < ⟪P.root j, C.q⟫ := by rw [hj, inner_neg_left]; linarith
  have h2 : j ≠ i := by
    rintro rfl
    apply hm
    simp only [root_smul] at hj
    exact neg_eq_iff_eq_neg.1 hj.symm
  have := C.sp hi h1 h2
  rw [root_smul, hj, smul_neg, ← root_smul, inner_neg_left] at this
  linarith

lemma F_conj {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0)
    (hm : a • C.th • P.root i ≠ - P.root i) :
    C.F i a = T P i * (a * (C.th * T P i * C.th)) := by
  rw [F, C.dn_neg h, C.sigT i a ht, C.dn_neg (C.conj_neg ha ht hi h hm), C.sigTT i a ht]

lemma F_tw {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0) : C.sig (C.F i a) = C.F i a := by
  by_cases hm : a • C.th • P.root i = - P.root i
  · rw [C.F_mult ha ht hi h hm]
    apply aext; intro x
    rw [C.sigT i a ht]
    simp only [mul_smul]
    rw [T_smul i (C.th • x), smul_sub, sm, smul_sub, sm, hm, T_smul i (a • x), smul_neg, C.thths,
      sub_neg_eq_add, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [C.co_eq, C.co_eq, C.isoth.adj, C.thinv, ha.adj, C.twinv ht, hm, smul_neg, inner_neg_left]
    ring
  · rw [C.F_conj ha ht hi h hm, C.sigTT i a ht]

lemma rho_F {i : Fin r} {a : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0) :
    C.rho a = C.rho (C.F i a) + 2 ∧ C.len (C.F i a) < C.len a := by
  have l1 : C.len a = C.len (T P i * a) + 1 := by
    have := C.len_succ (a := T P i * a) hi (by rw [C.inT]; linarith)
    rwa [TTm] at this
  by_cases hm : a • C.th • P.root i = - P.root i
  · rw [C.F_mult ha ht hi h hm, rho, rho, C.N_mult ha ht hm]
    have h1 := perp_ge (P := P) i (C.N a)
    have h2 := perp_lt (K := C.N a) (C.memE.2 hm)
    omega
  · rw [C.F_conj ha ht hi h hm, rho, rho, fin_conj (fun x => C.N_conj)]
    have l2 := C.len_succ (a := T P i * (a * (C.th * T P i * C.th))) hi
      (by rw [C.inT]; linarith [C.conj_neg ha ht hi h hm])
    rw [TTm, ← C.sigT i a ht, C.len_sig ((C.isoT i).mul ha), C.sigT i a ht] at l2
    omega

lemma F_inj {i : Fin r} {a c : RootPairing.Aut P} (ha : Iso a) (ht : C.sig a = a)
    (hc : Iso c) (htc : C.sig c = c)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0) (h' : ⟪P.root i, c • C.q⟫ < 0)
    (he : C.F i a = C.F i c) : a = c := by
  have aux : ∀ a c : RootPairing.Aut P, Iso c → C.sig c = c → ⟪P.root i, c • C.q⟫ < 0 →
      a • C.th • P.root i = - P.root i →
      T P i * a = T P i * (c * (C.th * T P i * C.th)) → False := by
    intro a c hc htc h' h1 h2
    rw [mul_left_cancel h2] at h1
    simp only [mul_smul] at h1
    rw [C.thths, Troot, smul_neg, smul_neg, neg_inj] at h1
    rw [C.in1 hc htc, root_smul, root_smul, h1] at h'
    linarith [C.simple_pos hi]
  by_cases hm : a • C.th • P.root i = - P.root i <;>
  by_cases hm' : c • C.th • P.root i = - P.root i
  · rw [C.F_mult ha ht hi h hm, C.F_mult hc htc hi h' hm'] at he
    exact mul_left_cancel he
  · rw [C.F_mult ha ht hi h hm, C.F_conj hc htc hi h' hm'] at he
    exact (aux a c hc htc h' hm he).elim
  · rw [C.F_conj ha ht hi h hm, C.F_mult hc htc hi h' hm'] at he
    exact (aux c a ha ht h hm' he.symm).elim
  · rw [C.F_conj ha ht hi h hm, C.F_conj hc htc hi h' hm'] at he
    exact mul_right_cancel (mul_left_cancel he)

lemma Wd_T (i : Fin r) : C.Wd (T P i) := by
  refine RootPairing.Base.induction_reflect (b := C.b) i (p := fun i => C.Wd (T P i)) ?_ ?_ ?_
  · intro i h
    rwa [C.Tneg (i := i) (j := P.reflectionPerm i i) (by simp)]
  · intro i hi; exact C.Wd_simple hi
  · intro i j h hj
    have : T P (P.reflectionPerm j i) = T P j * T P i * T P j := by
      have h1 := C.conj (C.isoT j) (i := i) (j := P.reflectionPerm j i)
        (by rw [RootPairing.root_reflectionPerm]; rfl)
      rw [h1, mul_assoc, TT, mul_one]
    rw [this]
    exact C.Wd_mul (C.Wd_mul (C.Wd_simple hj) h) (C.Wd_simple hj)

lemma Wd_weyl {a : RootPairing.Aut P} (h : a ∈ P.weylGroup) : C.Wd a := by
  induction h using RootPairing.weylGroup.induction with
  | mem i => exact C.Wd_T i
  | one => exact C.Wd_one
  | mul x y hx hy h1 h2 => exact C.Wd_mul h1 h2

lemma exch : ∀ L : List (Fin r), (∀ i ∈ L, i ∈ C.b.support) → ∀ j, 0 < ⟪P.root j, C.q⟫ →
    ⟪P.root j, (L.map (T P)).prod • C.q⟫ < 0 →
    ∃ L' : List (Fin r), (∀ i ∈ L', i ∈ C.b.support) ∧ L'.length + 1 = L.length ∧
      T P j * (L.map (T P)).prod = (L'.map (T P)).prod := by
  intro L
  induction L with
  | nil =>
    intro _ j h1 h2
    rw [List.map_nil, List.prod_nil, one_smul] at h2
    linarith
  | cons i L ih =>
    intro hL j h1 h2
    have hi : i ∈ C.b.support := hL i (by simp)
    have hL' : ∀ i ∈ L, i ∈ C.b.support := fun k hk => hL k (by simp [hk])
    rw [List.map_cons, List.prod_cons] at h2 ⊢
    by_cases hji : j = i
    · subst hji
      exact ⟨L, hL', by simp, TTm _ _⟩
    · rw [mul_smul, C.Tadj, ← root_smul] at h2
      obtain ⟨L', g1, g2, g3⟩ := ih hL' _ (C.sp hi h1 hji) h2
      refine ⟨i :: L', ?_, by simp [g2], ?_⟩
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hi
        · exact g1 k hk
      · rw [List.map_cons, List.prod_cons, ← g3, ← mul_assoc, ← mul_assoc,
          C.conj (C.isoT i) (i := T P i • j) (j := j) (by rw [root_smul, TTs])]

lemma free_aux : ∀ k : ℕ, ∀ L : List (Fin r), L.length = k → (∀ i ∈ L, i ∈ C.b.support) →
    C.len (L.map (T P)).prod = 0 → (L.map (T P)).prod = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro L hk hL h0
    cases L with
    | nil => simp
    | cons i L =>
      have hi : i ∈ C.b.support := hL i (by simp)
      have hL' : ∀ i ∈ L, i ∈ C.b.support := fun k hk => hL k (by simp [hk])
      have hiso := C.iso_prod (i :: L)
      have h1 : ¬ ⟪P.root i, ((i :: L).map (T P)).prod • C.q⟫ < 0 := by
        intro h
        have : i ∈ C.Nn ((i :: L).map (T P)).prod := C.memN.2 ⟨C.simple_pos hi, h⟩
        rw [len, Finset.card_eq_zero] at h0
        rw [h0] at this
        simp at this
      have h2 := lt_of_le_of_ne (not_lt.1 h1) (C.ne0 hiso i).symm
      rw [List.map_cons, List.prod_cons] at h2 h0 ⊢
      rw [C.inT] at h2
      obtain ⟨L', g1, g2, g3⟩ := C.exch L hL' i (C.simple_pos hi) (by linarith)
      rw [g3] at h0 ⊢
      refine ih L'.length ?_ L' rfl g1 h0
      simp at hk; omega

lemma free {a : RootPairing.Aut P} (ha : C.Wd a) (h : C.len a = 0) : a = 1 := by
  obtain ⟨L, h1, rfl⟩ := ha
  exact C.free_aux _ L rfl h1 h

lemma desc_len {a : RootPairing.Aut P} {i : Fin r} (hi : i ∈ C.b.support)
    (h : ⟪P.root i, a • C.q⟫ < 0) : C.len (T P i * a) < C.len a := by
  have := C.len_succ (a := T P i * a) hi (by rw [C.inT]; linarith)
  rw [TTm] at this; omega

lemma Le_one : ∀ k : ℕ, ∀ a : RootPairing.Aut P, C.len a = k → C.Wd a → C.Le 1 a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ha
    by_cases h0 : C.len a = 0
    · rw [C.free ha h0]; exact Relation.ReflTransGen.refl
    · obtain ⟨i, hi, h⟩ := C.exists_desc h0
      have h1 := ih _ (hk ▸ C.desc_len hi h) (T P i * a) rfl (C.Wd_mul (C.Wd_simple hi) ha)
      exact h1.tail ⟨i, C.simple_pos hi, by rw [C.inT]; linarith, (TTm i a).symm⟩

omit [P.IsReduced] in
lemma obtuse{i j : Fin r} (hi : i ∈ C.b.support) (hj : j ∈ C.b.support) (hij : i ≠ j) :
    ⟪P.root j, P.root i⟫ ≤ 0 := by
  have h1 := RootPairing.Base.pairingIn_le_zero_of_ne C.b hij hi hj
  have h2 : P.coroot' j (P.root i) ≤ 0 := by
    have h3 := P.algebraMap_pairingIn ℤ i j
    have h4 : P.coroot' j (P.root i) = P.pairing i j := rfl
    rw [h4, ← h3]
    simpa using h1
  have h5 := C.hM j (P.root i)
  nlinarith [mul_nonneg (neg_nonneg.2 h2) (rpos P j).le]

section rs
variable [P.IsRootSystem]

noncomputable def ka (j : C.b.support) : E n →ₗ[ℝ] ℝ := C.b.toWeightBasis.coord j

omit [P.IsReduced] [P.IsCrystallographic] in
lemma ka_ne{i : Fin r} (hi : i ∈ C.b.support) (j : C.b.support) (h : i ≠ j) :
    C.ka j (P.root i) = 0 := by
  have h1 : C.b.toWeightBasis.repr (P.root i) = Finsupp.single ⟨i, hi⟩ 1 :=
    C.b.toWeightBasis_repr_root ⟨i, hi⟩
  rw [ka, Basis.coord_apply, h1, Finsupp.single_apply, if_neg]
  intro h'; exact h (congrArg Subtype.val h')

omit [P.IsReduced] [P.IsCrystallographic] in
lemma ka_self(j : C.b.support) : C.ka j (P.root j) = 1 := by
  rw [ka, Basis.coord_apply, C.b.toWeightBasis_repr_root, Finsupp.single_eq_same]

omit [P.IsReduced] [P.IsCrystallographic] in
lemma ka_pos{i : Fin r} (h : 0 < ⟪P.root i, C.q⟫) (j : C.b.support) :
    0 ≤ C.ka j (P.root i) := by
  refine C.clos (C.pos_mem h) (fun x => C.ka j x) (map_zero _) (fun x y => map_add _ _ _) ?_
  intro k hk
  by_cases hkj : k = j
  · subst hkj; rw [C.ka_self]; exact zero_le_one
  · rw [C.ka_ne hk j hkj]

omit [P.IsReduced] [P.IsCrystallographic] in
lemma expand(x : E n) : ∑ k : C.b.support, C.ka k x • P.root k = x := by
  have := C.b.toWeightBasis.sum_repr x
  simpa [ka] using this

omit [P.IsReduced] [P.IsCrystallographic] in
lemma Le_ka{a b : RootPairing.Aut P} (h : C.Le a b) (j : C.b.support) :
    C.ka j (b • C.q) ≤ C.ka j (a • C.q) := by
  induction h with
  | refl => exact le_rfl
  | tail h1 h2 ih =>
    obtain ⟨i, g1, g2, rfl⟩ := h2
    refine le_trans ?_ ih
    rw [mul_smul, T_smul, map_sub, LinearMap.map_smul, smul_eq_mul]
    linarith [mul_nonneg (C.co_pos g2).le (C.ka_pos g1 j)]

lemma para (Q : C.b.support → Prop) : ∀ k : ℕ, ∀ a : RootPairing.Aut P, C.len a = k → C.Wd a →
    (∀ j, Q j → C.ka j (C.q - a • C.q) = 0) → ∀ (x : E n) j, Q j → C.ka j (x - a • x) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ha hQ x j hj
    by_cases h0 : C.len a = 0
    · rw [C.free ha h0, one_smul, sub_self, map_zero]
    · obtain ⟨i, hi, h⟩ := C.exists_desc h0
      have hi' : ¬ Q ⟨i, hi⟩ := by
        intro hQi
        have h1 : ⟪P.root i, C.q - a • C.q⟫ ≤ 0 := by
          rw [← C.expand (C.q - a • C.q), inner_sum]
          refine Finset.sum_nonpos ?_
          intro k _
          rw [real_inner_smul_right]
          by_cases hki : (k : Fin r) = i
          · have : k = ⟨i, hi⟩ := Subtype.ext hki
            rw [this, hQ _ hQi, zero_mul]
          · have h2 := C.obtuse k.2 hi hki
            have h3 := C.Le_ka (C.Le_one _ a rfl ha) k
            rw [one_smul] at h3
            have h4 : 0 ≤ C.ka k (C.q - a • C.q) := by rw [map_sub]; linarith
            exact mul_nonpos_of_nonneg_of_nonpos h4 h2
        rw [inner_sub_right] at h1
        linarith [C.simple_pos hi]
      have key : ∀ (y : E n) j, Q j → C.ka j (y - (T P i * a) • y) = C.ka j (y - a • y) := by
        intro y j hj
        have : i ≠ j := by
          intro hij; apply hi'
          have : (⟨i, hi⟩ : C.b.support) = j := Subtype.ext hij
          rwa [this]
        rw [mul_smul, T_smul, map_sub, map_sub, map_sub, LinearMap.map_smul, C.ka_ne hi j this]
        simp
      rw [← key x j hj]
      exact ih _ (hk ▸ C.desc_len hi h) (T P i * a) rfl (C.Wd_mul (C.Wd_simple hi) ha)
        (fun j hj => by rw [key _ j hj]; exact hQ j hj) x j hj

omit [P.IsReduced] [P.IsCrystallographic] in
lemma bigsm(a : RootPairing.Aut P) (x : E n) :
    a • C.th • x = ∑ k : C.b.support, C.ka k x • (a • C.th • P.root k) := by
  conv_lhs => rw [← C.expand x]
  rw [← mul_smul]
  change RootPairing.Equiv.weightHom P (a * C.th) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← mul_smul]; rfl

lemma special {v w : RootPairing.Aut P} (hv : C.Wd v) (hw : C.Wd w)
    (tw' : C.sig w = w) (h : C.Le v w)
    (hall : ∀ i ∈ C.b.support, ⟪P.root i, w • C.q⟫ < 0 → w • C.th • P.root i = - P.root i) :
    C.N v ≤ C.N w := by
  have iw := C.Wd_iso hw
  let Q : C.b.support → Prop := fun j => 0 < ⟪P.root j, w • C.q⟫
  have hB : w • C.th • w • C.q = C.q := by
    have := C.tw tw' C.q
    rwa [C.thq] at this
  have hz : w • C.th • (C.q - w • C.q) = - (C.q - w • C.q) := by
    rw [smul_sub, smul_sub, hB, C.thq]; abel
  have hz0 : ∀ j, 0 ≤ C.ka j (C.q - w • C.q) := by
    intro j
    have h3 := C.Le_ka (C.Le_one _ w rfl hw) j
    rw [one_smul] at h3
    rw [map_sub]; linarith
  have hw0 : ∀ j, Q j → C.ka j (C.q - w • C.q) = 0 := by
    intro j hj
    refine le_antisymm ?_ (hz0 j)
    have h1 : 0 ≤ C.ka j (w • C.th • (C.q - w • C.q)) := by
      rw [C.bigsm, map_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      refine mul_nonneg (hz0 k) ?_
      rcases lt_or_gt_of_ne (C.ne0 iw k) with hk | hk
      · rw [hall k k.2 hk, map_neg, C.ka_ne k.2 j, neg_zero]
        intro hkj
        have hj' : 0 < ⟪P.root j, w • C.q⟫ := hj
        rw [← hkj] at hj'; linarith
      · rw [← root_smul, ← root_smul]
        exact C.ka_pos (by rw [← C.in1 iw tw']; exact hk) j
    rw [hz, map_neg] at h1
    linarith
  have hv0 : ∀ j, Q j → C.ka j (C.q - v • C.q) = 0 := by
    intro j hj
    have h1 := C.Le_ka h j
    have h2 := hw0 j hj
    have h3 := C.Le_ka (C.Le_one _ v rfl hv) j
    rw [one_smul] at h3
    rw [map_sub] at h2 ⊢
    linarith
  intro x hx
  rw [C.memE] at hx ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = v • C.th • x - w • C.th • x := ⟨_, rfl⟩
  have hu0 : ∀ j, Q j → C.ka j u = 0 := by
    intro j hj
    have h1 := C.para Q _ v rfl hv hv0 (C.th • x) j hj
    have h2 := C.para Q _ w rfl hw hw0 (C.th • x) j hj
    rw [map_sub] at h1 h2
    rw [hu, map_sub]; linarith
  have hBu : w • C.th • u = - u := by
    rw [C.bigsm]
    conv_rhs => rw [← C.expand u]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_or_gt_of_ne (C.ne0 iw k) with hk | hk
    · rw [hall k k.2 hk, smul_neg]
    · rw [hu0 k hk]; simp
  have h1 : w • C.th • x = - x - u := by rw [hu, hx]; abel
  have h2 := C.tw tw' x
  rw [h1, smul_sub, smul_sub, smul_neg, smul_neg, h1, hBu] at h2
  have h3 : (2 : ℝ) • u = 0 := by
    rw [two_smul]
    have : -(-x - u) - -u = x + (u + u) := by abel
    rw [this] at h2
    exact add_eq_left.1 h2
  have h4 : u = 0 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
  rw [h1, h4, sub_zero]

omit [P.IsRootSystem] in
lemma Wd_F{i : Fin r} {a : RootPairing.Aut P} (ha : C.Wd a) (ht : C.sig a = a)
    (hi : i ∈ C.b.support) (h : ⟪P.root i, a • C.q⟫ < 0) : C.Wd (C.F i a) := by
  by_cases hm : a • C.th • P.root i = - P.root i
  · rw [C.F_mult (C.Wd_iso ha) ht hi h hm]
    exact C.Wd_mul (C.Wd_simple hi) ha
  · rw [C.F_conj (C.Wd_iso ha) ht hi h hm, C.conj C.isoth (root_smul C.th i), mul_assoc (T P _),
      C.thth, mul_one]
    exact C.Wd_mul (C.Wd_simple hi) (C.Wd_mul ha (C.Wd_T _))

omit [P.IsRootSystem] in
lemma R :∀ k : ℕ, ∀ v w : RootPairing.Aut P, C.len w = k → C.Wd v → C.Wd w → C.sig v = v →
    C.sig w = w → C.Le v w → v = w ∨ C.rho v + 2 ≤ C.rho w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v w hk hv hw tv tw' h
    by_cases h0 : C.len w = 0
    · left
      refine (C.len_mono h).resolve_right ?_
      omega
    · obtain ⟨i, hi, hd⟩ := C.exists_desc h0
      have iv := C.Wd_iso hv
      have iw := C.Wd_iso hw
      obtain ⟨r1, r2⟩ := C.rho_F iw tw' hi hd
      have hF := C.Le_F hi iv h
      have ww := C.Wd_F hw tw' hi hd
      have wt := C.F_tw iw tw' hi hd
      rcases lt_or_gt_of_ne (C.ne0 iv i) with g | g
      · obtain ⟨s1, s2⟩ := C.rho_F iv tv hi g
        rcases ih _ (hk ▸ r2) _ _ rfl (C.Wd_F hv tv hi g) ww (C.F_tw iv tv hi g) wt hF with e | e
        · exact Or.inl (C.F_inj iv tv iw tw' hi g hd e)
        · right; omega
      · rw [C.F_asc tv g] at hF
        right
        rcases ih _ (hk ▸ r2) _ _ rfl hv ww tv wt hF with e | e
        · rw [r1, ← e]
        · omega

lemma D : ∀ k : ℕ, ∀ v w : RootPairing.Aut P, C.len w = k → C.Wd v → C.Wd w → C.sig v = v →
    C.sig w = w → C.Le v w → v ≠ w → C.rho w = C.rho v + 2 →
    finrank ℝ (C.N w ⊓ C.N v : Submodule ℝ (E n)) + 1 = finrank ℝ (C.N w) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v w hk hv hw tv tw' h hne hr
    have iv := C.Wd_iso hv
    have iw := C.Wd_iso hw
    have hex := C.excl iv tv iw tw' h hne
    have hlt : finrank ℝ (C.N w ⊓ C.N v : Submodule ℝ (E n)) < finrank ℝ (C.N w) := by
      apply Submodule.finrank_lt_finrank_of_lt
      exact lt_of_le_of_ne inf_le_left fun he => hex (inf_eq_left.1 he)
    by_cases hc : ∃ i ∈ C.b.support, ⟪P.root i, w • C.q⟫ < 0 ∧ w • C.th • P.root i ≠ - P.root i
    · obtain ⟨i, hi, hd, hm⟩ := hc
      obtain ⟨r1, r2⟩ := C.rho_F iw tw' hi hd
      have hF := C.Le_F hi iv h
      have ww := C.Wd_F hw tw' hi hd
      have wt := C.F_tw iw tw' hi hd
      have nw : ∀ x, x ∈ C.N (C.F i w) ↔ T P i • x ∈ C.N w := by
        intro x; rw [C.F_conj iw tw' hi hd hm]; exact C.N_conj
      have dw := fin_conj nw
      rcases lt_or_gt_of_ne (C.ne0 iv i) with g | g
      · obtain ⟨s1, s2⟩ := C.rho_F iv tv hi g
        have hI := ih _ (hk ▸ r2) _ _ rfl (C.Wd_F hv tv hi g) ww (C.F_tw iv tv hi g) wt hF
          (fun e => hne (C.F_inj iv tv iw tw' hi g hd e)) (by omega)
        by_cases hm' : v • C.th • P.root i = - P.root i
        · have hle : C.N (C.F i w) ⊓ C.N (C.F i v) ≤ C.N w ⊓ C.N v := by
            rintro x ⟨h1, h2⟩
            rw [C.F_mult iv tv hi g hm', C.N_mult iv tv hm'] at h2
            have h3 := (nw x).1 h1
            rw [mem_perp.1 h2.2] at h3
            exact ⟨h3, h2.1⟩
          have := Submodule.finrank_mono hle
          omega
        · have nv : ∀ x, x ∈ C.N (C.F i v) ↔ T P i • x ∈ C.N v := by
            intro x; rw [C.F_conj iv tv hi g hm']; exact C.N_conj
          have : finrank ℝ (C.N (C.F i w) ⊓ C.N (C.F i v) : Submodule ℝ (E n)) =
              finrank ℝ (C.N w ⊓ C.N v : Submodule ℝ (E n)) := by
            apply fin_conj (P := P) (i := i)
            intro x
            rw [Submodule.mem_inf, Submodule.mem_inf, nw, nv]
          omega
      · rw [C.F_asc tv g] at hF
        have e : v = C.F i w := by
          refine (C.R _ _ _ rfl hv ww tv wt hF).resolve_right ?_
          omega
        have hle : C.N w ⊓ LinearMap.ker (P.coroot' i) ≤ C.N w ⊓ C.N v := by
          rintro x ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [e]
          refine (nw x).2 ?_
          rw [mem_perp.1 h2]; exact h1
        have h1 := Submodule.finrank_mono hle
        have h2 := perp_ge (P := P) i (C.N w)
        omega
    · have hall : ∀ i ∈ C.b.support, ⟪P.root i, w • C.q⟫ < 0 →
          w • C.th • P.root i = - P.root i := by
        intro i hi hd
        by_contra hm
        exact hc ⟨i, hi, hd, hm⟩
      have hs := C.special hv hw tw' h hall
      have hl := (C.len_mono h).resolve_left hne
      rw [inf_eq_right.2 hs] at hlt ⊢
      rw [rho, rho] at hr
      omega

end rs
end reduced
end Ctx

lemma mkbase [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (q : E n)
    (hq : ∀ i, ⟪P.root i, q⟫ ≠ 0) : ∃ b : P.Base, ∀ i, b.IsPos i ↔ 0 < ⟪P.root i, q⟫ := by
  let _i := P.indexNeg
  let f : Dual ℝ (E n) := (innerSL ℝ q).toLinearMap
  have hf : ∀ i, f (P.root i) = ⟪P.root i, q⟫ := fun i => by
    change ⟪q, P.root i⟫ = _
    exact real_inner_comm _ _
  have hf0 : ∀ i, f (P.root i) ≠ 0 := fun i => by rw [hf]; exact hq i
  let b : P.Base := RootPairing.Base.mk' P (IsAddIndecomposable.baseOf P.root (f : E n →+ ℝ))
    (P.linearIndepOn_root_baseOf' f hf0)
    (fun i => IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root (f : E n →+ ℝ) i
      (hf0 i) (by simp))
  have hs : ∀ i ∈ b.support, 0 < ⟪P.root i, q⟫ := by
    intro i hi
    have hi' : i ∈ IsAddIndecomposable.baseOf P.root (f : E n →+ ℝ) := by
      simpa [b, RootPairing.Base.mk'] using hi
    rw [← hf]
    exact hi'.1
  have h1 : ∀ i, b.IsPos i → 0 < ⟪P.root i, q⟫ := by
    intro i hi
    refine hi.induction_on_add (p := fun i => 0 < ⟪P.root i, q⟫) hs ?_
    intro i j k hk hi hj
    rw [hk, inner_add_left]
    exact add_pos hi (hs j hj)
  refine ⟨b, fun i => ⟨h1 i, fun h => ?_⟩⟩
  rcases RootPairing.Base.IsPos.or_neg b i with h2 | h2
  · exact h2
  · have h3 : 0 < ⟪P.root (P.reflectionPerm i i), q⟫ := h1 _ h2
    have h4 : P.root (P.reflectionPerm i i) = - P.root i := by simp
    rw [h4, inner_neg_left] at h3
    linarith

end OMAX

open scoped RealInnerProductSpace in
open Module OMAX in
theorem OMA.solution : type_of% @OMA.S_mo_300822.main := by
  intro n r P _ _ _ θ hθ hθM hM q hq hθq v w hv hw hC
  obtain ⟨b, hb⟩ := mkbase q hq
  let C : Ctx P := ⟨q, θ, b, hM, hq, hb, hθ, hθM, hθq⟩
  have htw : ∀ a : P.weylGroup, OMA.S_mo_300822.Twisted P θ a → C.sig a.val = a.val := by
    intro a ha
    have ha' : (a.val * θ) * (a.val * θ) = 1 := ha
    have h1 : a.val⁻¹ = θ * a.val * θ := by
      apply inv_eq_of_mul_eq_one_right
      rw [← ha']; group
    change θ * a.val⁻¹ * θ = a.val
    rw [h1]
    calc θ * (θ * a.val * θ) * θ = (θ * θ) * a.val * (θ * θ) := by group
      _ = a.val := by rw [hθ]; simp
  have hstep : ∀ a c : P.weylGroup, OMA.S_mo_300822.BruhatStep P q a c → C.S a.val c.val := by
    rintro a c ⟨i, rfl, h1, _⟩
    have h1' : 0 < ⟪P.root i, q⟫ * ⟪P.root i, a.val • q⟫ := h1
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1' with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact ⟨i, g1, g2, rfl⟩
    · obtain ⟨j, hj⟩ := exneg P i
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [hj, inner_neg_left]; exact neg_pos.2 g1
      · rw [hj, inner_neg_left]; exact neg_pos.2 g2
      · rw [C.Tneg hj]; rfl
  obtain ⟨hT, hrk⟩ := hC
  have hLe : C.Le v.val w.val := by
    clear hrk hw
    induction hT with
    | single h => exact .single (hstep _ _ h)
    | tail _ h ih => exact ih.tail (hstep _ _ h)
  have hrho : C.rho w.val = C.rho v.val + 2 := hrk
  have hne : v.val ≠ w.val := by
    intro e; rw [e] at hrho; omega
  have key := C.D _ v.val w.val rfl (C.Wd_weyl v.2) (C.Wd_weyl w.2) (htw v hv) (htw w hw)
    hLe hne hrho
  have h1 := Submodule.finrank_quotient_add_finrank ((C.N v.val).comap (C.N w.val).subtype)
  have h2 : finrank ℝ ((C.N v.val).comap (C.N w.val).subtype) =
      finrank ℝ (C.N w.val ⊓ C.N v.val : Submodule ℝ (E n)) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  change finrank ℝ ((C.N w.val) ⧸ ((C.N v.val).comap (C.N w.val).subtype)) = 1
  omega
