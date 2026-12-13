import OMAStatements.S_mo_224359
import Mathlib

-- Problem: mo-224359
-- Upstream: https://mathoverflow.net/questions/224359
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224359
open OMA.S_mo_224359 Equiv Perm Partition4 MvPolynomial
abbrev A := Fin 2 × Fin 2
abbrev G := Perm A
abbrev R := MvPolynomial (Fin 4) ℚ

open Classical in
lemma wc (m n : ℕ) (hm : 1 ≤ m) :
    Fintype.card (wreathSubgroup m n) = m.factorial ^ n * n.factorial := by
  let z : Fin m := ⟨0, hm⟩
  let F : ((Fin n → Perm (Fin m)) × Perm (Fin n)) → wreathSubgroup m n :=
    fun p => ⟨prodShear p.2 p.1, fun _ _ _ => rfl⟩
  have bij : Function.Bijective F := by
    constructor
    · intro p q h
      have e (i : Fin n) (j : Fin m) : (p.2 i, p.1 i j) = (q.2 i, q.1 i j) :=
        DFunLike.congr_fun (congrArg Subtype.val h) (i,j)
      exact Prod.ext (funext fun i => Equiv.ext fun j => congrArg Prod.snd (e i j))
        (Equiv.ext fun i => congrArg Prod.fst (e i z))
    · intro σ
      let f (i : Fin n) := (σ.val (i,z)).1
      have hf : Function.Surjective f := by
        intro i
        let p := σ.val.symm (i,z)
        exact ⟨p.1, (σ.property p.1 z p.2).trans
          (congrArg Prod.fst (σ.val.apply_symm_apply (i,z)))⟩
      let g (i : Fin n) (j : Fin m) := (σ.val (i,j)).2
      have hg (i) : Function.Injective (g i) := by
        intro j k h
        exact congrArg Prod.snd (σ.val.injective
          (show σ.val (i,j) = σ.val (i,k) from Prod.ext (σ.property i j k) h))
      refine ⟨(fun i => Equiv.ofBijective _ (show Function.Bijective (g i) from ⟨hg i, Finite.injective_iff_surjective.mp (hg i)⟩),
        Equiv.ofBijective _ (show Function.Bijective f from ⟨Finite.injective_iff_surjective.mpr hf, hf⟩)), Subtype.ext ?_⟩
      exact Equiv.ext fun ⟨i,j⟩ => Prod.ext (σ.property i z j) rfl
  rw [← Fintype.card_congr (Equiv.ofBijective F bij)]
  simp [Fintype.card_perm]

lemma enum {α β : Type} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (l : List α) (h : l.Nodup) (c : l.length = Fintype.card α) (f : α → β) :
    ∑ i, f i = (l.map f).sum := by
  rw [← List.sum_toFinset f h, Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup h).trans c)]

def s2 (a b : Fin 4) : Sym (Fin 4) 2 := ⟨[a,b], rfl⟩
def l2 := [ s2 0 0,
  s2 0 1,
  s2 0 2,
  s2 0 3,
  s2 1 1,
  s2 1 2,
  s2 1 3,
  s2 2 2,
  s2 2 3,
  s2 3 3 ]
lemma nd2 : l2.Nodup := by decide
lemma len2 : l2.length = Fintype.card (Sym (Fin 4) 2) := by
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl
lemma poly2 : hsymm (Fin 4) ℚ 2 = X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) := by
  rw [hsymm, enum l2 nd2 len2]
  simp only [l2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [s2,
    Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    add_assoc]
def s3 (a b c : (Fin 4)) : Sym (Fin 4) 3 := ⟨[a,b,c], rfl⟩
def l3 := [ s3 0 0 0,
  s3 0 0 1,
  s3 0 0 2,
  s3 0 0 3,
  s3 0 1 1,
  s3 0 1 2,
  s3 0 1 3,
  s3 0 2 2,
  s3 0 2 3,
  s3 0 3 3,
  s3 1 1 1,
  s3 1 1 2,
  s3 1 1 3,
  s3 1 2 2,
  s3 1 2 3,
  s3 1 3 3,
  s3 2 2 2,
  s3 2 2 3,
  s3 2 3 3,
  s3 3 3 3 ]
lemma nd3 : l3.Nodup := by decide
lemma len3 : l3.length = Fintype.card (Sym (Fin 4) 3) := by
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl
lemma poly3 : hsymm (Fin 4) ℚ 3 = X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) := by
  rw [hsymm, enum l3 nd3 len3]
  simp only [l3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [s3,
    Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    add_assoc, mul_assoc]
def s4 (a b c d : (Fin 4)) : Sym (Fin 4) 4 := ⟨[a,b,c,d], rfl⟩
def l4 := [ s4 0 0 0 0,
  s4 0 0 0 1,
  s4 0 0 0 2,
  s4 0 0 0 3,
  s4 0 0 1 1,
  s4 0 0 1 2,
  s4 0 0 1 3,
  s4 0 0 2 2,
  s4 0 0 2 3,
  s4 0 0 3 3,
  s4 0 1 1 1,
  s4 0 1 1 2,
  s4 0 1 1 3,
  s4 0 1 2 2,
  s4 0 1 2 3,
  s4 0 1 3 3,
  s4 0 2 2 2,
  s4 0 2 2 3,
  s4 0 2 3 3,
  s4 0 3 3 3,
  s4 1 1 1 1,
  s4 1 1 1 2,
  s4 1 1 1 3,
  s4 1 1 2 2,
  s4 1 1 2 3,
  s4 1 1 3 3,
  s4 1 2 2 2,
  s4 1 2 2 3,
  s4 1 2 3 3,
  s4 1 3 3 3,
  s4 2 2 2 2,
  s4 2 2 2 3,
  s4 2 2 3 3,
  s4 2 3 3 3,
  s4 3 3 3 3 ]
lemma nd4 : l4.Nodup := by decide
lemma len4 : l4.length = Fintype.card (Sym (Fin 4) 4) := by
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl
lemma poly4 : hsymm (Fin 4) ℚ 4 = X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) +
    X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4) := by
  rw [hsymm, enum l4 nd4 len4]
  simp only [l4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [s4,
    Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    add_assoc, mul_assoc]
def s5 (a b : (Sym (Fin 4) 2)) : Sym (Sym (Fin 4) 2) 2 := ⟨[a,b], rfl⟩
def l5 := [ s5 (s2 0 0) (s2 0 0),
  s5 (s2 0 0) (s2 0 1),
  s5 (s2 0 0) (s2 0 2),
  s5 (s2 0 0) (s2 0 3),
  s5 (s2 0 0) (s2 1 1),
  s5 (s2 0 0) (s2 1 2),
  s5 (s2 0 0) (s2 1 3),
  s5 (s2 0 0) (s2 2 2),
  s5 (s2 0 0) (s2 2 3),
  s5 (s2 0 0) (s2 3 3),
  s5 (s2 0 1) (s2 0 1),
  s5 (s2 0 1) (s2 0 2),
  s5 (s2 0 1) (s2 0 3),
  s5 (s2 0 1) (s2 1 1),
  s5 (s2 0 1) (s2 1 2),
  s5 (s2 0 1) (s2 1 3),
  s5 (s2 0 1) (s2 2 2),
  s5 (s2 0 1) (s2 2 3),
  s5 (s2 0 1) (s2 3 3),
  s5 (s2 0 2) (s2 0 2),
  s5 (s2 0 2) (s2 0 3),
  s5 (s2 0 2) (s2 1 1),
  s5 (s2 0 2) (s2 1 2),
  s5 (s2 0 2) (s2 1 3),
  s5 (s2 0 2) (s2 2 2),
  s5 (s2 0 2) (s2 2 3),
  s5 (s2 0 2) (s2 3 3),
  s5 (s2 0 3) (s2 0 3),
  s5 (s2 0 3) (s2 1 1),
  s5 (s2 0 3) (s2 1 2),
  s5 (s2 0 3) (s2 1 3),
  s5 (s2 0 3) (s2 2 2),
  s5 (s2 0 3) (s2 2 3),
  s5 (s2 0 3) (s2 3 3),
  s5 (s2 1 1) (s2 1 1),
  s5 (s2 1 1) (s2 1 2),
  s5 (s2 1 1) (s2 1 3),
  s5 (s2 1 1) (s2 2 2),
  s5 (s2 1 1) (s2 2 3),
  s5 (s2 1 1) (s2 3 3),
  s5 (s2 1 2) (s2 1 2),
  s5 (s2 1 2) (s2 1 3),
  s5 (s2 1 2) (s2 2 2),
  s5 (s2 1 2) (s2 2 3),
  s5 (s2 1 2) (s2 3 3),
  s5 (s2 1 3) (s2 1 3),
  s5 (s2 1 3) (s2 2 2),
  s5 (s2 1 3) (s2 2 3),
  s5 (s2 1 3) (s2 3 3),
  s5 (s2 2 2) (s2 2 2),
  s5 (s2 2 2) (s2 2 3),
  s5 (s2 2 2) (s2 3 3),
  s5 (s2 2 3) (s2 2 3),
  s5 (s2 2 3) (s2 3 3),
  s5 (s2 3 3) (s2 3 3) ]
lemma nd5 : l5.Nodup := by decide
lemma len5 : l5.length = Fintype.card (Sym (Sym (Fin 4) 2) 2) := by
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl
lemma poly5 : plethysmH2H2 = (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (0 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (0 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (1 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (1 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) +
    (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (2 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (2 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) +
    (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) * (X (R := ℚ) (3 : Fin 4) * X (R := ℚ) (3 : Fin 4)) := by
  unfold plethysmH2H2
  rw [hsymm, enum l5 nd5 len5]
  simp only [l5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [s5,
    Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_add, map_mul, aeval_X, add_assoc, mul_assoc]
  simp only [s2, Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
section
open Classical
variable {B : Type} [Group B] [Fintype B] (H : Subgroup B) (ψ : B → ℚ)
lemma ic (x g : B) : indChar H ψ (x * g * x⁻¹) = indChar H ψ g := by
  unfold indChar
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y => ?_
  simp only [show Equiv.mulLeft x⁻¹ y = x⁻¹ * y from rfl, mul_inv_rev, inv_inv, mul_assoc]

lemma recip (χ : B → ℚ) (hc : ∀ x g, χ (x*g*x⁻¹) = χ g) :
    charInner B (indChar H ψ) χ =
      (Fintype.card H : ℚ)⁻¹ * ∑ h : H, ψ h * χ (h : B)⁻¹ := by
  let f (g : B) := if g ∈ H then ψ g else 0
  have aux (x : B) : ∑ g : B, f (x⁻¹*g*x) * χ g⁻¹ = ∑ h : H, ψ h * χ (h : B)⁻¹ := by
    calc
      _ = ∑ g : B, f g * χ g⁻¹ := by
        refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ fun g => ?_
        change _ = f (x⁻¹*g*(x⁻¹)⁻¹) * χ (x⁻¹*g*(x⁻¹)⁻¹)⁻¹
        rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
        congr 1
        simpa using (hc x⁻¹ g⁻¹).symm
      _ = _ := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H))
          (fun x => show x ∈ Finset.univ.filter (· ∈ H) ↔ x ∈ H by simp)
          (fun x => ψ x * χ x⁻¹), Finset.sum_filter]
        simp [f, ite_mul]
  change (Fintype.card B : ℚ)⁻¹ * ∑ g : B,
    ((Fintype.card H : ℚ)⁻¹ * ∑ x : B, f (x⁻¹*g*x)) * χ g⁻¹ = _
  simp_rw [mul_assoc (Fintype.card H : ℚ)⁻¹, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [aux]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm, inv_mul_cancel_left₀]
  positivity
end
def a : G := swap (0,0) (0,1)
def b : G := swap (1,0) (1,1)
def d : G := swap (0,0) (1,0) * swap (0,1) (1,1)
def e : G := a * swap (0,0) (1,0)
def u : G := a * b
def v : G := a * d

lemma types (g : G) : g.cycleType = 0 ∨ g.cycleType = {2} ∨
    g.cycleType = {2,2} ∨ g.cycleType = {3} ∨ g.cycleType = {4} := by
  have h : g.cycleType.sum ≤ 4 := by simpa [A] using g.sum_cycleType_le
  have j : ∀ i ∈ g.cycleType, 2 ≤ i := fun _ hi => two_le_of_mem_cycleType hi
  generalize g.cycleType = s at *
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | @cons i s _ =>
    cases s using Multiset.induction_on with
    | empty =>
      simp at h j
      interval_cases i <;> simp
    | @cons k t _ =>
      simp only [Multiset.sum_cons] at h
      simp only [Multiset.mem_cons, forall_eq_or_imp] at j
      cases t using Multiset.induction_on with
      | empty =>
        have hi : i = 2 := by omega
        have hk : k = 2 := by omega
        simp [hi,hk]
      | @cons l r _ =>
        have := j.2.2 l (by simp)
        rw [Multiset.sum_cons] at h
        omega

lemma tg (g : G) (h : g.support.card = 4) :
    g.cycleType = if g*g = 1 then {2,2} else {4} := by
  have k := g.lcm_cycleType
  have q : g*g = 1 ↔ g.cycleType.lcm ∣ 2 := by rw [k, orderOf_dvd_iff_pow_eq_one, sq]
  rw [← sum_cycleType] at h
  rcases types g with t|t|t|t|t <;> rw [t] at h q ⊢ <;> norm_num at h
  all_goals rw [if_congr q rfl rfl]; decide

lemma ta : a.cycleType = {2} := isSwap_iff_cycleType.mp (card_support_eq_two.mp (by decide))
lemma te : e.cycleType = {3} := (card_support_eq_three_iff.mp (by decide : e.support.card = 3)).cycleType
lemma tu : u.cycleType = {2,2} := by rw [tg u (by decide), if_pos (by decide)]
lemma tv : v.cycleType = {4} := by rw [tg v (by decide), if_neg (by decide)]

def CF {M : Type} (f : G → M) := ∀ x g : G, f (x*g*x⁻¹) = f g
lemma same {M : Type} {f : G → M} (h : CF f) {x y : G}
    (t : x.cycleType = y.cycleType) : f x = f y := by
  obtain ⟨z,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr t)
  exact (h z x).symm

lemma splitG {M : Type} [AddCommMonoid M] (f : G → M) (h : CF f) :
    ∑ g, f g = f 1 + 6 • f a + 3 • f u + 8 • f e + 6 • f v := by
  let F (x g : G) := if g.cycleType = x.cycleType then f x else 0
  have E (g : G) : f g = F 1 g + F a g + F u g + F e g + F v g := by
    rcases types g with t|t|t|t|t <;>
      simp +decide [F,ta,tu,te,tv,t] <;> apply same h <;> simp [ta,tu,te,tv,t]
  have S (x : G) : ∑ g, F x g = (Finset.univ.filter fun g : G =>
      g.cycleType = x.cycleType).card • f x := by
    rw [← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun g _ => E g)]
  simp only [Finset.sum_add_distrib, S, card_of_cycleType, ta,tu,te,tv,cycleType_one]
  norm_num [A, Nat.factorial, Multiset.count_cons]

lemma fp (g : G) : fixedPoints g = ((4 - g.support.card : ℕ) : ℚ) := by
  have eq : Finset.univ.filter (fun x => g x = x) = g.supportᶜ := by ext; simp
  simp [fixedPoints, eq, Finset.card_compl, A]

lemma cf (i : Partition4) : CF (irredChar4 i) := by
  intro x g
  have eq : x*g*x⁻¹*(x*g*x⁻¹) = x*(g*g)*x⁻¹ := by group
  cases i <;> simp [irredChar4, fp, eq, sign_of_cycleType]

lemma ca : Fintype.card A = 4 := by simp [A]
lemma cg : Fintype.card G = 24 := by rw [Fintype.card_perm, ca]; rfl

lemma inner (f : G → ℚ) (hf : CF f) (i : Partition4) :
    charInner G f (irredChar4 i) =
    (24 : ℚ)⁻¹ * (f 1 * irredChar4 i 1 + 6 * (f a * irredChar4 i a) +
    3 * (f u * irredChar4 i u) + 8 * (f e * irredChar4 i e) + 6 * (f v * irredChar4 i v)) := by
  have inv (g : G) : irredChar4 i g⁻¹ = irredChar4 i g := same (cf i) g.cycleType_inv
  unfold charInner
  simp_rw [inv]
  rw [cg, splitG _ (fun x g => by rw [hf x g, cf i x g])]
  norm_num [nsmul_eq_mul]

lemma table :
irredChar4 .p4 1 = 1 ∧
    irredChar4 .p4 a = 1 ∧
    irredChar4 .p4 u = 1 ∧
    irredChar4 .p4 e = 1 ∧
    irredChar4 .p4 v = 1 ∧
    irredChar4 .p31 1 = 3 ∧
    irredChar4 .p31 a = 1 ∧
    irredChar4 .p31 u = -1 ∧
    irredChar4 .p31 e = 0 ∧
    irredChar4 .p31 v = -1 ∧
    irredChar4 .p22 1 = 2 ∧
    irredChar4 .p22 a = 0 ∧
    irredChar4 .p22 u = 2 ∧
    irredChar4 .p22 e = -1 ∧
    irredChar4 .p22 v = 0 ∧
    irredChar4 .p211 1 = 3 ∧
    irredChar4 .p211 a = -1 ∧
    irredChar4 .p211 u = -1 ∧
    irredChar4 .p211 e = 0 ∧
    irredChar4 .p211 v = 1 ∧
    irredChar4 .p1111 1 = 1 ∧
    irredChar4 .p1111 a = -1 ∧
    irredChar4 .p1111 u = 1 ∧
    irredChar4 .p1111 e = 1 ∧
    irredChar4 .p1111 v = -1 := by
  have ha : (a*a).support.card = 0 := by decide
  have hu : (u*u).support.card = 0 := by decide
  have he : (e*e).support.card = 3 := by decide
  have hv : (v*v).support.card = 4 := by decide
  norm_num [irredChar4, fp, ha, hu, he, hv, sign_of_cycleType,
    show a.support.card = 2 by decide, show u.support.card = 4 by decide,
    show e.support.card = 3 by decide, show v.support.card = 4 by decide, ta,tu,te,tv]

lemma orth (i j : Partition4) :
    charInner G (irredChar4 i) (irredChar4 j) = if i = j then 1 else 0 := by
  rw [inner _ (cf i)]
  cases i <;> cases j <;> norm_num [table] <;> decide

lemma ps (f : G → ℚ) (hf : CF f) :
    frobeniusChar 4 f = (24 : ℚ)⁻¹ •
      (C (f 1) * psum (Fin 4) ℚ 1 ^ 4 +
       6 * (C (f a) * (psum (Fin 4) ℚ 2 * psum (Fin 4) ℚ 1 ^ 2)) +
       3 * (C (f u) * psum (Fin 4) ℚ 2 ^ 2) +
       8 * (C (f e) * (psum (Fin 4) ℚ 3 * psum (Fin 4) ℚ 1)) +
       6 * (C (f v) * psum (Fin 4) ℚ 4)) := by
  unfold frobeniusChar
  rw [splitG _ (fun x g => by
    rw [hf x g, partition_eq_of_isConj.mp (isConj_iff.mpr ⟨x,rfl⟩ : IsConj g (x*g*x⁻¹)) |>.symm])]
  norm_num [-smul_add, psumPart, parts_partition, ← sum_cycleType, ta,tu,te,tv, ca,
    Nat.factorial, Multiset.replicate_succ, nsmul_eq_mul, sq]
  ring

lemma es : esymm (Fin 4) ℚ 4 = X 0 * X 1 * X 2 * X 3 := by
  have E : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 4))
  rw [esymm, E, Finset.sum_singleton, Fin.prod_univ_four]

lemma cancel (p q : R) (h : p = 24 * q) : (24 : ℚ)⁻¹ • p = q := by
  rw [h, show (24 : R) = algebraMap ℚ R 24 by rw [map_ofNat], ← Algebra.smul_def,
    inv_smul_smul₀ (by norm_num : (24 : ℚ) ≠ 0)]

lemma pl : plethysmH2H2 = schur4 .p4 + schur4 .p22 := by
  simp only [schur4,poly5,poly2,poly3,poly4,hsymm_one,Fin.sum_univ_four]
  ring

lemma sch (i : Partition4) : frobeniusChar 4 (irredChar4 i) = schur4 i := by
  rw [ps _ (cf i)]
  apply cancel
  cases i <;> norm_num [table, schur4, es, poly2,poly3,poly4,hsymm_one,
    psum, map_ofNat, Fin.sum_univ_four] <;> ring

lemma sumP {M : Type} [AddCommMonoid M] (f : Partition4 → M) :
    ∑ i, f i = f .p4 + f .p31 + f .p22 + f .p211 + f .p1111 := by
  rw [enum [.p4,.p31,.p22,.p211,.p1111] (by decide) (by decide)]
  simp [add_assoc]

lemma expand (f : G → ℚ) (hf : CF f) (g : G) :
    f g = ∑ i, charInner G f (irredChar4 i) * irredChar4 i g := by
  let F (x : G) := ∑ i, charInner G f (irredChar4 i) * irredChar4 i x
  have hF : CF F := by
    intro x y
    exact Finset.sum_congr rfl fun i _ => by rw [cf i x y]
  have step (x : G) (t : g.cycleType = x.cycleType) (h : f x = F x) : f g = F g :=
    (same hf t).trans (h.trans (same hF t).symm)
  rcases types g with t|t|t|t|t
  · apply step 1 (by simp [t])
    simp only [F, sumP, inner f hf, table]
    ring
  · apply step a (t.trans ta.symm)
    simp only [F, sumP, inner f hf, table]
    ring
  · apply step u (t.trans tu.symm)
    simp only [F, sumP, inner f hf, table]
    ring
  · apply step e (t.trans te.symm)
    simp only [F, sumP, inner f hf, table]
    ring
  · apply step v (t.trans tv.symm)
    simp only [F, sumP, inner f hf, table]
    ring

lemma linear (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
    (f g : Perm α → ℚ) (c : ℚ) :
    frobeniusChar k (fun x => f x + g x) = frobeniusChar k f + frobeniusChar k g ∧
    frobeniusChar k (fun x => c * f x) = c • frobeniusChar k f := by
  constructor
  · simp [frobeniusChar, add_mul, Finset.sum_add_distrib, smul_add]
  · unfold frobeniusChar
    rw [smul_comm c, Finset.smul_sum]
    simp [Algebra.smul_def, mul_assoc, Finset.mul_sum]

lemma expPoly (f : G → ℚ) (hf : CF f) :
    frobeniusChar 4 f = ∑ i, charInner G f (irredChar4 i) • schur4 i := by
  have eq := funext (expand f hf)
  rw [eq] at ⊢
  conv_rhs => rw [← eq]
  simp only [sumP, (linear A 4 _ _ 1).1, (linear A 4 _ (fun _ => 0) _).2, sch]

abbrev W := wreathSubgroup 2 2
def wh (g : G) (h : ∀ i j k, (g (i,j)).1 = (g (i,k)).1) : W := ⟨g,h⟩
def wl : List W := [wh 1 (by decide), wh a (by decide), wh b (by decide),
  wh u (by decide), wh d (by decide), wh (u*d) (by decide),
  wh v (by decide), wh (b*d) (by decide)]
lemma wn : wl.Nodup := by
  apply List.Nodup.of_map (fun x : W => x.val)
  decide
open Classical in
lemma wcard : Fintype.card W = 8 := by rw [wc 2 2 (by decide)]; rfl

noncomputable def I := indChar W (fun _ => 1)
lemma ci : CF I := ic W _
lemma multi (i : Partition4) : charInner G I (irredChar4 i) =
    if i = .p4 ∨ i = .p22 then 1 else 0 := by
  classical
  rw [I, recip _ _ _ (cf i), wcard, enum wl wn (by rw [wcard]; rfl)]
  have inv (g : G) : irredChar4 i g⁻¹ = irredChar4 i g := same (cf i) g.cycleType_inv
  have hb : irredChar4 i b = irredChar4 i a := same (cf i)
    ((isSwap_iff_cycleType.mp (card_support_eq_two.mp (by decide : b.support.card = 2))).trans ta.symm)
  have hd : irredChar4 i d = irredChar4 i u := same (cf i) (by
    rw [tu, tg d (by decide), if_pos (by decide)])
  have hud : irredChar4 i (u*d) = irredChar4 i u := same (cf i) (by
    rw [tu, tg (u*d) (by decide), if_pos (by decide)])
  have hbd : irredChar4 i (b*d) = irredChar4 i v := same (cf i) (by
    rw [tv, tg (b*d) (by decide), if_neg (by decide)])
  simp only [wl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wh, inv, hb,hd,hud,hbd]
  cases i <;> norm_num [table] <;> decide

lemma p31ne : p31 ≠ p4 ∧ p31 ≠ p22 := by decide
lemma p211ne : p211 ≠ p4 ∧ p211 ≠ p22 := by decide
lemma p1111ne : p1111 ≠ p4 ∧ p1111 ≠ p22 := by decide

lemma ip : frobeniusChar 4 I = plethysmH2H2 := by
  rw [expPoly I ci, sumP, pl]
  simp [multi, p31ne, p211ne, p1111ne]

lemma io : I 1 = 3 := by
  rw [expand I ci 1, sumP]
  norm_num [multi, table, p31ne, p211ne, p1111ne]

end OMA.Aux_mo_224359

open OMA.Aux_mo_224359 in
theorem OMA.solution : type_of% @OMA.S_mo_224359.main := by
  exact ⟨wc, fun _ _ _ H ψ => ⟨ic H ψ, recip H ψ⟩, linear, orth, sch,
    fun f hf => ⟨expand f hf, expPoly f hf⟩, ip, multi, pl, io⟩
