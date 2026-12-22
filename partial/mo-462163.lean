import OMAStatements.S_mo_462163
import Mathlib
-- ID: mo-462163
-- UTC: 2026-12-22T11:48:52Z
-- SHA: 674798f3aa9bfc2d8ea1d7eb75a6bae867c37c8b
-- Model: GPT-6
-- The missing case is unbounded grading. The argument below cannot exclude
-- a nonzero homogeneous image on which arbitrarily high degrees act nontrivially.
open OMA.S_mo_462163
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {d : ℕ} {l : ℤ}

theorem OMA.partial_1 (E : MinimalResolution 𝒜) (h : ExtPattern E d l) :
    HasLength E d ↔ E.δ d = 0 := by
  constructor
  · intro hl
    have := hl.2 (d+1) (by omega)
    ext x
    exact Subsingleton.elim _ _
  intro hd
  obtain ⟨x, _, hx, _⟩ := h.2
  refine ⟨⟨x, 0, hx⟩, ?_⟩
  suffices hh : ∀ i, d ≤ i → E.δ i = 0 ∧ Subsingleton (E.I (i+1)).V by
    rintro (_|i) hi
    · omega
    exact (hh i (by omega)).2
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨hd, vanish d hd⟩
  | succ i _ ih =>
    have := ih.2
    have hz : E.δ (i+1) = 0 := by
      ext y
      rw [Subsingleton.elim y 0, map_zero, map_zero]
    exact ⟨hz, vanish _ hz⟩
where
  vanish (i : ℕ) (hz : E.δ i = 0) : Subsingleton (E.I (i+1)).V := by
    let := (E.I (i+1)).decomp
    suffices hv : ∀ y : (E.I (i+1)).V, y = 0 from
      ⟨fun y z => (hv y).trans (hv z).symm⟩
    refine DirectSum.Decomposition.inductionOn (E.I (i+1)).part rfl ?_ ?_
    · intro j y
      by_contra hy
      obtain ⟨a, ha, he⟩ := E.essential (i+1) j y.val y.property hy
      have hm : a • y.val ∈ LinearMap.ker (E.δ (i+1)) := he
      rw [← E.exact' i, hz] at hm
      exact ha (by simpa using hm)
    · intro u v hu hv
      simp [hu, hv]

theorem OMA.partial_2 (E : MinimalResolution 𝒜) (h : ExtPattern E d l)
    (one : (1 : A) ∈ 𝒜 0)
    (mul : ∀ {i j : ℤ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a*b ∈ 𝒜 (i+j))
    (j : ℤ) (x : (E.I d).V) (hx : x ∈ (E.I d).part j) (hn : E.δ d x ≠ 0) :
    ∀ m : ℕ, ∃ i : ℤ, m ≤ i ∧ ∃ a ∈ 𝒜 i, a • E.δ d x ≠ 0 := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp, 1, one, by simpa⟩
  | succ m ih =>
    obtain ⟨i, hi, a, ha, hne⟩ := ih
    have hmem := (E.I (d+1)).action.smul_mem ha (E.graded d j x hx)
    have ns : ¬ InSocle (E.I (d+1)) (i+j) (a • E.δ d x) :=
      fun hs => hne (h.1 _ _ (.inl (by omega)) _ hs)
    have bad : ¬ ∀ n : ℤ, 0 < n → ∀ b ∈ 𝒜 n, b • (a • E.δ d x) = 0 :=
      fun hs => ns ⟨hmem, hs⟩
    push Not at bad
    obtain ⟨n, hn', b, hb, hba⟩ := bad
    exact ⟨n+i, by omega, b*a, mul hb ha, by rwa [mul_smul]⟩

theorem OMA.partial_3 (E : MinimalResolution 𝒜) (h : ExtPattern E d l)
    (one : (1 : A) ∈ 𝒜 0)
    (mul : ∀ {i j : ℤ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a*b ∈ 𝒜 (i+j))
    (N : ℕ) (bound : ∀ i : ℤ, N ≤ i → 𝒜 i = ⊥) : HasLength E d := by
  apply (OMA.partial_1 E h).mpr
  let := (E.I d).decomp
  apply LinearMap.ext
  refine DirectSum.Decomposition.inductionOn (E.I d).part (by simp) ?_ ?_
  · intro j x
    change E.δ d x.val = 0
    by_contra hn
    obtain ⟨i, hi, a, ha, hne⟩ := OMA.partial_2 E h one mul j x.val x.property hn N
    rw [bound i hi, Submodule.mem_bot] at ha
    exact hne (by rw [ha, zero_smul])
  · intro u v hu hv
    rw [map_add, hu, hv, map_add]

theorem OMA.partial_4 [GradedAlgebra 𝒜]
    (L : MinimalResolution 𝒜) (R : MinimalResolution (opposite 𝒜))
    (hl : ExtPattern L d l) (hr : ExtPattern R d l)
    (N : ℕ) (bound : ∀ i : ℤ, N ≤ i → 𝒜 i = ⊥) :
    HasLength L d ∧ HasLength R d := by
  refine ⟨OMA.partial_3 L hl (SetLike.one_mem_graded 𝒜)
    (fun ha hb => SetLike.mul_mem_graded ha hb) N bound,
    OMA.partial_3 R hr ?_ ?_ N ?_⟩
  · exact SetLike.one_mem_graded 𝒜
  · intro i j a b ha hb
    change a.unop ∈ 𝒜 i at ha
    change b.unop ∈ 𝒜 j at hb
    change b.unop * a.unop ∈ 𝒜 (i+j)
    rw [add_comm]
    exact SetLike.mul_mem_graded hb ha
  · intro i hi
    apply eq_bot_iff.mpr
    intro a ha
    change a.unop ∈ 𝒜 i at ha
    rw [bound i hi, Submodule.mem_bot] at ha
    rw [Submodule.mem_bot]
    exact MulOpposite.unop_injective ha
