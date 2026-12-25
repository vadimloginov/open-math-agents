import OMAStatements.S_mo_490678
import Mathlib
-- ID: mo-490678
-- UTC: 2026-12-25T21:05:04Z
-- SHA: 6c21118acf94470a3233643413551828b10ac73f
-- Model: GPT-6
-- Missing: construct the countable Koszul resolution, prove exactness,
-- identify its bases and verify the image condition of partial_2.
open CategoryTheory OMA.S_mo_490678
open scoped TensorProduct

theorem OMA.partial_1 (k : Type) [Field k] (n : ℕ)
    (P : ProjectiveResolution (diagModule k))
    (b : Module.Basis {s : Finset ℕ // s.card = n + 1}
      (FuncField k ⊗[k] FuncField k) (P.complex.X (n + 1)))
    (h : ∀ (i : ℕ) (f : P.complex.X i ⟶ diagModule k),
      P.complex.d (i+1) i ≫ f = 0) :
    Nonempty (Abelian.Ext (diagModule k) (diagModule k) (n+1) ≃+
      ({s : Finset ℕ // s.card = n+1} → FuncField k)) := by
  let e : (P.complex.X (n+1) ⟶ diagModule k) →+
      Abelian.Ext (diagModule k) (diagModule k) (n+1) :=
    { toFun := fun f => P.extMk f _ rfl (h _ f)
      map_zero' := P.extMk_zero _ rfl
      map_add' := fun f g => (P.add_extMk f g _ rfl (h _ f) (h _ g)).symm }
  have bij : Function.Bijective e := by
    constructor
    · apply (injective_iff_map_eq_zero e).mpr
      intro f hf
      obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff f _ rfl (h _ f) n rfl).mp hf
      exact hg.symm.trans (h n g)
    · intro a
      obtain ⟨f, _, hf⟩ := P.extMk_surjective a _ rfl
      exact ⟨f, hf⟩
  let c := b.constr (M' := ↥(diagModule k)) (FuncField k ⊗[k] FuncField k)
  exact ⟨((AddEquiv.ofBijective e bij).symm.trans ModuleCat.homAddEquiv).trans
    c.symm.toAddEquiv⟩

theorem OMA.partial_2 (k : Type) [Field k]
    (M N : ModuleCat.{0} (FuncField k ⊗[k] FuncField k)) (d : M ⟶ N)
    (hd : ∀ m : M, d m ∈ Submodule.span (FuncField k ⊗[k] FuncField k)
      {z : N | ∃ (x : FuncField k) (v : N),
        z = (x ⊗ₜ[k] (1 : FuncField k) - (1 : FuncField k) ⊗ₜ[k] x) • v})
    (f : N ⟶ diagModule k) : d ≫ f = 0 := by
  have sub : Submodule.span (FuncField k ⊗[k] FuncField k)
      {z : N | ∃ (x : FuncField k) (v : N),
        z = (x ⊗ₜ[k] (1 : FuncField k) - (1 : FuncField k) ⊗ₜ[k] x) • v}
      ≤ LinearMap.ker f.hom := by
    apply Submodule.span_le.mpr
    rintro z ⟨x, v, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_smul]
    let y : FuncField k := f.hom v
    change (Algebra.TensorProduct.lmul' k (S := FuncField k))
      (x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x) * y = (0 : FuncField k)
    simp
  ext m
  exact sub (hd m)
