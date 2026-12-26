import OMAStatements.S_mo_437230
import Mathlib
-- ID: mo-437230
-- UTC: 2026-12-26T16:14:39Z
-- SHA: a8efc261352d085f88ae75cfa7f2a5b6ce4f385e
-- Model: GPT-6
-- A counterexample cannot have a countable base. The general case lacks
-- the countable enumeration used to force holes in every open set.
open Set TopologicalSpace Topology OMA.S_mo_437230

theorem OMA.partial_1 {X : Type*} [TopologicalSpace X] [T35Space X]
    [Uncountable X] [BaireSpace X] [SecondCountableTopology X]
    (hg : IsGammaSpace X) : ∃ x : X, IsOpen ({x} : Set X) := by
  classical
  by_contra! h
  obtain ⟨b, cb, eb, base⟩ := exists_countable_basis X
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨v,hv,_⟩ := base.exists_subset_of_mem_open (mem_univ z) isOpen_univ
  let : Nonempty b := ⟨⟨v,hv⟩⟩
  let := cb.to_subtype
  obtain ⟨B,sur⟩ := exists_surjective_nat b
  have inf (i : ℕ) : (B i).val.Infinite := by
    intro fin
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr
      (show (B i).val ≠ ∅ from fun e => eb (e ▸ (B i).property))
    apply h x
    have eq : ({x} : Set X) = (B i).val \ ((B i).val \ {x}) := by ext y; simp; grind
    rw [eq]
    exact (base.isOpen (B i).property).sdiff (fin.sdiff.isClosed)
  let a := Infinite.natEmbedding X
  let A : Set (Set X) := {U | IsOpen U ∧ ∃ n : ℕ, a n ∉ U ∧
    ∀ i ≤ n, ¬ (B i).val ⊆ closure U}
  have om : IsOmegaCover A := by
    refine ⟨fun _ hu => hu.1, ?_, ?_⟩
    · rintro ⟨_, n, hn, _⟩
      exact hn trivial
    intro F hf
    obtain ⟨n, hn⟩ := (hf.preimage a.injective.injOn).exists_notMem
    choose y hy ny using fun i => (inf i).exists_notMem_finite hf
    let K := insert (a n) (y '' Set.Iic n)
    have fk : K.Finite := ((finite_Iic n).image y).insert _
    have sub : F ⊆ Kᶜ := by
      rintro x hx (rfl | ⟨i,_,rfl⟩)
      · exact hn hx
      · exact ny i hx
    obtain ⟨U,op,fu,uk⟩ := hf.isCompact.exists_isOpen_closure_subset
      (fk.isClosed.isOpen_compl.mem_nhdsSet.mpr sub)
    exact ⟨U, ⟨op,n,fun e => uk (subset_closure e) (Or.inl rfl),
      fun i hi e => uk (e (hy i)) (Or.inr ⟨i,hi,rfl⟩)⟩, fu⟩
  obtain ⟨C,ca,cc,ic,g⟩ := hg A om
  let := cc.to_subtype
  let L (s : Finset C) := ⋂ U : C, ⋂ (_ : U ∉ s), closure U.val
  have cov : ⋃ s, L s = univ := by
    apply eq_univ_of_forall
    intro x
    have f : ((Subtype.val : C → Set X) ⁻¹' {U ∈ C | x ∉ U}).Finite := (g x).preimage Subtype.val_injective.injOn
    refine mem_iUnion.mpr ⟨f.toFinset, mem_iInter.mpr fun U => mem_iInter.mpr fun hu => subset_closure ?_⟩
    exact of_not_not fun e => hu (f.mem_toFinset.mpr ⟨U.property,e⟩)
  obtain ⟨s,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun s => isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_closure) cov
  obtain ⟨W,hw,_,sub⟩ := base.exists_subset_of_mem_open hx isOpen_interior
  obtain ⟨i,hi⟩ := sur ⟨W,hw⟩
  have small := (finite_Iic i).biUnion (fun j _ => g (a j))
  obtain ⟨U,hu,nu⟩ := ic.exists_notMem_finite (small.union (s.finite_toSet.image Subtype.val))
  obtain ⟨_,n,hn,holes⟩ := ca hu
  have lt : i < n := lt_of_not_ge fun le => nu (Or.inl (mem_iUnion₂.mpr ⟨n,le,hu,hn⟩))
  apply holes i lt.le
  rw [hi]
  exact fun y hy => mem_iInter.mp (mem_iInter.mp (interior_subset (sub hy)) ⟨U,hu⟩)
    (fun e => nu (Or.inr ⟨⟨U,hu⟩,e,rfl⟩))
#print axioms OMA.partial_1
