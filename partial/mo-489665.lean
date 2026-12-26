import OMAStatements.S_mo_489665
import Mathlib
-- ID: mo-489665
-- UTC: 2026-12-26T17:22:01Z
-- SHA: b46d41bf044471b7b215afafe4b8910c2573cf24
-- Model: GPT-6
-- This excludes all uncountable Cantor cubes. Other compact ccc spaces remain.
open Filter Topology
theorem OMA.partial_1 (I : Type) [Uncountable I] :
    ¬ OMA.S_mo_489665.IsRadial (I → Bool) := by
  classical
  intro hr
  let A : Set (I → Bool) := {g | Set.Finite {i | g i = true}}
  let x : I → Bool := fun _ => true
  have hx : x ∈ closure A := by
    let g : Finset I → I → Bool := fun s i => decide (i ∈ s)
    have ht : Tendsto g atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
      simp [g, x, hs (Finset.mem_singleton_self i)]
    apply mem_closure_of_tendsto ht
    filter_upwards with s
    exact s.finite_toSet.subset (by intro i hi; simpa [g] using hi)
  obtain ⟨J, lo, wf, ne, f, hf, ht⟩ := hr A x hx
  have h (i : I) : ∃ j : J, ∀ k ≥ j, f k i = true :=
    eventually_atTop.1 ((tendsto_pi_nhds.mp ht i).eventually
      (isOpen_discrete ({true} : Set Bool) |>.mem_nhds (by simp [x])))
  choose j hj using h
  let e := Infinite.natEmbedding I
  have hc : (⋃ n, {i | f (j (e n)) i = true}).Countable :=
    Set.countable_iUnion fun n => (hf (j (e n))).countable
  obtain ⟨a, ha⟩ : ∃ a : I, a ∉ ⋃ n, {i | f (j (e n)) i = true} := by
    by_contra! hAll
    exact Set.not_countable_univ (α := I) (hc.mono fun i _ => hAll i)
  apply (Set.infinite_range_of_injective e.injective)
  apply (show Set.Finite {i | f (j a) i = true} from hf _).subset
  rintro _ ⟨n, rfl⟩
  apply hj
  exact le_of_not_ge fun hn => ha (Set.mem_iUnion.mpr ⟨n, hj a _ hn⟩)
#print axioms OMA.partial_1
