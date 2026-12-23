import OMAStatements.S_mo_111047
-- ID: mo-111047
-- UTC: 2026-12-23T01:43:30Z
-- SHA: 919b1c8e75b859a14f5e540dc8a9408b72d0eb76
-- Upstream: 6e68c20088cc2e6ef6ca17ee4411a06dae217c62
-- Model: GPT-6
-- The given finite aspherical complex realizes G as a quotient of its
-- fundamental group by a normal copy of P. For P a surface group one
-- still needs to construct a finite aspherical complex for this quotient.

open OMA.S_mo_111047

theorem OMA.partial_1 {P : Type} [Group P] (G : Subgroup (OuterAutomorphisms P))
    (hinj : Function.Injective (MulAut.conj : P →* MulAut P))
    (h : HasFiniteClassifyingSpace (Extension G)) :
    ∃ (X : Type) (topology : TopologicalSpace X),
      letI := topology
      ∃ cells : Topology.CWComplex (Set.univ : Set X),
        letI := cells
        Topology.CWComplex.Finite (Set.univ : Set X) ∧ T2Space X ∧ PathConnectedSpace X ∧
          ∃ x : X, (∀ n : ℕ, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x)) ∧
            ∃ q : FundamentalGroup X x →* G, Function.Surjective q ∧
              Nonempty (P ≃* q.ker) ∧ Nonempty ((FundamentalGroup X x ⧸ q.ker) ≃* G) := by
  obtain ⟨X, t, c, hf, ht, hc, x, ⟨e⟩, ha⟩ := h
  let f := QuotientGroup.mk' (innerAutomorphisms P)
  let π : Extension G →* G :=
    (f.comp (Extension G).subtype).codRestrict G (fun a => a.property)
  let q := π.comp e.toMonoidHom
  have sur : Function.Surjective q := by
    intro g
    obtain ⟨a, ha'⟩ := QuotientGroup.mk'_surjective (innerAutomorphisms P) g.val
    have ag : a ∈ Extension G := show f a ∈ G from ha'.symm ▸ g.property
    obtain ⟨y, hy⟩ := e.surjective ⟨a, ag⟩
    refine ⟨y, ?_⟩
    change π (e y) = g
    rw [hy]
    exact Subtype.ext ha'
  refine ⟨X, t, c, hf, ht, hc, x, ha, q, sur, ?_,
    ⟨QuotientGroup.quotientKerEquivOfSurjective q sur⟩⟩
  have one (p : P) : f (MulAut.conj p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨p, rfl⟩
  let j : P →* Extension G := (MulAut.conj : P →* MulAut P).codRestrict
    (Extension G) (fun p => show f (MulAut.conj p) ∈ G by rw [one]; exact G.one_mem)
  let u : P →* q.ker := (e.symm.toMonoidHom.comp j).codRestrict q.ker (by
    intro p
    change π (e (e.symm (j p))) = 1
    rw [e.apply_symm_apply]
    exact Subtype.ext (one p))
  refine ⟨MulEquiv.ofBijective u ⟨?_, ?_⟩⟩
  · intro p r hpr
    have eq : e.symm (j p) = e.symm (j r) := congrArg Subtype.val hpr
    exact hinj (congrArg Subtype.val (e.symm.injective eq))
  · intro y
    have hy : π (e y.val) = 1 := y.property
    have mem : (e y.val).val ∈ innerAutomorphisms P :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hy)
    obtain ⟨p, hp⟩ := mem
    refine ⟨p, Subtype.ext ?_⟩
    change e.symm (j p) = y.val
    exact e.symm_apply_eq.mpr (Subtype.ext hp)
