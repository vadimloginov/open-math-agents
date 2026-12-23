import OMAStatements.S_mo_27821
-- ID: mo-27821
-- UTC: 2026-12-23T01:41:17Z
-- SHA: 8c9f1338cdc65250af9366be4e4ef0aa3bd3f171
-- Upstream: 6e68c20088cc2e6ef6ca17ee4411a06dae217c62
-- Model: GPT-6
-- This handles a compactification with disjoint smooth boundary divisors.
-- The missing step is to construct a finite cover with a suitable compactification
-- for an arbitrary smooth quasi-projective scheme, allowing crossing divisors.

open AlgebraicGeometry CategoryTheory OMA.S_mo_27821

theorem OMA.partial_1 {k : Type} [Field k] {X B : Scheme.{0}}
    (b : B ⟶ base k) (j : X ⟶ B) {d r : ℕ} (D : Fin r → B.IdealSheafData)
    [IsIntegral X] [IsIntegral B] (hp : ProjectiveOver k b)
    [SmoothOfRelativeDimension (d + 1) b] [IsOpenImmersion j] (hd : DenseRange j)
    (hr : (Set.range j)ᶜ = ⋃ i, ((D i).support : Set B))
    (hi : ∀ i, IsIntegral (D i).subscheme)
    (hs : ∀ i, SmoothOfRelativeDimension d ((D i).subschemeι ≫ b))
    (hdis : Pairwise fun i l => Disjoint ((D i).support : Set B) (D l).support) :
    ∃ (U : Scheme) (f : U ⟶ X),
      IsIntegral U ∧ IsFinite f ∧ IsDominant f ∧ Smooth (f ≫ j ≫ b) ∧
      GoodCompactification k (f ≫ j ≫ b) := by
  have := SmoothOfRelativeDimension.smooth (d + 1) b
  refine ⟨X, 𝟙 X, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Category.id_comp]
  refine ⟨B, b, j, d + 1, r, D, inferInstance, hp, inferInstance, inferInstance,
    rfl, hd, hr, hi, ?_⟩
  intro s hn
  obtain ⟨x⟩ := hn
  have hx : (s.sup D).subschemeι x ∈ (s.sup D).support := by
    change _ ∈ ((s.sup D).support : Set B)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  have hm (i) (h : i ∈ s) : (s.sup D).subschemeι x ∈ (D i).support :=
    Scheme.IdealSheafData.support_antitone (Finset.le_sup h) hx
  by_cases he : s = ∅
  · subst s
    rw [show (∅ : Finset (Fin r)).sup D = ⊥ from Finset.sup_empty, Finset.card_empty, Nat.sub_zero]
    exact ⟨Nat.zero_le _, by
      simpa only [zero_add] using
        (inferInstance : SmoothOfRelativeDimension (0 + (d + 1))
          ((⊥ : B.IdealSheafData).subschemeι ≫ b))⟩
  obtain ⟨i, hi'⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have eq : s = {i} := by
    ext l
    rw [Finset.mem_singleton]
    exact ⟨fun hl => by
      by_contra h
      exact Set.disjoint_left.mp (hdis h) (hm l hl) (hm i hi'),
      fun h => h.symm ▸ hi'⟩
  subst s
  rw [show ({i} : Finset (Fin r)).sup D = D i from Finset.sup_singleton]
  simpa using And.intro (Nat.succ_le_succ (Nat.zero_le d)) (hs i)
