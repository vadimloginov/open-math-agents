import OMAStatements.S_mo_426724
import Mathlib
-- ID: mo-426724
-- UTC: 2026-12-22T12:20:30Z
-- SHA: cc25f59b232742c2eef4aeeff51d33972b76a3fd
-- Model: GPT-6

open OMA.S_mo_426724 Finset

-- Missing for the full equivalence are the fixed point theorem giving
-- Euler vanishing, the comparison of the cochain pairing with the
-- manifold intersection form, and the obstruction theorem for TOP
-- two-fields, including the construction in the sufficient direction.

theorem OMA.partial_1 (M : Type) [TopologicalSpace M] (n : ℕ)
    (h : HasTopTwoField M n) :
    ∃ g : Plane → C(M, M), g 0 = ContinuousMap.id M ∧
      (∀ u v, ContinuousMap.Homotopic (g u) (g v)) ∧
      (∀ u v, u ≠ v → ∀ x, g u x ≠ g v x) ∧
      (∀ u, u ≠ 0 → ∀ x, g u x ≠ x) := by
  obtain ⟨f,hf⟩ := h
  let g : Plane → C(M, M) := fun v =>
    ⟨fun x => f x v, f.continuous.eval continuous_const⟩
  have sep (u v : Plane) (hne : u ≠ v) (x : M) : g u x ≠ g v x :=
    fun e => hne ((hf x).2.1.injective e)
  refine ⟨g,ContinuousMap.ext (fun x => (hf x).1),?_,sep,?_⟩
  · intro u v
    refine ⟨⟨⟨fun p => f p.2 ((1 - (p.1 : ℝ)) • u + (p.1 : ℝ) • v), ?_⟩,?_,?_⟩⟩
    · apply (f.continuous.comp continuous_snd).eval
      fun_prop
    · intro x; simp [g]
    · intro x; simp [g]
  · intro u hu x e
    exact sep u 0 hu x (e.trans (hf x).1.symm)

theorem OMA.partial_2 (M : Type) [TopologicalSpace M] (d : ℕ)
    (h : SignatureMultipleOfFour M d) :
    Even (betti M d) ∧
    ∃ (L : Cochain M (d+d) →ₗ[ℝ] ℝ)
      (a : Fin (betti M d) → Cochain M d) (s : Fin (betti M d) → ℤ),
      (∀ x, IsExact x → L x = 0) ∧
      (∀ i, δ (a i) = 0 ∧ (s i = 1 ∨ s i = -1)) ∧
      (∀ i j, L (cup (a i) (a j)) = if i = j then (s i : ℝ) else 0) ∧
      LinearIndependent ℝ a ∧ 4 ∣ ∑ i, s i := by
  classical
  obtain ⟨u,a,s,_,nu,hs,hcup,h4⟩ := h
  have parity : (∑ i, s i) ≡ ∑ _ : Fin (betti M d), (1 : ℤ) [ZMOD 2] := by
    apply Int.ModEq.sum
    intro i _
    rcases (hs i).2 with e|e <;> rw [e] <;> decide
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Int.ModEq] at parity
  constructor
  · rw [even_iff_two_dvd]; omega
  let D : Submodule ℝ (Cochain M (d+d)) :=
    { carrier := {x | IsExact x}
      zero_mem' := by exact ⟨0,by ext; simp [δ]⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x+y,by ext; simp [δ,mul_add,sum_add_distrib]⟩
      smul_mem' := by
        rintro c _ ⟨x,rfl⟩
        refine ⟨c • x,?_⟩
        ext σ
        simp only [δ,Pi.smul_apply,smul_eq_mul,mul_sum]
        apply sum_congr rfl
        intro i _
        ring }
  obtain ⟨F,hF,kF⟩ := Submodule.exists_le_ker_of_notMem (p := D) (v := u) nu
  let L := (F u)⁻¹ • F
  have lu : L u = 1 := inv_mul_cancel₀ hF
  have kill (x) (hx : IsExact x) : L x = 0 := by
    have e : F x = 0 := kF (show x ∈ D from hx)
    simp [L,e]
  have mat (i j) : L (cup (a i) (a j)) = if i = j then (s i : ℝ) else 0 := by
    have e := kill _ (hcup i j)
    rw [map_sub,sub_eq_zero] at e
    rw [e]; split
    · rw [map_zsmul,lu]; simp
    · exact map_zero _
  refine ⟨L,a,s,kill,hs,mat,?_,h4⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have e : cup (∑ i, c i • a i) (a j) = ∑ i, c i • cup (a i) (a j) := by
    ext σ
    simp [cup,Finset.sum_apply,sum_mul,mul_assoc]
  rw [hc,show cup (0 : Cochain M d) (a j) = 0 by ext; simp [cup]] at e
  have z := congrArg L e
  simp only [map_zero,map_sum,map_smul,mat,smul_eq_mul,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,if_true] at z
  rcases (hs j).2 with m|m <;> simp [m] at z <;> first | exact z | exact z.symm

open CategoryTheory AlgebraicTopology

theorem OMA.partial_3 (M : Type) [TopologicalSpace M] (n : ℕ)
    (h : HasTopTwoField M n) :
    ∃ g : C(M, M), (∀ x, g x ≠ x) ∧
      ∀ d : ℕ, let H := (singularHomologyFunctor (ModuleCat.{0} ℝ) d).obj (ModuleCat.of ℝ ℝ)
               H.map (TopCat.ofHom g) = 𝟙 (H.obj (TopCat.of M)) := by
  obtain ⟨f,z,hom,_,free⟩ := OMA.partial_1 M n h
  refine ⟨f 1,free 1 one_ne_zero,?_⟩
  intro d H
  obtain ⟨p⟩ := hom 1 0
  rw [z] at p
  have P : TopCat.Homotopy (TopCat.ofHom (f 1)) (𝟙 (TopCat.of M)) := p
  rw [← H.map_id]
  exact P.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℝ ℝ) d

-- A fixed orientation functional suffices when it detects exactness on top
-- cocycles. The scalar c allows either orientation and any normalization.
theorem OMA.partial_4 (M : Type) [TopologicalSpace M] (d : ℕ)
    (L : Cochain M (d+d) →ₗ[ℝ] ℝ)
    (top : ∀ x : Cochain M (d+d), δ x = 0 → (IsExact x ↔ L x = 0))
    (unit : ∃ v : Cochain M (d+d), δ v = 0 ∧ L v = 1)
    (closed : ∀ x y : Cochain M d, δ x = 0 → δ y = 0 → δ (cup x y) = 0) :
    SignatureMultipleOfFour M d ↔
      ∃ (c : ℝ) (a : Fin (betti M d) → Cochain M d) (s : Fin (betti M d) → ℤ),
        c ≠ 0 ∧ (∀ i, δ (a i) = 0 ∧ (s i = 1 ∨ s i = -1)) ∧
        (∀ i j, L (cup (a i) (a j)) = if i = j then (s i : ℝ) * c else 0) ∧
        4 ∣ ∑ i, s i := by
  have scale (c : ℝ) (v : Cochain M (d+d)) (hv : δ v = 0) : δ (c • v) = 0 := by
    have e : δ (c • v) = c • δ v := by
      ext σ
      simp only [δ,Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [e,hv,smul_zero]
  have diag (x v : Cochain M (d+d)) (hx : δ x = 0) (hv : δ v = 0)
      (z : ℤ) (p : Prop) [Decidable p] :
      IsExact (x - if p then z • v else 0) ↔ L x = if p then (z : ℝ) * L v else 0 := by
    have sub (y : Cochain M (d+d)) (hy : δ y = 0) : δ (x-y) = 0 := by
      have e : δ (x-y) = δ x - δ y := by
        ext σ
        simp [δ,mul_sub,sum_sub_distrib]
      rw [e,hx,hy,sub_self]
    split
    · have h : δ (z • v) = 0 := by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact scale _ v hv
      rw [top _ (sub _ h),map_sub,map_zsmul,sub_eq_zero]; simp
    · rw [sub_zero,top _ hx]
  constructor
  · rintro ⟨u,a,s,hu,nu,ha,hc,h4⟩
    refine ⟨L u,a,s,mt (top _ hu).mpr nu,ha,?_,h4⟩
    intro i j
    exact (diag _ u (closed _ _ (ha i).1 (ha j).1) hu (s i) (i=j)).mp (hc i j)
  · rintro ⟨c,a,s,nc,ha,hc,h4⟩
    obtain ⟨v,hv,lv⟩ := unit
    have e : L (c • v) = c := by rw [map_smul,lv,smul_eq_mul,mul_one]
    have h := scale c v hv
    refine ⟨c • v,a,s,h,?_,ha,?_,h4⟩
    · rw [top _ h,e]; exact nc
    · intro i j
      rw [diag _ _ (closed _ _ (ha i).1 (ha j).1) h (s i) (i=j),e]
      exact hc i j
