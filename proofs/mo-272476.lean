import OMAStatements.S_mo_272476
import Mathlib

-- Problem: mo-272476
-- Upstream: https://mathoverflow.net/questions/272476
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_272476
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ZeroObject
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
variable {M Q A B C : Rep.{u} k G}

lemma epiMap (M : Rep.{u} k G) (f : A ⟶ B) [Epi f] : Epi ((Rep.ihom M).map f) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.hom.toLinearMap
    (LinearMap.range_eq_top.mpr ((Rep.epi_iff_surjective f).mp inferInstance))
  apply (Rep.epi_iff_surjective _).mpr
  intro x
  change M →ₗ[k] B at x
  refine ⟨s.comp x, ?_⟩
  change f.hom.toLinearMap.comp (s.comp x) = x
  rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]

noncomputable def cur (f : M ⟶ A) : Rep.trivial k G k ⟶ (Rep.ihom M).obj A :=
  (Rep.tensorHomEquiv M _ A) ((ρ_ M).hom ≫ f)

lemma cur_comp (f : M ⟶ A) (g : A ⟶ B) :
    cur (f ≫ g) = cur f ≫ (Rep.ihom M).map g := by
  rfl

lemma cur_inj : Function.Injective (cur (M := M) (A := A)) := by
  intro f g h
  exact (cancel_epi (ρ_ M).hom).mp ((Rep.tensorHomEquiv M _ A).injective h)

lemma proj [Projective Q]
    (e : (Rep.ihom M).obj M ≅ Rep.trivial k G k ⊞ Q)
    (i : A ⟶ M) (p : M ⟶ A) (f : M ⟶ M) (hf : i ≫ f ≫ p = 𝟙 A)
    (hz : cur f ≫ e.hom ≫ biprod.fst = 0) : Projective A := by
  constructor
  intro E X g t ht
  have := epiMap M t
  let a := cur f ≫ e.hom ≫ biprod.snd
  let b := biprod.inr ≫ e.inv ≫ (Rep.ihom M).map (p ≫ g)
  have he : a ≫ (biprod.inr ≫ e.inv) = cur f := by
    have hh : a ≫ biprod.inr = cur f ≫ e.hom := by
      apply biprod.hom_ext <;> simp [a, hz]
    rw [← Category.assoc, hh]
    simp
  obtain ⟨d, hd⟩ := Projective.factors b ((Rep.ihom M).map t)
  let l := (ρ_ M).inv ≫ (Rep.tensorHomEquiv M _ E).symm (a ≫ d)
  have hl : cur l = a ≫ d := by
    unfold cur l
    rw [Iso.hom_inv_id_assoc]
    exact (Rep.tensorHomEquiv M (Rep.trivial k G k) E).apply_symm_apply _
  have h : l ≫ t = f ≫ p ≫ g := by
    apply cur_inj
    rw [cur_comp, hl, Category.assoc, hd, cur_comp, ← he]
    simp only [b, Category.assoc]
  exact ⟨i ≫ l, by rw [Category.assoc, h, ← Category.assoc f, ← Category.assoc, hf,
    Category.id_comp]⟩

lemma scalar (f g : Rep.trivial k G k ⟶ Rep.trivial k G k) (hg : g ≠ 0) :
    ∃ c : k, f = c • g := by
  let a : k := f.hom (1 : k)
  let b : k := g.hom (1 : k)
  have he (t : Rep.trivial k G k ⟶ Rep.trivial k G k) (x : k) :
      t.hom x = x * (t.hom (1 : k) : k) := by
    simpa using t.hom.toLinearMap.map_smul x (1 : k)
  have hb : b ≠ 0 := by
    intro h
    apply hg
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change g.hom x = (0 : k)
    rw [he, show (g.hom (1 : k) : k) = 0 from h, mul_zero]
  refine ⟨a / b, ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change f.hom x = a / b * (g.hom x : k)
  rw [he, he g]
  change (x : k) * a = a / b * (x * b)
  field_simp

lemma eitherProj [Projective Q]
    (e : (Rep.ihom M).obj M ≅ Rep.trivial k G k ⊞ Q)
    (i : A ⟶ M) (p : M ⟶ A) (j : B ⟶ M) (q : M ⟶ B)
    (hi : i ≫ p = 𝟙 A) (hj : j ≫ q = 𝟙 B) (hij : i ≫ q = 0) :
    Projective A ∨ Projective B := by
  by_cases h : cur (q ≫ j) ≫ e.hom ≫ biprod.fst = 0
  · exact Or.inr (proj e j q (q ≫ j) (by simp [hj]) h)
  obtain ⟨c, hc⟩ := scalar (cur (p ≫ i) ≫ e.hom ≫ biprod.fst) _ h
  left
  apply proj e i p (p ≫ i - c • (q ≫ j))
  · simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
      Linear.comp_smul, Category.assoc, hi, Category.comp_id]
    rw [← Category.assoc, hij]
    simp
  · have hadd (f g : M ⟶ M) : cur (f - c • g) = cur f - c • cur g := by
      unfold cur
      rw [Preadditive.comp_sub, Linear.comp_smul]
      rfl
    rw [hadd, Preadditive.sub_comp, Linear.smul_comp, hc, sub_self]

lemma smaller [Module.Finite k M] (e : M ≅ A ⊞ B) (h : ¬ IsZero B) :
    Module.Finite k A ∧ Module.finrank k A < Module.finrank k M := by
  let i : A ⟶ M := biprod.inl ≫ e.inv
  have hi : Function.Injective i.hom.toLinearMap :=
    (Rep.mono_iff_injective i).mp (by unfold i; infer_instance)
  have ha := FiniteDimensional.of_injective i.hom.toLinearMap hi
  refine ⟨ha, lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) ?_⟩
  intro he
  have hi' : Epi i := (Rep.epi_iff_surjective i).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi)
  have hz : e.hom ≫ biprod.snd = 0 := by
    apply (cancel_epi i).mp
    simp [i]
  apply h
  rw [IsZero.iff_id_eq_zero]
  have hh := congrArg (fun t : M ⟶ B => (biprod.inr ≫ e.inv) ≫ t) hz
  simpa using hh

lemma sumProj [Projective A] [Projective B] : Projective (A ⊞ B) := by
  constructor
  intro E X f t ht
  refine ⟨biprod.desc (Projective.factorThru (biprod.inl ≫ f) t)
    (Projective.factorThru (biprod.inr ≫ f) t), ?_⟩
  apply biprod.hom_ext' <;> simp

lemma nonzero (e : (Rep.ihom M).obj M ≅ Rep.trivial k G k ⊞ Q) : ¬ IsZero M := by
  intro h
  have hh : Subsingleton M := by
    constructor
    intro x y
    have hz (x : M) : x = 0 := congrArg (fun f : M ⟶ M => f.hom x)
      ((IsZero.iff_id_eq_zero M).mp h)
    rw [hz x, hz y]
  have he : biprod.inl ≫ e.inv = (0 : Rep.trivial k G k ⟶ (Rep.ihom M).obj M) := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change (_ : M →ₗ[k] M) = _
    exact Subsingleton.elim _ _
  have ht : 𝟙 (Rep.trivial k G k) = 0 := by
    simpa using congrArg (fun f : Rep.trivial k G k ⟶ (Rep.ihom M).obj M =>
      f ≫ e.hom ≫ biprod.fst) he
  exact one_ne_zero (show (1 : k) = 0 from
    congrArg (fun f : Rep.trivial k G k ⟶ Rep.trivial k G k => f.hom (1 : k)) ht)

lemma finishProof [Module.Finite k M] [Projective Q]
    (e : (Rep.ihom M).obj M ≅ Rep.trivial k G k ⊞ Q) :
    ∃ A P : Rep.{u} k G, Indecomposable A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) := by
  classical
  let D (n : ℕ) := ∃ A P : Rep.{u} k G, Module.Finite k A ∧ ¬ IsZero A ∧
    Projective P ∧ Nonempty (M ≅ A ⊞ P) ∧ Module.finrank k A = n
  have hex : ∃ n, D n := by
    refine ⟨_, M, 0, inferInstance, nonzero e, ?_, ⟨isoBiprodZero (isZero_zero _)⟩, rfl⟩
    infer_instance
  obtain ⟨A, P, ha, hn, hp, ⟨s⟩, hd⟩ := Nat.find_spec hex
  refine ⟨A, P, ⟨hn, ?_⟩, hp, ⟨s⟩⟩
  intro B C t
  by_contra! h
  have step (X Y : Rep.{u} k G) (r : A ≅ X ⊞ Y) (hx : ¬ IsZero X)
      (hy : ¬ IsZero Y) (py : Projective Y) : False := by
    obtain ⟨fx, lt⟩ := smaller r hy
    have d : D (Module.finrank k X) :=
      ⟨X, Y ⊞ P, fx, hx, sumProj, ⟨s ≪≫ biprod.mapIso r (Iso.refl P) ≪≫
        biprod.associator X Y P⟩, rfl⟩
    exact (Nat.not_lt_of_le (Nat.find_min' hex d)) (hd ▸ lt)
  have hor := eitherProj e
    ((biprod.inl : B ⟶ B ⊞ C) ≫ t.inv ≫ biprod.inl ≫ s.inv)
    (s.hom ≫ biprod.fst ≫ t.hom ≫ biprod.fst)
    ((biprod.inr : C ⟶ B ⊞ C) ≫ t.inv ≫ biprod.inl ≫ s.inv)
    (s.hom ≫ biprod.fst ≫ t.hom ≫ biprod.snd)
    (by simp) (by simp) (by simp)
  exact hor.elim (step C B (t ≪≫ biprod.braiding B C) h.2 h.1) (step B C t h.1 h.2)

end OMA.Aux_mo_272476

theorem OMA.solution : type_of% @OMA.S_mo_272476.main := by
  intro k G _ _ _ p hp _ hG M _ Q hQ e
  exact OMA.Aux_mo_272476.finishProof (M := M) (Q := Q)
    ((Rep.mkIso (Representation.Equiv.dualTensorHom M.ρ M.ρ)).symm ≪≫ e)
