import OMAStatements.S_mo_370198
import Mathlib

-- Problem: mo-370198
-- Upstream: https://mathoverflow.net/questions/370198
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry


namespace OMA.Aux_mo_370198

private theorem restrict_app {Y : Scheme} {M N : Y.Modules} (f : M ⟶ N)
    {A B : Y.Opens} (i : A ⟶ B) (t : Γ(M, B)) :
    N.presheaf.map i.op (f.app B t) = f.app A (M.presheaf.map i.op t) :=
  (f.mapPresheaf.naturality_apply i.op t).symm

private theorem sections_zero {Y : Scheme} (T : Y.Modules) {y : Y}
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (T.presheaf.stalk p))
    {A : Y.Opens} (hA : y ∉ A) (t : Γ(T, A)) : t = 0 := by
  apply TopCat.Presheaf.section_ext ⟨T.presheaf, T.isSheaf⟩ A t 0
  intro p hp
  exact (hoff p (fun e => hA (e ▸ hp))).elim _ _

private theorem extend_section {Y : Scheme} (T : Y.Modules)
    {y : Y} {V : Y.Opens} (hV : (V : Set Y) = ({y} : Set Y)ᶜ)
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (T.presheaf.stalk p))
    {A : Y.Opens} (hyA : y ∈ A) (t : Γ(T, A)) :
    ∃ g : Γ(T, ⊤), T.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op g = t ∧
      T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op g = 0 := by
  let W : Bool → Y.Opens
    | true => A
    | false => V
  let f : ∀ i, Γ(T, W i)
    | true => t
    | false => 0
  have hcover : (⊤ : Y.Opens) ≤ iSup W := by
    intro p _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    by_cases hp : p = y
    · exact ⟨true, hp ▸ hyA⟩
    · exact ⟨false, by simpa [W, ← SetLike.mem_coe, hV] using hp⟩
  have hcompat : TopCat.Presheaf.IsCompatible T.presheaf W f := by
    have hyV : y ∉ V := by simp [← SetLike.mem_coe, hV]
    intro i j
    cases i <;> cases j
    · rfl
    · have h : y ∉ V ⊓ A := fun hp => hyV hp.1
      exact (sections_zero T hoff h _).trans (sections_zero T hoff h _).symm
    · have h : y ∉ A ⊓ V := fun hp => hyV hp.2
      exact (sections_zero T hoff h _).trans (sections_zero T hoff h _).symm
    · rfl
  obtain ⟨g, hg, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨T.presheaf, T.isSheaf⟩ W ⊤ (fun i => homOfLE le_top) hcover f hcompat
  exact ⟨g, hg true, hg false⟩

end OMA.Aux_mo_370198

open OMA.Aux_mo_370198 in
theorem OMA.solution : type_of% @OMA.S_mo_370198.main := by
  classical
  intro Y E F G a d y hc U _ hy s hs ha frame hd hq T j hj ht hoff hinj
  let V : Y.Opens := ⟨({y} : Set Y)ᶜ, hc.isOpen_compl⟩
  have hV : (V : Set Y) = ({y} : Set Y)ᶜ := rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : T.presheaf.stalk y)
  obtain ⟨A, hyA, t, ht⟩ := T.presheaf.exists_germ_eq x
  obtain ⟨tglobal, htg, _⟩ := extend_section T hV hoff hyA t
  let tU : Γ(T, U) := T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op tglobal
  have htU : tU ≠ 0 := by
    intro hz
    apply hx
    rw [← ht, ← htg, T.presheaf.germ_res_apply, ←
      T.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) y hy]
    change T.presheaf.germ U y hy tU = 0
    rw [hz, map_zero]
  let c : T ⟶ F := j ≫ a
  let z : Γ(F, U) := c.app U tU
  have hcU : Function.Injective (c.app U) := by
    simpa [c, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
      ha.comp hj
  have hz : z ≠ 0 := by
    intro hz
    apply htU
    apply hcU
    simpa [z] using hz
  have hres : F.presheaf.map (homOfLE (Y.basicOpen_le s)).op z = 0 := by
    rw [show z = c.app U tU from rfl, restrict_app,
      sections_zero T hoff hs (T.presheaf.map (homOfLE (Y.basicOpen_le s)).op tU),
      map_zero]
  obtain ⟨e, he⟩ := hq s
  have hloc : LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U) z = 0 := by
    rw [← he, hres, map_zero]
  have hker : z ∈ LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U)) :=
    LinearMap.mem_ker.mpr hloc
  obtain ⟨r, hr, hrz⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp hker
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hr
  have hpow : ∃ n : ℕ, s ^ n • z = 0 := ⟨k, hrz⟩
  have hmin := Nat.find_spec hpow
  cases hN : Nat.find hpow with
  | zero =>
    rw [hN, pow_zero, one_smul] at hmin
    exact hz hmin
  | succ n =>
    have hnonzero : s ^ n • z ≠ 0 := Nat.find_min hpow (by rw [hN]; exact Nat.lt_succ_self n)
    have hkill : s • (s ^ n • z) = 0 := by
      simpa only [hN, pow_succ', mul_smul] using hmin
    obtain ⟨w, hwU, hwV⟩ := extend_section T hV hoff hy (s ^ n • tU)
    let wF : Γ(F, ⊤) := c.app ⊤ w
    have hwFU : F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op wF = s ^ n • z := by
      rw [show wF = c.app ⊤ w from rfl, restrict_app, hwU, Scheme.Modules.Hom.app_smul]
    have hwFV : F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op wF = 0 := by
      rw [show wF = c.app ⊤ w from rfl, restrict_app, hwV, map_zero]
    have hdw : d.app ⊤ wF = 0 := by
      have hcover : (⊤ : Y.Opens) ≤ U ⊔ V := by
        intro p _
        change p ∈ U ∨ p ∈ V
        by_cases hp : p = y
        · exact Or.inl (hp ▸ hy)
        · exact Or.inr (by simpa [← SetLike.mem_coe, hV] using hp)
      apply TopCat.Sheaf.eq_of_locally_eq₂ ⟨G.presheaf, G.isSheaf⟩
        (homOfLE le_top) (homOfLE le_top) hcover
      · change G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (d.app ⊤ wF) = _
        rw [restrict_app, hwFU, map_zero]
        apply frame.injective
        rw [hd, hkill, map_zero]
      · change G.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (d.app ⊤ wF) = _
        rw [restrict_app, hwFV, map_zero, map_zero]
    have hwzero : wF = 0 := hinj (by simpa using hdw)
    apply hnonzero
    rw [hwzero, map_zero] at hwFU
    exact hwFU.symm
