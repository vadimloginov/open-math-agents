import OMAStatements.S_mo_506511
import Mathlib
-- ID: mo-506511
-- UTC: 2026-12-22T14:11:01Z
-- SHA: f1c963c5d94354d9105369b384dd7827aa945a9d
-- Model: GPT-6

open Filter
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_506511.main := by
  classical
  intro n hn hfp
  let F := FreeGroup (Fin n)
  let N := ⁅commutator F, commutator F⁆
  let π := QuotientGroup.mk' N
  have hk : π.ker = N := QuotientGroup.ker_mk' _
  -- A finite presentation forces eventual vanishing to be uniform.
  have uniform (f : (Multiplicative ℤ) → F →* (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ)))
      (hf : ∀ w ∈ N, ∀ᶠ d in cofinite, f d w = 1) :
      ∀ᶠ d in cofinite, N ≤ (f d).ker := by
    obtain ⟨m, φ, hφ, S, hS, hrel⟩ := hfp.out
    choose u hu using fun i : Fin m => QuotientGroup.mk'_surjective N (φ (FreeGroup.of i))
    choose v hv using fun i : Fin n => hφ (π (FreeGroup.of i))
    let g : FreeGroup (Fin m) →* F := FreeGroup.lift u
    let j : F →* FreeGroup (Fin m) := FreeGroup.lift v
    have hg : π.comp g = φ := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [MonoidHom.comp_apply, g, FreeGroup.lift_apply_of] using hu i
    have hj : φ.comp j = π := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [MonoidHom.comp_apply, j, FreeGroup.lift_apply_of] using hv i
    have h1 : ∀ᶠ d in cofinite, ∀ r ∈ S, f d (g r) = 1 := by
      apply (eventually_all_finite hS).mpr
      intro r hr
      apply hf
      rw [← hk, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hg, ← MonoidHom.mem_ker, ← hrel]
      exact Subgroup.subset_normalClosure hr
    have h2 : ∀ᶠ d in cofinite, ∀ i : Fin n,
        f d (g (j (FreeGroup.of i))) = f d (FreeGroup.of i) := by
      apply eventually_all.mpr
      intro i
      apply Filter.Eventually.mono (hf (g (j (FreeGroup.of i)) * (FreeGroup.of i)⁻¹) ?_)
      · intro d hd
        rwa [map_mul, map_inv, mul_inv_eq_one] at hd
      rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply π g,
        hg, ← MonoidHom.comp_apply φ j, hj, mul_inv_cancel]
    filter_upwards [h1,h2] with d hd he
    have hker : φ.ker ≤ ((f d).comp g).ker := by
      rw [← hrel]
      exact Subgroup.normalClosure_le_normal (fun r hr => hd r hr)
    have eq : ((f d).comp g).comp j = f d := FreeGroup.ext_hom _ _ he
    intro w hw
    rw [← eq, MonoidHom.mem_ker, MonoidHom.comp_apply]
    apply hker
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hj, ← MonoidHom.mem_ker, hk]
    exact hw
  let a : (Equiv.Perm (Fin 3)) := Equiv.swap 0 1
  let b : (Equiv.Perm (Fin 3)) := Equiv.swap 1 2
  have hab : b * a ≠ a * b := by decide
  let t : (Multiplicative ℤ) := Multiplicative.ofAdd (1 : ℤ)
  let s : (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ)) := ⟨1,t⟩
  let l (d : (Multiplicative ℤ)) : (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ)) := ⟨fun x => (if x = 1 then a else 1) * (if x = d then b else 1), 1⟩
  let f (d : (Multiplicative ℤ)) : F →* (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ)) := FreeGroup.lift (fun i : Fin n => if i.val = 0 then s else l d)
  have gen (d : (Multiplicative ℤ)) (i : Fin n) : f d (FreeGroup.of i) = if i.val = 0 then s else l d :=
    by unfold f; rw [FreeGroup.lift_apply_of]
  have fr (w : F) (d : (Multiplicative ℤ)) : (f d w).right = (f 1 w).right := by
    have eq : RegularWreathProduct.rightHom.comp (f d) =
        RegularWreathProduct.rightHom.comp (f 1) := by
      apply FreeGroup.ext_hom
      intro i
      simp only [MonoidHom.comp_apply, f, FreeGroup.lift_apply_of]
      split <;> rfl
    exact DFunLike.congr_fun eq w
  have right (w : F) (hw : w ∈ commutator F) (d : (Multiplicative ℤ)) : (f d w).right = 1 := by
    let r : F →* (Multiplicative ℤ) := RegularWreathProduct.rightHom.comp (f d)
    have h : commutator F ≤ r.ker := by
      apply Subgroup.commutator_le.mpr
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    exact h hw
  -- Outside a finite translate every lamp value belongs to one cyclic subgroup.
  have support (H : Subgroup (Equiv.Perm (Fin 3))) (c : (Multiplicative ℤ) → (Multiplicative ℤ))
      (hl : ∀ d x, x ≠ c d → (l d).left x ∈ H) (w : F) :
      ∃ S : Finset (Multiplicative ℤ), ∀ d x, x * (c d)⁻¹ ∉ S → (f d w).left x ∈ H := by
    induction w using FreeGroup.induction_on with
    | C1 =>
      exact ⟨∅, fun d x _ => by simp⟩
    | of i =>
      refine ⟨{1}, ?_⟩
      intro d x hx
      simp only [Finset.mem_singleton, mul_inv_eq_one] at hx
      rw [gen]
      split
      · exact H.one_mem
      · exact hl d x hx
    | inv_of i ih =>
      obtain ⟨S,hS⟩ := ih
      let r := (f 1 (FreeGroup.of i)).right
      refine ⟨S.image (fun z => r⁻¹ * z), ?_⟩
      intro d x hx
      rw [map_inv, RegularWreathProduct.inv_left, fr]
      apply H.inv_mem
      apply hS
      intro h
      apply hx
      exact Finset.mem_image.mpr ⟨_, h, by simp [r, mul_assoc]⟩
    | mul u v ihu ihv =>
      obtain ⟨S,hS⟩ := ihu
      obtain ⟨T,hT⟩ := ihv
      let r := (f 1 u).right
      refine ⟨S ∪ T.image (fun z => r * z), ?_⟩
      intro d x hx
      rw [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, fr]
      apply H.mul_mem (hS d x (fun h => hx (Finset.mem_union_left _ h)))
      apply hT
      intro h
      apply hx
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_, h, by simp [r, mul_assoc]⟩
  have cyc (p u v : (Equiv.Perm (Fin 3))) (hu : u ∈ Subgroup.zpowers p) (hv : v ∈ Subgroup.zpowers p) :
      u * v = v * u := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    exact ((Commute.refl p).zpow_zpow i j).eq
  have ev (u v : F) (hu : u ∈ commutator F) (hv : v ∈ commutator F) :
      ∀ᶠ d in cofinite, f d u * f d v = f d v * f d u := by
    have sa := support (Subgroup.zpowers b) (fun _ => 1) (by
      intro d x hx
      simp only [l, if_neg hx, one_mul]
      split <;> simp)
    have sb := support (Subgroup.zpowers a) (fun d => d) (by
      intro d x hx
      simp only [l, if_neg hx, mul_one]
      split <;> simp)
    obtain ⟨S,hS⟩ := sa u
    obtain ⟨T,hT⟩ := sa v
    obtain ⟨U,hU⟩ := sb u
    obtain ⟨V,hV⟩ := sb v
    have sep : ∀ᶠ d in cofinite, ∀ x ∈ S ∪ T, ∀ y ∈ U ∪ V, d ≠ y⁻¹ * x := by
      apply (eventually_all_finite (S ∪ T).finite_toSet).mpr
      intro x _
      apply (eventually_all_finite (U ∪ V).finite_toSet).mpr
      exact fun y _ => eventually_cofinite_ne _
    filter_upwards [sep] with d hd
    apply RegularWreathProduct.ext
    · funext x
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, right u hu, right v hv,
        inv_one, one_mul]
      by_cases hx : x ∈ S ∪ T
      · have hy : x * d⁻¹ ∉ U ∪ V := by
          intro h
          apply hd x hx _ h
          simp [mul_assoc]
        rw [Finset.mem_union, not_or] at hy
        exact cyc a _ _ (hU d x hy.1) (hV d x hy.2)
      · rw [Finset.mem_union, not_or] at hx
        exact cyc b _ _ (hS d x (by simpa using hx.1)) (hT d x (by simpa using hx.2))
    · simp [mul_comm]
  let K : Subgroup F :=
    { carrier := {w | ∀ᶠ d in cofinite, f d w = 1}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        filter_upwards [hx,hy] with d h k
        rw [map_mul, h, k, one_mul]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        filter_upwards [hx] with d h
        rw [map_inv, h, inv_one] }
  have le : N ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro u hu v hv
    exact (ev u v hu hv).mono fun d h => by
      rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  have hall := uniform f (fun w hw => le hw)

  -- Shift one commutator until the two different transpositions overlap.
  obtain ⟨d,hd,hd1,hdt,hdi⟩ := (hall.and ((eventually_cofinite_ne 1).and
    ((eventually_cofinite_ne t).and (eventually_cofinite_ne t⁻¹)))).exists
  let X : F := FreeGroup.of (⟨0, by omega⟩ : Fin n)
  let Y : F := FreeGroup.of (⟨1, by omega⟩ : Fin n)
  have fx : f d X = s := by unfold X; rw [gen]; rfl
  have fy : f d Y = l d := by unfold Y; rw [gen]; rfl
  let C := ⁅Y,X⁆
  have hc : C ∈ commutator F :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top Y) (Subgroup.mem_top X)
  let R := X ^ d.toAdd
  have hr : f d R = (RegularWreathProduct.inl d : (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ))) := by
    unfold R
    rw [map_zpow, fx]
    change (RegularWreathProduct.inl t : (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ))) ^ d.toAdd = _
    rw [← map_zpow]
    have he : t ^ d.toAdd = d := by
      change Multiplicative.ofAdd (d.toAdd • (1 : ℤ)) = d
      simp
    rw [he]
  let E := R * C * R⁻¹
  have he : E ∈ commutator F := Subgroup.Normal.conj_mem inferInstance C hc R
  have eq : f d ⁅C,E⁆ = 1 := hd (Subgroup.commutator_mem_commutator hc he)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at eq
  have eq' := congrArg (fun w : (RegularWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ)) => w.left d) eq
  simp only [RegularWreathProduct.mul_left, Pi.mul_apply, right C hc, right E he,
    inv_one, one_mul] at eq'
  have eleft : (f d E).left d = (f d C).left 1 := by
    unfold E
    rw [map_mul, map_mul, map_inv, hr]
    simp
  have cl (x : (Multiplicative ℤ)) : (f d C).left x = (l d).left x * ((l d).left (t⁻¹ * x))⁻¹ := by
    rw [show C = ⁅Y,X⁆ from rfl, map_commutatorElement, fy, fx]
    simp [commutatorElement_def, s, l]
  have ht : t ≠ 1 := by decide
  have h1 : t⁻¹ * d ≠ 1 := by simpa [inv_mul_eq_one] using Ne.symm hdt
  have h2 : t⁻¹ * d ≠ d := by simpa using ht
  rw [eleft, cl, cl] at eq'
  apply hab
  simpa [l, hd1, Ne.symm hd1, h1, h2, ht, Ne.symm hdi] using eq'
