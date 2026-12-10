import OMAStatements.S_mo_446376
import Mathlib

-- Problem: mo-446376
-- Upstream: https://mathoverflow.net/questions/446376
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_446376
open OMA.S_mo_446376

theorem discrete_part : part1_discrete_fiber_sheaf_pushforward := by
  constructor
  · intro X Y G U
    let V := preimageOpen (projYMap (discreteTop X) Y) U
    let Ui := fun x : X => sliceOpen X Y x U
    have hsub : ∀ i z, (Ui i).1 z → V.1 z := fun _ _ h => h.2
    have hcov : ∀ z, V.1 z → ∃ i, (Ui i).1 z := fun z h => ⟨z.1, rfl, h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      funext x
      exact G.res_hom (hsub x) s t
    · intro s t h
      exact G.locality V Ui hsub hcov s t (fun i => congrFun h i)
    · intro si
      have hcompat : ∀ (i j : X) (W : OpenSet (prodTop (discreteTop X) Y))
        (hi : ∀ z, W.1 z → (Ui i).1 z) (hj : ∀ z, W.1 z → (Ui j).1 z),
        (G.res hi).fn (si i) = (G.res hj).fn (si j) := by
        intro i j W hi hj
        by_cases hij : i = j
        · subst j
          rfl
        · refine G.locality (I := Empty) W (fun e => nomatch e)
            (fun e => nomatch e) ?_ _ _ (fun e => nomatch e)
          intro z hz
          exact (hij ((hi z hz).1.symm.trans (hj z hz).1)).elim
      obtain ⟨s, hs⟩ := G.gluing V Ui hsub hcov si hcompat
      exact ⟨s, funext hs⟩
  · refine ⟨fun _ => (1 : Int), ?_⟩
    rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl N)
    change (1 : Int) = 0 at h
    omega

def isoTrans {C : Cat.{u}} {A B D : C.Obj} (f : CatIso C A B) (g : CatIso C B D) :
    CatIso C A D where
  hom := C.comp g.hom f.hom
  inv := C.comp f.inv g.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc f.hom f.inv g.inv, f.hom_inv, C.id_comp, g.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc g.inv g.hom f.hom, g.inv_hom, C.id_comp, f.inv_hom]

def isoSymm {C : Cat.{u}} {A B : C.Obj} (f : CatIso C A B) : CatIso C B A :=
  ⟨f.inv, f.hom, f.inv_hom, f.hom_inv⟩

def isoRefl {C : Cat.{u}} (A : C.Obj) : CatIso C A A :=
  ⟨C.id A, C.id A, C.id_comp _, C.id_comp _⟩

def push2Iso (IC : IntegralCalculus) {X Y : IC.Space}
    {A B : (IC.D (IC.prod X Y)).Obj} (f : CatIso (IC.D (IC.prod X Y)) A B) :
    CatIso (IC.D Y) (IC.push2 X Y A) (IC.push2 X Y B) where
  hom := IC.push2_map f.hom
  inv := IC.push2_map f.inv
  hom_inv := by rw [← IC.push2_map_comp, f.hom_inv, IC.push2_map_id]
  inv_hom := by rw [← IC.push2_map_comp, f.inv_hom, IC.push2_map_id]

def pushYZIso (IC : IntegralCalculus) {X Y Z : IC.Space}
    {A B : (IC.D (IC.prod (IC.prod X Y) Z)).Obj}
    (f : CatIso (IC.D (IC.prod (IC.prod X Y) Z)) A B) :
    CatIso (IC.D (IC.prod Y Z)) (IC.pushYZ X Y Z A) (IC.pushYZ X Y Z B) where
  hom := IC.pushYZ_map f.hom
  inv := IC.pushYZ_map f.inv
  hom_inv := by rw [← IC.pushYZ_map_comp, f.hom_inv, IC.pushYZ_map_id]
  inv_hom := by rw [← IC.pushYZ_map_comp, f.inv_hom, IC.pushYZ_map_id]

def tensorIso (IC : IntegralCalculus) {S : IC.Space} {A B D E : (IC.D S).Obj}
    (f : CatIso (IC.D S) A B) (g : CatIso (IC.D S) D E) :
    CatIso (IC.D S) (IC.tensor A D) (IC.tensor B E) where
  hom := IC.tensor_map f.hom g.hom
  inv := IC.tensor_map f.inv g.inv
  hom_inv := by rw [← IC.tensor_map_comp, f.hom_inv, g.hom_inv, IC.tensor_map_id]
  inv_hom := by rw [← IC.tensor_map_comp, f.inv_hom, g.inv_hom, IC.tensor_map_id]

theorem calculus_part : part2_fourier_mukai_integral_calculus := by
  intro IC X Y Z P Q A
  unfold fourierMukai kernelConv
  let F := IC.tensor (IC.pi1 X Y A) P
  let E := IC.piXY X Y Z (IC.pi1 X Y A)
  let B := IC.piXY X Y Z P
  let T := IC.piYZ X Y Z Q
  let E' := IC.piXZ X Y Z (IC.pi1 X Z A)
  have i1 := push2Iso IC (tensorIso IC (IC.base_change X Y Z F) (isoRefl Q))
  have i2 := push2Iso IC (IC.proj_formula_YZ X Y Z (IC.piXY X Y Z F) Q)
  have i3 := push2Iso IC (pushYZIso IC (tensorIso IC
    (IC.piXY_tensor X Y Z (IC.pi1 X Y A) P) (isoRefl T)))
  have i4 := push2Iso IC (pushYZIso IC (IC.tensor_assoc E B T))
  have i5 := push2Iso IC (pushYZIso IC (tensorIso IC (IC.pull_compat X Y Z A)
    (isoRefl (IC.tensor B T))))
  have i6 := IC.fubini X Y Z (IC.tensor E' (IC.tensor B T))
  have i7 := push2Iso IC (isoSymm (IC.proj_formula_XZ X Y Z (IC.pi1 X Z A) (IC.tensor B T)))
  exact ⟨isoTrans i1 (isoTrans i2 (isoTrans i3 (isoTrans i4 (isoTrans i5 (isoTrans i6 i7)))))⟩

open scoped BigOperators

theorem sumFin_eq {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

theorem summation_part : part3_concrete_finite_fiber_summation_model := by
  have hmain : ∀ (m n k : Nat) (P : Fin m × Fin n → Int) (Q : Fin n × Fin k → Int)
      (A : Fin m → Int) (z : Fin k),
      finFM Q (finFM P A) z = finFM (finConv Q P) A z := by
    intro m n k P Q A z
    simp only [finFM, finConv, sumFin_eq]
    change (∑ y : Fin n, (∑ x : Fin m, A x * P (x, y)) * Q (y, z)) =
      ∑ x : Fin m, A x * (∑ y : Fin n, P (x, y) * Q (y, z))
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  refine ⟨hmain, ?_⟩
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, hmain _ _ _ _ _ _ _, ?_⟩
  decide

end OMA.Aux_mo_446376

theorem OMA.solution : type_of% @OMA.S_mo_446376.main := by
  exact ⟨OMA.Aux_mo_446376.discrete_part, OMA.Aux_mo_446376.calculus_part,
    OMA.Aux_mo_446376.summation_part⟩
