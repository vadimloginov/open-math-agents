import OMAStatements.S_mo_434961
import Mathlib

-- Problem: mo-434961
-- Upstream: https://mathoverflow.net/questions/434961
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_434961
open OMA.S_mo_434961
open scoped TensorProduct
open Algebra.TensorProduct

abbrev I := Fin 3
abbrev A := I → ℚ
abbrev T := A ⊗[ℚ] A
noncomputable section
abbrev E := piScalarRight ℚ ℚ A I
abbrev F := piScalarRight ℚ ℚ T I
abbrev U := Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A
abbrev ev (i : I) := Pi.evalAlgHom ℚ (fun _ : I => ℚ) i

variable (m : I → I → I)
def D : A →ₐ[ℚ] T :=
  E.symm.toAlgHom.comp (AlgHom.pi fun j =>
    AlgHom.pi fun i => ev (m i j))

lemma de (x : A) (i j : I) : E (D m x) j i = x (m i j) := by
  unfold D
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

lemma left (t : T) (i j k : I) :
    E (F (map (D m) (.id ℚ A) t) k) j i = E t k (m i j) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y => simp only [map_tmul, AlgHom.id_apply, piScalarRight_tmul_apply, map_smul, Pi.smul_apply, de]

lemma right (t : T) (i j k : I) :
    E (F (U.symm (map (.id ℚ A) (D m) t)) k) j i = E t (m j k) i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y =>
    rw [map_tmul, AlgHom.id_apply, piScalarRight_tmul_apply, Pi.smul_apply, smul_eq_mul,
      ← de m y j k]
    generalize D m y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, ha, hb, add_mul]
    | tmul a b => simp [U, E, F, piScalarRight_tmul_apply, mul_assoc]

lemma counL (t : T) (i : I) :
    Algebra.TensorProduct.lid ℚ A (map (ev 0) (.id ℚ A) t) i = E t i 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y => simp [E, ev, piScalarRight_tmul_apply, mul_comm]

lemma counR (t : T) (i : I) :
    Algebra.TensorProduct.rid ℚ ℚ A (map (.id ℚ A) (ev 0) t) i = E t 0 i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y => simp [E, ev, piScalarRight_tmul_apply]

abbrev B (hl : ∀ i, m 0 i = i) (hr : ∀ i, m i 0 = i)
    (ha : ∀ i j k, m (m i j) k = m i (m j k)) : Bialgebra ℚ A :=
  Bialgebra.ofAlgHom (D m) (ev 0) (by
    apply AlgHom.ext
    intro x
    apply U.symm.injective
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    apply F.injective
    funext k
    apply E.injective
    funext j i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, left, right, de, de, ha]) (by
    apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.lid ℚ A).injective
    funext i
    rw [AlgHom.comp_apply, counL, de, hl, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]) (by
    apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.rid ℚ ℚ A).injective
    funext i
    rw [AlgHom.comp_apply, counR, de, hr, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply])

lemma flipE (t : T) (i j : I) : E (TensorProduct.comm ℚ A A t) j i = E t i j := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y => simp [E, piScalarRight_tmul_apply, mul_comm]

def pick (i j : I) := if i = 0 then j else i
abbrev good := B max (by decide) (by decide) (by decide)
abbrev bad := B pick (by decide) (by decide) (by decide)

lemma yes : @IsCocommutative ℚ A _ _ good := by
  intro x
  change TensorProduct.comm ℚ A A (D max x) = D max x
  apply E.injective
  funext j i
  rw [flipE, de, de, max_comm]

lemma no : ¬ @IsCocommutative ℚ A _ _ bad := by
  intro h
  let x : A := fun i => i.val
  have e : TensorProduct.comm ℚ A A (D pick x) = D pick x := h x
  have q := congrArg (fun t => E t 2 1) e
  rw [flipE, de, de] at q
  change (2 : ℚ) = 1 at q
  norm_num at q
end

lemma preserve (R H K : Type) [CommRing R] [Ring H] [Ring K]
    (b : Bialgebra R H) (c : Bialgebra R K)
    (f : @AlgEquiv R H K _ _ _ b.toAlgebra c.toAlgebra)
    (hf : IsBialgIso b c f) :
    @IsCocommutative R H _ _ b ↔ @IsCocommutative R K _ _ c := by
  let := b
  let := c
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hf x, ← TensorProduct.map_comm, h x]
  · intro h x
    apply (TensorProduct.congr f.toLinearEquiv f.toLinearEquiv).injective
    change TensorProduct.map f.toLinearMap f.toLinearMap
      (TensorProduct.comm R H H (Coalgebra.comul (R := R) x)) =
      TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) x)
    rw [TensorProduct.map_comm, hf x, h]

lemma regular (R H : Type) [CommRing R] [Ring H] [Algebra R H] (s : H ⊗[R] H) :
    tensorPairAction R H H H s (1 ⊗ₜ[R] 1) = s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y => simp [tensorPairAction, lsmulLin]

lemma swap (R H M N : Type) [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (s : H ⊗[R] H) (t : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R H M N s t) =
      tensorPairAction R H N M (TensorProduct.comm R H H s) (TensorProduct.comm R M N t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul a b => simp [tensorPairAction]

end OMA.Aux_mo_434961

open OMA.Aux_mo_434961 OMA.S_mo_434961
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_434961.main := by
  refine ⟨?_, ?_, preserve, good, bad, yes, no, ?_⟩
  · intro R H K _ _ _ _ _ f M N _ _ _ _ g
    constructor
    · exact fun h x => h (f x)
    · intro h y
      obtain ⟨x, rfl⟩ := f.surjective y
      exact h x
  · intro R H _ _ _
    constructor
    · intro h M N _ _ _ _ _ _ _ _ x t
      unfold bialgTensorAction
      rw [swap, h x]
    · intro h x
      have e := h H H x (1 ⊗ₜ[R] 1)
      unfold bialgTensorAction at e
      rwa [regular, TensorProduct.comm_tmul, regular] at e
  · intro f hf
    exact no ((preserve ℚ A A good bad f hf).mp yes)
