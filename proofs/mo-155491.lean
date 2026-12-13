import OMAStatements.S_mo_155491
import Mathlib

-- Problem: mo-155491
-- Upstream: https://mathoverflow.net/questions/155491
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_155491

lemma liftFixed {k G V M W : Type} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] [AddCommGroup W] [Module k W]
    (hc : (Fintype.card G : k) ≠ 0) (j : V →ₗ[k] M) (p : V →ₗ[k] W)
    (f : G → V) (x : M) (y : W)
    (hj : ∀ g, j (f g) = g • x) (hp : ∀ g, p (f g) = y) :
    ∃ v, (∀ g : G, g • j v = j v) ∧ p v = y := by
  refine ⟨(Fintype.card G : k)⁻¹ • ∑ g, f g, ?_, ?_⟩
  · intro g
    rw [map_smul, map_sum, smul_comm g, Finset.smul_sum]
    simp only [hj, ← mul_smul]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulLeft g) (fun a => a • x))
  · rw [map_smul, map_sum]
    simp only [hp, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hc, one_smul]

end OMA.Aux_mo_155491

open OMA.S_mo_155491 OMA.Aux_mo_155491

theorem OMA.solution : type_of% @OMA.S_mo_155491.main := by
  intro k G _ _ _ hc C _ _ _ _ d _ hd
  constructor
  · exact ⟨{
      toFun := fun x => ⟨⟨x.val.val, LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, LinearMap.mem_ker.mpr
        (Subtype.ext (LinearMap.mem_ker.mp x.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  intro n
  let D := dInv C d hd
  let Z := LinearMap.ker (d (n+1))
  let I := LinearMap.ker (D (n+1))
  let B := (LinearMap.range (d n)).comap Z.subtype
  let A := (LinearMap.range (D n)).comap I.subtype
  let j : I →ₗ[k] Z := {
    toFun := fun x => ⟨x.val.val, LinearMap.mem_ker.mpr
      (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let orbit (x : Z) (g : G) : Z := ⟨g • x.val, by
    rw [LinearMap.mem_ker, hd, LinearMap.mem_ker.mp x.property, smul_zero]⟩
  have act (x : Z) (g : G) :
      cohomAction C d hd n g (B.mkQ x) = B.mkQ (orbit x g) := rfl
  let P := cohomInvSub C d hd n
  let F : I →ₗ[k] P := (B.mkQ.comp j).codRestrict P (by
    intro x g
    exact (act (j x) g).trans (congrArg B.mkQ (Subtype.ext (x.val.property g))))
  have sur : Function.Surjective F := by
    intro q
    obtain ⟨x, hx⟩ := B.mkQ_surjective q.val
    obtain ⟨v, hv, he⟩ := liftFixed hc Z.subtype B.mkQ (orbit x) x.val q.val
      (fun _ => rfl) (fun g => by rw [← act, hx]; exact q.property g)
    exact ⟨⟨⟨v.val, hv⟩, LinearMap.mem_ker.mpr
      (Subtype.ext (LinearMap.mem_ker.mp v.property))⟩, Subtype.ext he⟩
  have ker : A = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    change (∃ y, D n y = x.val) ↔ Submodule.Quotient.mk (p := B) (j x) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change _ ↔ ∃ y, d n y = x.val.val
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y.val, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨v, hv, he⟩ := liftFixed hc (LinearMap.id : C n →ₗ[k] C n) (d n)
        (fun g => g • y) y x.val.val (fun _ => rfl)
        (fun g => by rw [hd, hy]; exact x.val.property g)
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  exact ⟨(Submodule.quotEquivOfEq A _ ker).trans (F.quotKerEquivOfSurjective sur)⟩
