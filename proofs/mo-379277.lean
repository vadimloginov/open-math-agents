import OMAStatements.S_mo_379277
import Mathlib

-- Problem: mo-379277
-- Upstream: https://mathoverflow.net/questions/379277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_379277

open OMA.S_mo_379277

universe u v

theorem iso_iff (C : Groupoid.{u}) (X Y : C.Obj) :
    Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y ↔ IsoRel C X Y := by
  apply Equivalence.quot_mk_eq_iff
  exact ⟨fun X => ⟨C.id X⟩, fun ⟨f⟩ => ⟨C.inv f⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨C.comp f g⟩⟩

theorem hom_comp_cancel (C : Groupoid.{u}) {X Y : C.Obj}
    (f g : C.Hom X Y) (h : C.comp f (C.inv g) = C.id X) : f = g := by
  have hh := congrArg (fun t => C.comp t g) h
  rw [C.comp_assoc, C.inv_comp, C.comp_id, C.id_comp] at hh
  exact hh

theorem criterion (C : Groupoid.{u}) (D : Groupoid.{v}) (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔
      (Bijective (pi0Map F) ∧
        ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α)) := by
  constructor
  · rintro ⟨full, ess⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b
      induction a using Quot.inductionOn with
      | _ X =>
        induction b using Quot.inductionOn with
        | _ Y =>
          intro h
          change Quot.mk (IsoRel D) (F.obj X) = Quot.mk (IsoRel D) (F.obj Y) at h
          obtain ⟨g⟩ := (iso_iff D _ _).mp h
          obtain ⟨f, _, _⟩ := full X Y g
          exact Quot.sound ⟨f⟩
    · intro b
      induction b using Quot.inductionOn with
      | _ Y =>
        obtain ⟨X, ⟨g⟩⟩ := ess Y
        exact ⟨Quot.mk (IsoRel C) X, Quot.sound ⟨g⟩⟩
    · intro X
      refine ⟨?_, ?_⟩
      · intro a b h
        obtain ⟨f, _, hf⟩ := full X X (F.map b)
        exact (hf a h).trans (hf b rfl).symm
      · intro b
        obtain ⟨f, hf, _⟩ := full X X b
        exact ⟨f, hf⟩
  · rintro ⟨⟨piinj, pisurj⟩, aut⟩
    constructor
    · intro X Y g
      have hq : pi0Map F (Quot.mk (IsoRel C) X) =
          pi0Map F (Quot.mk (IsoRel C) Y) := Quot.sound ⟨g⟩
      obtain ⟨h⟩ := (iso_iff C X Y).mp (piinj _ _ hq)
      obtain ⟨a, ha⟩ := (aut X).2 (D.comp g (D.inv (F.map h)))
      change F.map a = D.comp g (D.inv (F.map h)) at ha
      have hmap : F.map (C.comp a h) = g := by
        rw [F.map_comp, ha, D.comp_assoc, D.inv_comp, D.comp_id]
      refine ⟨C.comp a h, hmap, ?_⟩
      intro f hf
      apply hom_comp_cancel C f (C.comp a h)
      apply (aut X).1
      change F.map (C.comp f (C.inv (C.comp a h))) = F.map (C.id X)
      rw [F.map_comp, hf, ← hmap, ← F.map_comp, C.comp_inv]
    · intro Y
      obtain ⟨a, ha⟩ := pisurj (Quot.mk (IsoRel D) Y)
      induction a using Quot.inductionOn with
      | _ X =>
        exact ⟨X, (iso_iff D _ _).mp ha⟩

theorem classHom_ext {G : Grp.{u}} {M : Groupoid.{u}}
    {f f' : ClassifyingFun G M} {a b : ClassifyingHom f f'}
    (h : ∀ x, a.atObj x = b.atObj x) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem bunHom_ext {G : Grp.{u}} {M : Groupoid.{u}}
    {P Q : PBun G M} {a b : PBunHom P Q}
    (h : ∀ x p, a.map x p = b.map x p) : a = b := by
  cases a
  cases b
  congr
  exact funext fun x => funext (h x)

theorem bunIso_ext {G : Grp.{u}} {M : Groupoid.{u}}
    {P Q : PBun G M} {a b : PBunIso P Q}
    (h : ∀ x p, a.toFun.map x p = b.toFun.map x p) : a = b := by
  have ht : a.toFun = b.toFun := bunHom_ext h
  have hi : a.invFun = b.invFun := by
    apply bunHom_ext
    intro x q
    rw [← b.left_inv x (a.invFun.map x q), ← h, a.right_inv]
  cases a
  cases b
  congr

theorem pullback_full_faithful (G : Grp.{u}) (M : Groupoid.{u})
    (f f' : (MapGrpoid G M).Obj)
    (g : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f')) :
    ∃ a : (MapGrpoid G M).Hom f f', (pullbackFunctor G M).map a = g ∧
      ∀ a' : (MapGrpoid G M).Hom f f', (pullbackFunctor G M).map a' = g → a' = a := by
  have heq : ∀ (x : M.Obj) (p : G.Carrier),
      g.down.toFun.map x p = G.mul (g.down.toFun.map x G.one) p := by
    intro x p
    have hh := g.down.toFun.equivar x G.one p
    change g.down.toFun.map x (G.mul G.one p) =
      G.mul (g.down.toFun.map x G.one) p at hh
    rwa [G.one_mul] at hh
  let a : ClassifyingHom f f' :=
    { atObj := fun x => g.down.toFun.map x G.one
      nat := by
        intro x y γ
        have hh := g.down.toFun.comm_trans γ G.one
        change g.down.toFun.map y (G.mul (f.map γ) G.one) =
          G.mul (f'.map γ) (g.down.toFun.map x G.one) at hh
        rw [G.mul_one, heq] at hh
        exact hh }
  refine ⟨a, ?_, ?_⟩
  · apply ULift.ext
    apply bunIso_ext
    intro x p
    exact (heq x p).symm
  · intro a' ha'
    apply classHom_ext
    intro x
    have hh := congrArg (fun (z : (PBunGrpoid G M).Hom (pullbackPBun f)
      (pullbackPBun f')) => z.down.toFun.map x G.one) ha'
    change G.mul (a'.atObj x) G.one = g.down.toFun.map x G.one at hh
    rw [G.mul_one] at hh
    exact hh

noncomputable def torsorEquiv {G : Grp.{u}} (T : GTorsor G) (p : T.Carrier) :
    G.Carrier ≃ T.Carrier :=
  Equiv.ofBijective (T.act p) (by
    constructor
    · intro a b hab
      obtain ⟨c, _, hc⟩ := T.free_trans p (T.act p b)
      exact (hc a hab).trans (hc b rfl).symm
    · intro q
      obtain ⟨c, hc, _⟩ := T.free_trans p q
      exact ⟨c, hc⟩)

theorem pullback_ess (G : Grp.{u}) (M : Groupoid.{u})
    (P : PBun G M) :
    ∃ f : ClassifyingFun G M,
      Nonempty ((PBunGrpoid G M).Hom (pullbackPBun f) P) := by
  classical
  let p : ∀ x, (P.fiber x).Carrier := fun x => Classical.choice (P.fiber x).nonempty
  let e : ∀ x, G.Carrier ≃ (P.fiber x).Carrier :=
    fun x => torsorEquiv (P.fiber x) (p x)
  let c : {x y : M.Obj} → M.Hom x y → G.Carrier :=
    fun {x y} γ => (e y).symm (P.trans γ (p x))
  have hc : ∀ {x y : M.Obj} (γ : M.Hom x y),
      (P.fiber y).act (p y) (c γ) = P.trans γ (p x) := by
    intro x y γ
    exact (e y).apply_symm_apply _
  let f : ClassifyingFun G M :=
    { map := c
      map_id := by
        intro x
        apply (e x).injective
        change (P.fiber x).act (p x) (c (M.id x)) = (P.fiber x).act (p x) G.one
        rw [hc, P.trans_id, (P.fiber x).act_one]
      map_comp := by
        intro x y z γ δ
        apply (e z).injective
        change (P.fiber z).act (p z) (c (M.comp γ δ)) =
          (P.fiber z).act (p z) (G.mul (c δ) (c γ))
        rw [hc, P.trans_comp, ← (P.fiber z).act_mul, hc, ← P.trans_act, hc] }
  let H : PBunHom (pullbackPBun f) P :=
    { map := fun x => e x
      equivar := by
        intro x a g
        exact ((P.fiber x).act_mul (p x) a g).symm
      comm_trans := by
        intro x y γ a
        change G.Carrier at a
        change (P.fiber y).act (p y) (G.mul (c γ) a) =
          P.trans γ ((P.fiber x).act (p x) a)
        rw [← (P.fiber y).act_mul, hc, P.trans_act] }
  refine ⟨f, ⟨ULift.up
    { toFun := H
      invFun :=
        { map := fun x => (e x).symm
          equivar := by
            intro x q g
            apply (e x).injective
            change e x ((e x).symm ((P.fiber x).act q g)) =
              e x (G.mul ((e x).symm q) g)
            rw [Equiv.apply_symm_apply]
            have hh := H.equivar x ((e x).symm q) g
            change e x (G.mul ((e x).symm q) g) =
              (P.fiber x).act (e x ((e x).symm q)) g at hh
            rw [Equiv.apply_symm_apply] at hh
            exact hh.symm
          comm_trans := by
            intro x y γ q
            apply (e y).injective
            change e y ((e y).symm (P.trans γ q)) =
              e y (G.mul (f.map γ) ((e x).symm q))
            rw [Equiv.apply_symm_apply]
            have hh := H.comm_trans γ ((e x).symm q)
            change e y (G.mul (f.map γ) ((e x).symm q)) =
              P.trans γ (e x ((e x).symm q)) at hh
            rw [Equiv.apply_symm_apply] at hh
            exact hh.symm }
      left_inv := fun x a => (e x).symm_apply_apply a
      right_inv := fun x q => (e x).apply_symm_apply q }⟩⟩

theorem pullback_equiv (G : Grp.{u}) (M : Groupoid.{u}) :
    IsEquivFunctor (pullbackFunctor G M) :=
  ⟨pullback_full_faithful G M, pullback_ess G M⟩

theorem map_inv {G : Grp.{u}} {M : Groupoid.{u}}
    (f : ClassifyingFun G M) {x y : M.Obj} (γ : M.Hom x y) :
    f.map (M.inv γ) = G.inv (f.map γ) := by
  have hh := f.map_comp γ (M.inv γ)
  rw [M.comp_inv, f.map_id] at hh
  have h := congrArg (fun z => G.mul z (G.inv (f.map γ))) hh
  rw [G.one_mul, G.mul_assoc, G.mul_inv_cancel, G.mul_one] at h
  exact h.symm

theorem conj_nat (G : Grp.{u}) (a b c z : G.Carrier)
    (h : G.mul z (G.mul (G.inv b) (G.mul c a)) =
      G.mul (G.mul (G.inv b) (G.mul c a)) z) :
    G.mul (G.mul (G.mul b z) (G.inv b)) c =
      G.mul c (G.mul (G.mul a z) (G.inv a)) := by
  have hh := congrArg (fun t => G.mul (G.mul b t) (G.inv a)) h
  simp only [← G.mul_assoc] at hh ⊢
  rw [G.mul_assoc (G.mul (G.mul (G.mul b z) (G.inv b)) c) a (G.inv a),
    G.mul_inv_cancel, G.mul_one, G.mul_inv_cancel, G.one_mul] at hh
  exact hh

def evalClass {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M)
    (x₀ : M.Obj) (a : ClassifyingHom f f) : MonodromyCentralizer f x₀ :=
  ⟨a.atObj x₀, fun γ => a.nat γ⟩

theorem evalClass_bijective {G : Grp.{u}} {M : Groupoid.{u}}
    (x₀ : M.Obj) (conn : ∀ x y : M.Obj, Nonempty (M.Hom x y))
    (f : ClassifyingFun G M) : OMA.S_mo_379277.Bijective (evalClass f x₀) := by
  classical
  let q : ∀ x : M.Obj, M.Hom x₀ x := fun x => Classical.choice (conn x₀ x)
  constructor
  · intro a b hab
    have h₀ : a.atObj x₀ = b.atObj x₀ := congrArg Subtype.val hab
    apply classHom_ext
    intro x
    have ha := a.nat (q x)
    have hb := b.nat (q x)
    rw [h₀] at ha
    have hh := congrArg (fun t => G.mul t (G.inv (f.map (q x)))) (ha.trans hb.symm)
    rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_one] at hh
    exact hh
  · intro z
    let a : ClassifyingHom f f :=
      { atObj := fun x => G.mul (G.mul (f.map (q x)) z.val) (G.inv (f.map (q x)))
        nat := by
          intro x y γ
          have hh := z.property (M.comp (M.comp (q x) γ) (M.inv (q y)))
          rw [f.map_comp, f.map_comp, map_inv] at hh
          exact conj_nat G _ _ _ _ hh }
    refine ⟨a, Subtype.ext ?_⟩
    change G.mul (G.mul (f.map (q x₀)) z.val) (G.inv (f.map (q x₀))) = z.val
    rw [← z.property (q x₀), G.mul_assoc, G.mul_inv_cancel, G.mul_one]

theorem center_bijective (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj)
    (conn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
        MonodromyCentralizer f x₀,
      OMA.S_mo_379277.Bijective e := by
  classical
  have h := (criterion _ _ (pullbackFunctor G M)).mp (pullback_equiv G M)
  have hb := h.2 f
  let E : ClassifyingHom f f ≃
      (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) :=
    Equiv.ofBijective (fun a => (pullbackFunctor G M).map a)
      ⟨fun _ _ h => hb.1 _ _ h, hb.2⟩
  have hEval := evalClass_bijective x₀ conn f
  refine ⟨fun b => evalClass f x₀ (E.symm b), ?_, ?_⟩
  · intro a b hab
    exact E.symm.injective (hEval.1 _ _ hab)
  · intro c
    obtain ⟨a, ha⟩ := hEval.2 c
    refine ⟨E a, ?_⟩
    change evalClass f x₀ (E.symm (E a)) = c
    rw [Equiv.symm_apply_apply, ha]

end OMA.Aux_mo_379277

theorem OMA.solution : type_of% @OMA.S_mo_379277.main := by
  exact ⟨OMA.Aux_mo_379277.criterion, OMA.Aux_mo_379277.pullback_equiv,
    OMA.Aux_mo_379277.center_bijective⟩
