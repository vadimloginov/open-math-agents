import OMAStatements.S_mo_423490
import Mathlib

-- Problem: mo-423490
-- Upstream: https://mathoverflow.net/questions/423490
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_423490
open OMA.S_mo_423490

lemma pointed (G : FinGroup) : IsCommutative (groupFusionRing G) ↔ IsAbelian G := by
  unfold IsCommutative groupFusionRing IsAbelian
  dsimp only
  constructor
  · intro h a b
    have e := h b a (G.mul a b)
    by_contra hn
    simp [Ne.symm hn] at e
  · intro h i j k
    rw [h i j]

noncomputable def transport {A : Type} [Group A] {n : ℕ} (f : A ≃ Fin n) : FinGroup where
  order := n
  e := f 1
  mul i j := f (f.symm i * f.symm j)
  inv i := f (f.symm i)⁻¹
  mul_assoc := by intros; simp [mul_assoc]
  e_mul := by intros; simp
  mul_e := by intros; simp
  inv_mul := by intros; simp
  mul_inv := by intros; simp

open DihedralGroup in
lemma dihed (n : ℕ) [NeZero n] (hn : (0 : ZMod n) - 1 ≠ 0 + 1) :
    ∃ G : FinGroup, G.order = 2 * n ∧ ¬ IsCommutative (groupFusionRing G) := by
  let f := Fintype.equivFinOfCardEq (DihedralGroup.card (n := n))
  refine ⟨transport f, rfl, ?_⟩
  rw [pointed]
  intro h
  have e := h (f (r 1)) (f (sr 0))
  change f (f.symm (f (r 1)) * f.symm (f (sr 0))) =
    f (f.symm (f (sr 0)) * f.symm (f (r 1))) at e
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, r_mul_sr, sr_mul_r] at e
  exact hn (DihedralGroup.sr.inj e)

def rules (i j k : Fin 3) : Nat :=
  if i = 0 then if j = k then 1 else 0
  else if j = 0 then if i = k then 1 else 0
  else if i = 2 ∧ j = 2 then 1
  else if i = j then if k = 0 then 1 else 0
  else if k = 2 then 1 else 0

def rep : FusionRing where
  rank := 3
  unit := 0
  dual := id
  N := rules
  dual_invol := by decide
  dual_unit := rfl
  mul_unit_left := by decide
  mul_unit_right := by decide
  assoc := by decide
  duality_unit := by decide
  frobenius_left := by decide
  frobenius_right := by decide

lemma repComm : IsCommutative rep := by
  change ∀ i j k, rules i j k = rules j i k
  decide

variable {A B D : FusionRing} {S : FusionCatSystem}

lemma reflG (R : FusionRing) : GrothendieckEquiv R R :=
  ⟨⟨id, id, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩⟩

lemma symG (h : GrothendieckEquiv A B) : GrothendieckEquiv B A := by
  obtain ⟨f⟩ := h
  refine ⟨⟨f.invFun, f.toFun, f.right_inv, f.left_inv, ?_, ?_, ?_⟩⟩
  · rw [← f.map_unit, f.left_inv]
  · intro i
    rw [← f.right_inv i, ← f.map_dual, f.left_inv, f.left_inv]
  · intro i j k
    rw [← f.map_N, f.right_inv, f.right_inv, f.right_inv]

lemma compG (h : GrothendieckEquiv A B) (g : GrothendieckEquiv B D) :
    GrothendieckEquiv A D := by
  obtain ⟨f⟩ := h
  obtain ⟨k⟩ := g
  refine ⟨⟨fun i => k.toFun (f.toFun i), fun j => f.invFun (k.invFun j), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; rw [k.left_inv, f.left_inv]
  · intro j; rw [f.right_inv, k.right_inv]
  · rw [f.map_unit, k.map_unit]
  · intro i; rw [f.map_dual, k.map_dual]
  · intro i j l; rw [k.map_N, f.map_N]

lemma ranks (h : GrothendieckEquiv A B) : A.rank = B.rank := by
  obtain ⟨f⟩ := h
  exact Fin.equiv_iff_eq.mp ⟨⟨f.toFun, f.invFun, f.left_inv, f.right_inv⟩⟩

lemma noncomm (h : IsStronglyNoncommRing S A) : ¬ IsCommutative A := by
  obtain ⟨C, hc⟩ := h.1
  intro ha
  apply h.2 C hc C (S.morita_refl C)
  obtain ⟨f⟩ := hc
  intro i j k
  rw [← f.map_N, ← f.map_N j i k, ha]

lemma reversePath (p : CatMoritaEquivTrans S A B) : CatMoritaEquivTrans S B A := by
  induction p with
  | single h =>
    obtain ⟨c,d,u,v,w⟩ := h
    exact .single ⟨d,c,v,u,S.morita_symm w⟩
  | trans _ _ i j => exact .trans j i

lemma forward (p : CatMoritaEquivTrans S A B) (h : IsTransStronglyNoncommRing S A) :
    IsTransStronglyNoncommRing S B := by
  refine ⟨?_, fun _ q => h.2 _ (.trans p q)⟩
  clear h
  induction p with
  | single e =>
    obtain ⟨_,d,_,v,_⟩ := e
    exact ⟨d,v⟩
  | trans _ _ _ j => exact j

lemma invariant (p : CatMoritaEquivTrans S A B) :
    IsTransStronglyNoncommRing S A ↔ IsTransStronglyNoncommRing S B :=
  ⟨forward p, forward (reversePath p)⟩

lemma weaken (h : IsTransStronglyNoncommRing S A) : IsStronglyNoncommRing S A :=
  ⟨h.1, fun c hc d m => h.2 _ (.single ⟨c,d,hc,reflG _,m⟩)⟩

lemma bonus (S : FusionCatSystem) :
    (∀ X Y, CatMoritaEquivOne S X Y →
      (IsStronglyNoncommRing S X ↔ IsStronglyNoncommRing S Y)) ↔
    (∀ X, IsStronglyNoncommRing S X ↔ IsTransStronglyNoncommRing S X) := by
  constructor
  · intro h X
    refine ⟨fun hx => ⟨hx.1, ?_⟩, weaken⟩
    intro Y p
    apply noncomm (S := S)
    induction p with
    | single e => exact (h _ _ e).mp hx
    | trans _ _ i j => exact j (i hx)
  · intro h X Y p
    rw [h X, h Y]
    exact invariant (.single p)

inductive Obj where
  | a | b | c | d

open Obj

def ringOf (X Y : FusionRing) : Obj → FusionRing
  | a => X
  | b | c => Y
  | d => rep

def side : Obj → Bool
  | a | b => false
  | c | d => true

def model (X Y : FusionRing) : FusionCatSystem where
  Cat := Obj
  grothendieck := ringOf X Y
  MoritaEquiv i j := side i = side j
  morita_refl _ := rfl
  morita_symm := Eq.symm
  morita_trans := Eq.trans

lemma first (ha : A.rank = 8) (hb : B.rank = 6) (i : Obj)
    (hi : IsCategorification (model A B) i A) : side i = false := by
  have e : (ringOf A B i).rank = A.rank := ranks hi
  cases i <;> simp [ringOf, side, ha, hb, rep] at e ⊢

lemma strong (na : ¬ IsCommutative A) (nb : ¬ IsCommutative B)
    (i : Obj) (hi : side i = false) : IsStronglyNoncommCat (model A B) i := by
  intro j hj
  change side i = side j at hj
  rw [hi] at hj
  change ¬ IsCommutative (ringOf A B j)
  change Obj at j
  cases j <;> simp [side, ringOf, na, nb] at hj ⊢

end OMA.Aux_mo_423490

open OMA.S_mo_423490 OMA.Aux_mo_423490 OMA.Aux_mo_423490.Obj in
theorem OMA.solution : type_of% @OMA.S_mo_423490.main := by
  obtain ⟨G, hg, ng⟩ := dihed 4 (by decide)
  obtain ⟨H, hh, nh⟩ := dihed 3 (by decide)
  refine ⟨pointed, ⟨G, ng⟩, ⟨rep, rfl, repComm, (2 : Fin 3), rfl, rfl⟩, ?_, ?_,
    fun _ _ => noncomm, ?_, fun _ _ _ => invariant, fun _ _ => weaken, bonus, ?_⟩
  · intro S C D m
    exact ⟨fun h E e => h E (S.morita_trans m e),
      fun h E e => h E (S.morita_trans (S.morita_symm m) e)⟩
  · intro S X Y h
    have eqv (C : S.Cat) : IsCategorification S C X ↔ IsCategorification S C Y :=
      ⟨fun e => compG e h, fun e => compG e (symG h)⟩
    simp only [IsStronglyNoncommRing, eqv]
  · intro S K C D hc hd m h
    exact h.2 C hc D m hd
  · let X := groupFusionRing G
    let Y := groupFusionRing H
    let S := model X Y
    have hx : X.rank = 8 := hg
    have hy : Y.rank = 6 := hh
    have p : CatMoritaEquivOne S X Y := ⟨a,b,reflG X,reflG Y,rfl⟩
    have q : CatMoritaEquivOne S Y rep := ⟨c,d,reflG Y,reflG rep,rfl⟩
    have bad : ¬ IsStronglyNoncommCat S c := fun h => h d rfl repComm
    refine ⟨S, X, Y, rep, b, c, ng, nh, repComm, reflG Y, strong ng nh b rfl,
      reflG Y, bad, ⟨⟨a, reflG X⟩, fun i e => strong ng nh i (first hx hy i e)⟩,
      fun h => bad (h.2 c (reflG Y)),
      fun h => h.2 rep (.trans (.single p) (.single q)) repComm, p, q, ?_⟩
    rintro ⟨i,j,u,v,w⟩
    have e : (ringOf X Y j).rank = 3 := ranks v
    change side i = side j at w
    rw [first hx hy i u] at w
    change Obj at j
    cases j <;> simp [ringOf, side, hx, hy] at e w
