import OMAStatements.S_mo_144293
import Mathlib

-- Problem: mo-144293
-- Upstream: https://mathoverflow.net/questions/144293
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_144293
namespace OMA.Aux_mo_144293
variable {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}

lemma transport (F : ℤ → Type) (z : ∀ i, F i) {i j : ℤ} (e : i = j) :
    cast (congrArg F e) (z i) = z j := by subst j; rfl

def zeroMap (M N : GrMod A) : GrHom M N where
  fn _ := N.zero
  map_zero := rfl
  map_add _ _ := (N.zero_add _).symm
  map_smul c _ := (N.smul_zero_right c).symm
  map_act a _ := (N.act_zero_right a).symm
  map_hom n _ _ := N.isHom_zero n

lemma noSection (I : GrComplex A) (h : IsMinimalComplex I) (j i : ℤ)
    (e : i = j + 1) (n : ℤ) (x : (I.obj i).carrier)
    (hx : (I.obj i).isHom n x) (hne : x ≠ (I.obj i).zero)
    (g : GrHom (I.obj i) (I.obj j))
    (s : ∀ y, (I.d j).fn (g.fn y) = cast (congrArg (fun t => (I.obj t).carrier) e) y) :
    False := by
  subst i
  simp only [cast_eq] at s
  have hn : g.fn x ≠ (I.obj j).zero := by
    intro he
    apply hne
    rw [← s x, he, (I.d j).map_zero]
  obtain ⟨_, a, _, ha, hz⟩ := h j n _ (g.map_hom n x hx) hn
  rw [← g.map_act, s] at hz
  exact ha (by rw [← g.map_act, hz, g.map_zero])

lemma topDim {I : GrComplex A} {d : ℤ} (h : IsMinimalComplex I)
    (t : HasTopDeg I d) : HasInjDim I d := by
  constructor
  · intro M i hi f _
    refine ⟨zeroMap M _, fun x => ?_⟩
    rw [t.1 i hi (f.fn x), transport (fun j => (I.obj j).carrier) (fun j => (I.obj j).zero) (Int.sub_add_cancel i 1).symm]
    exact (I.d _).map_zero
  · obtain ⟨n,x,hx,hn⟩ := t.2
    let f : GrHom (I.obj d) (I.obj d) :=
      ⟨id,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ p => p⟩
    refine ⟨I.obj d, f, fun _ => t.1 _ (by omega) _, fun g => ?_⟩
    by_contra! hs
    exact noSection I h _ d (Int.sub_add_cancel d 1).symm n x hx hn g hs

lemma bottom {I : GrComplex A} {a : ℤ} (h : IsMinimalComplex I)
    (b : HasBottomDeg I a) : HasNonzeroCohom I a := by
  obtain ⟨n,x,hx,hn⟩ := b.2
  obtain ⟨_,_,_,hy,hz⟩ := h a n x hx hn
  refine ⟨_, hz, fun y he => hy ?_⟩
  rw [b.1 _ (by omega) y, (I.d _).map_zero,
    ← transport (fun j => (I.obj j).carrier) (fun j => (I.obj j).zero)
      (Int.sub_add_cancel a 1).symm] at he
  exact (Equiv.cast _).injective he.symm

lemma lower {I : GrComplex A} {a i : ℤ} (b : HasBottomDeg I a)
    (h : HasNonzeroCohom I i) : a ≤ i := by
  obtain ⟨x,_,hx⟩ := h
  by_contra! hi
  apply hx (I.obj _).zero
  rw [b.1 i hi x, transport (fun j => (I.obj j).carrier) (fun j => (I.obj j).zero) (Int.sub_add_cancel i 1).symm,
    (I.d _).map_zero]

lemma dimLe {I : GrComplex A} {a b : ℤ} (u : HasInjDim I a) (v : HasInjDim I b) :
    a ≤ b := by
  by_contra! h
  obtain ⟨M,f,hf,hn⟩ := u.2
  obtain ⟨g,hg⟩ := v.1 M a h f hf
  obtain ⟨x,hx⟩ := hn g
  exact hx (hg x)

def residue (A : ConnGradedAlg k C) : GrMod A where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· * ·)
  act a x := A.aug a * x
  isHom _ _ := True
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := mul_zero
  act_zero_right _ := mul_zero _
  act_add_right _ := mul_add _
  act_one x := by rw [A.aug_one, one_mul]
  act_mul a b x := by rw [A.aug_mul, mul_assoc]
  isHom_zero _ := trivial
  isHom_act _ _ _ _ _ _ := trivial

lemma dual {I : GrComplex A} (L : DerivedLocalCohom A)
    (z : ∀ M i, ExtZero M I i ↔ KZeroCohom (L.complex M) (-i))
    (nz : ∀ M i, ExtNonzero M I i ↔ KNonzeroCohom (L.complex M) (-i)) :
    HasInjDim I 0 := by
  constructor
  · intro M i hi
    apply (z M i).mpr
    intro x _
    refine ⟨(L.complex M).zero _, ?_⟩
    rw [L.concentrated_nonneg M _ (by omega) x, transport _ (L.complex M).zero (Int.sub_add_cancel (-i) 1).symm,
      (L.complex M).d_zero]
  · refine ⟨residue A, (nz _ _).mpr ?_⟩
    rw [neg_zero]
    apply L.h0_detects_torsion _ (show (residue A).carrier from (1 : k)) _ (one_ne_zero : (1:k) ≠ 0)
    refine ⟨1, fun m a hm ha => ?_⟩
    change A.aug a * 1 = 0
    rw [A.aug_pos m a hm ha, zero_mul]

variable (k : Type) [Field k]
def alg : ConnGradedAlg k k where
  smul := (· * ·)
  one := 1
  mul := (· * ·)
  isHom n a := n = 0 ∨ a = 0
  aug := id
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_add_left := add_mul
  mul_add_right := mul_add
  smul_one := one_mul
  smul_zero := zero_mul
  smul_add := mul_add
  smul_mul_left := mul_assoc
  smul_mul_right c a b := mul_left_comm a c b
  isHom_zero _ := Or.inr rfl
  isHom_one := Or.inl rfl
  isHom_mul m n a b ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  aug_one := rfl
  aug_add _ _ := rfl
  aug_mul _ _ := rfl
  aug_pos n _ hn ha := ha.resolve_left (by omega)

def piece (V : Type) [AddCommGroup V] [Module k V] (P : V → Prop)
    (hp : P 0) (hs : ∀ a : k, ∀ x, P x → P (a • x)) : GrMod (alg k) where
  carrier := V
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  act := (· • ·)
  isHom _ := P
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := smul_zero
  act_zero_right := smul_zero
  act_add_right := smul_add
  act_one := one_smul k
  act_mul a b x := mul_smul a b x
  isHom_zero _ := hp
  isHom_act _ _ a x _ := hs a x

def obj (i : ℤ) : GrMod (alg k) :=
  if i = -1 then piece k (k × k) (fun x => x.2 = 0) rfl
    (by intro a x h; change a * x.2 = 0; rw [h, mul_zero])
  else if i = 0 then residue (alg k)
  else piece k (Fin 0 → k) (fun _ => True) trivial (by intros; trivial)

lemma outside (i : ℤ) (h : i ≠ -1) (g : i ≠ 0) :
    ∀ x : (obj k i).carrier, x = (obj k i).zero := by
  rw [obj, if_neg h, if_neg g]
  intro x
  change (show Fin 0 → k from x) = 0
  exact funext fun j : Fin 0 => Fin.elim0 j

def diff (i : ℤ) : GrHom (obj k i) (obj k (i+1)) :=
  if h : i = -1 then by
    subst i
    exact ⟨fun x => (show k × k from x).2, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => trivial⟩
  else zeroMap _ _

def exampleI : GrComplex (alg k) where
  obj := obj k
  d := diff k
  d_comp i x := by
    by_cases h : i = -1
    · exact outside k _ (by omega) (by omega) _
    · rw [show diff k i = zeroMap _ _ from dif_neg h]
      exact (diff k _).map_zero

lemma minimal : IsMinimalComplex (exampleI k) := by
  intro i n x hx hn
  refine ⟨0, _, (alg k).isHom_one, ?_, ?_⟩
  · rwa [GrMod.act_one]
  rw [GrMod.act_one]
  by_cases h : i = -1
  · subst i
    exact hx
  · change (diff k i).fn x = _
    rw [show diff k i = zeroMap _ _ from dif_neg h]
    rfl

lemma witness : HasBottomDeg (exampleI k) (-1) ∧ HasTopDeg (exampleI k) 0 ∧
    ∀ i : ℤ, i ≠ -1 → HasZeroCohom (exampleI k) i := by
  refine ⟨⟨fun i hi => outside k i (by omega) (by omega),
    0, ((1:k), (0:k)), rfl, ?_⟩,
    ⟨fun i hi => outside k i (by omega) (by omega), 0, (1:k), trivial, (one_ne_zero : (1:k) ≠ 0)⟩, ?_⟩
  · intro he
    exact one_ne_zero (congrArg (Prod.fst : k × k → k) he : (1:k) = 0)
  · intro i hi x _
    by_cases h : i = 0
    · subst i
      exact ⟨((0:k), (show k from x)), rfl⟩
    · refine ⟨((exampleI k).obj _).zero, ?_⟩
      have he : x = ((exampleI k).obj i).zero := outside k i hi h x
      rw [he, GrHom.map_zero, transport (fun j => ((exampleI k).obj j).carrier)
        (fun j => ((exampleI k).obj j).zero) (Int.sub_add_cancel i 1).symm]
end OMA.Aux_mo_144293

open OMA.Aux_mo_144293

theorem OMA.solution : type_of% @OMA.S_mo_144293.main := by
  refine ⟨?_, fun _ _ _ _ _ _ _ h t => topDim h t, ?_, ?_⟩
  · intro k C _ _ A R B
    have l := dual B.locL B.localDualityL_zero B.localDualityL_nonzero
    have r := dual B.locR B.localDualityR_zero B.localDualityR_nonzero
    refine ⟨l,r,?_⟩
    intro a b ha hb
    have ea := le_antisymm (dimLe ha l) (dimLe l ha)
    have := le_antisymm (dimLe hb r) (dimLe r hb)
    omega
  · intro k C _ _ A R B a d b e ha hd hb he
    have l := dual B.locL B.localDualityL_zero B.localDualityL_nonzero
    have r := dual B.locR B.localDualityR_zero B.localDualityR_nonzero
    have u := topDim B.minL hd
    have v := topDim B.minR he
    have dl := le_antisymm (dimLe u l) (dimLe l u)
    have dr := le_antisymm (dimLe v r) (dimLe r v)
    have ab := lower ha ((B.qisL_nonzero b).mpr
      ((B.qisR_nonzero b).mp (bottom B.minR hb)))
    have ba := lower hb ((B.qisR_nonzero a).mpr
      ((B.qisL_nonzero a).mp (bottom B.minL ha)))
    omega
  · intro k _
    obtain ⟨b,t,z⟩ := witness k
    exact ⟨k, inferInstance, alg k, exampleI k, minimal k, b, t,
      bottom (minimal k) b, z, topDim (minimal k) t⟩
