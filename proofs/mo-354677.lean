import OMAStatements.S_mo_354677
import Mathlib

-- Problem: mo-354677
-- Upstream: https://mathoverflow.net/questions/354677
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_354677
open OMA.S_mo_354677

lemma idemZero (G : GradedAbGroup) {n : Int} (a : G.carrier n)
    (h : a = G.add a a) : a = G.zero n := by
  have e := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, G.add_left_neg, G.zero_add] at e
  exact e.symm

lemma vanish (F : StableHomotopyFramework) (H : GradedModule F.hzRing)
    (n : Int) (x : H.carrier n) :
    (restrictModule F.unitMap H).smul F.eta x = H.zero (1 + n) := by
  change H.smul (F.unitMap.toFun 1 F.eta) x = _
  rw [F.hz_concentrated 1 (by decide) (F.unitMap.toFun 1 F.eta)]
  apply idemZero H.toGradedAbGroup
  rw [← H.add_smul, F.hzRing.zero_add]

lemma transfer (F : StableHomotopyFramework) (M : GradedModule F.sphereRing)
    (h : StablyEquivToAbelianGroupSpectrum F M)
    (n : Int) (x : M.carrier n) : M.smul F.eta x = M.zero (1 + n) := by
  obtain ⟨H, ⟨e⟩⟩ := h
  apply Function.LeftInverse.injective (e.left_inv (1 + n))
  rw [e.map_smul, e.map_zero]
  exact vanish F H n _

def constantRing (T : Type) [Ring T] : GradedRing where
  carrier _ := T
  zero _ := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  one := 1
  mul := (· * ·)
  mul_one := by intros; simp
  one_mul := by intros; simp
  mul_assoc := by intros; simp [mul_assoc]
  mul_add := mul_add
  add_mul := add_mul

def exampleF : StableHomotopyFramework where
  sphereRing := constantRing ℤ
  hzRing := constantRing (ZMod 1)
  unitMap := {
    toFun := fun _ _ => (0 : ZMod 1)
    map_zero := fun _ => rfl
    map_add := fun _ _ => Subsingleton.elim (α := ZMod 1) _ _
    map_one := Subsingleton.elim (α := ZMod 1) _ _
    map_mul := fun _ _ => Subsingleton.elim (α := ZMod 1) _ _ }
  hz_concentrated := fun _ _ _ => Subsingleton.elim (α := ZMod 1) _ _
  eta := (1 : ℤ)
  eta_ne_zero := Int.one_ne_zero

structure Fiber (A : AbGroup) (d n : Int) where
  C : Type
  eqC : C = sliceCarrier A.carrier d n
  val : C → A.carrier
  inj : Function.Injective val
  supp : ∀ x, n ≠ d → val x = A.zero
  pack : ∀ a : A.carrier, (n ≠ d → a = A.zero) → C
  spec : ∀ a h, val (pack a h) = a

def fiber (A : AbGroup) (d n : Int) : Fiber A d n := by
  by_cases e : n = d
  · exact ⟨A.carrier, by simp [sliceCarrier, e], id, Function.injective_id,
      fun _ h => (h e).elim, fun a _ => a, fun _ _ => rfl⟩
  · exact ⟨Unit, by simp [sliceCarrier, e], fun _ => A.zero,
      fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl, fun _ _ => (),
      fun _ h => (h e).symm⟩

variable (A : AbGroup) (d : Int)
abbrev V (n : Int) := (fiber A d n).val

def slices : GradedAbGroup where
  carrier n := (fiber A d n).C
  zero n := (fiber A d n).pack A.zero (fun _ => rfl)
  add {n} x y := (fiber A d n).pack (A.add (V A d n x) (V A d n y)) (by
    intro h
    unfold V; rw [(fiber A d n).supp x h, (fiber A d n).supp y h, A.zero_add])
  neg {n} x := (fiber A d n).pack (A.neg (V A d n x)) (by
    intro h
    unfold V; rw [(fiber A d n).supp x h]
    simpa only [A.add_zero] using A.add_left_neg A.zero)
  add_assoc := by
    intro n x y z
    apply (fiber A d n).inj
    simp only [V, Fiber.spec, A.add_assoc]
  zero_add := by
    intro n x
    apply (fiber A d n).inj
    simp only [V, Fiber.spec, A.zero_add]
  add_zero := by
    intro n x
    apply (fiber A d n).inj
    simp only [V, Fiber.spec, A.add_zero]
  add_left_neg := by
    intro n x
    apply (fiber A d n).inj
    simp only [V, Fiber.spec, A.add_left_neg]
  add_comm := by
    intro n x y
    apply (fiber A d n).inj
    simp only [V, Fiber.spec]
    exact A.add_comm _ _

variable (F : StableHomotopyFramework)
def proj {m : Int} (r : F.hzRing.carrier m) : F.hzRing.carrier 0 :=
  if h : m = 0 then h ▸ r else F.hzRing.zero 0

lemma projMul {m n : Int} (r : F.hzRing.carrier m) (s : F.hzRing.carrier n) :
    proj F (F.hzRing.mul r s) = F.hzRing.mul (proj F r) (proj F s) := by
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      rfl
    rw [F.hz_concentrated n hn s]
    have z : F.hzRing.mul r (F.hzRing.zero n) = F.hzRing.zero (0+n) := by
      apply idemZero F.hzRing.toGradedAbGroup
      rw [← F.hzRing.mul_add, F.hzRing.zero_add]
    rw [z]
    simp only [proj, dif_neg hn, dif_neg (show 0+n ≠ 0 by omega)]
    symm
    apply idemZero F.hzRing.toGradedAbGroup
    rw [← F.hzRing.mul_add, F.hzRing.zero_add]
  rw [F.hz_concentrated m hm r]
  have z (i j : Int) (a : F.hzRing.carrier j) :
      F.hzRing.mul (F.hzRing.zero i) a = F.hzRing.zero (i+j) := by
    apply idemZero F.hzRing.toGradedAbGroup
    rw [← F.hzRing.add_mul, F.hzRing.zero_add]
  rw [z, show proj F (F.hzRing.zero m) = F.hzRing.zero 0 by simp [proj, hm], z]
  generalize m + n = k
  by_cases hk : k = 0
  · subst k
    rfl
  simp [proj, hk]

lemma transport {i j : Int} (e : i = j) (x : (slices A d).carrier i) :
    V A d j (e ▸ x : (slices A d).carrier j) = V A d i x := by
  subst j
  rfl

lemma cancelA (a : A.carrier) (h : a = A.add a a) : a = A.zero := by
  have e := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at e
  exact e.symm

def sliceModule (act : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (hu : ∀ a, act F.hzRing.one a = a)
    (hm : ∀ r s : F.hzRing.carrier 0, ∀ a, act (F.hzRing.mul r s) a = act r (act s a))
    (ha : ∀ r a b, act r (A.add a b) = A.add (act r a) (act r b))
    (hb : ∀ r s a, act (F.hzRing.add r s) a = A.add (act r a) (act s a)) :
    GradedModule F.hzRing where
  toGradedAbGroup := slices A d
  smul {m n} r x := (fiber A d (m+n)).pack (act (proj F r) (V A d n x)) (by
    intro h
    apply cancelA
    by_cases e : m = 0
    · unfold V; rw [(fiber A d n).supp x (by omega), ← ha, A.zero_add]
    · rw [show proj F r = F.hzRing.zero 0 by simp [proj, e], ← hb, F.hzRing.zero_add])
  one_smul := by
    intro n x
    apply (fiber A d _).inj
    rw [Fiber.spec]
    exact (hu _).trans (transport A d (Int.zero_add n).symm x).symm
  mul_smul := by
    intro m n k r s x
    apply (fiber A d _).inj
    rw [Fiber.spec, projMul, hm]
    unfold V
    refine Eq.trans ?_ (transport A d (Int.add_assoc m n k).symm _).symm
    unfold V
    simp only [Fiber.spec]
  smul_add := by
    intro m n r x y
    apply (fiber A d _).inj
    simp only [V, slices, Fiber.spec, ha]
  add_smul := by
    intro m n r s x
    apply (fiber A d _).inj
    have e : proj F (F.hzRing.add r s) = F.hzRing.add (proj F r) (proj F s) := by
      by_cases h : m = 0
      · subst m
        rfl
      simp [proj, h, F.hzRing.zero_add]
    simp only [V, slices, Fiber.spec, e, hb]

lemma reflIso {R : GradedRing} (M : GradedModule R) : Nonempty (GradedModuleIso M M) :=
  ⟨{ toFun := fun _ x => x
     invFun := fun _ x => x
     left_inv := fun _ _ => rfl
     right_inv := fun _ _ => rfl
     map_zero := fun _ => rfl
     map_add := fun _ _ => rfl
     map_smul := fun _ _ => rfl }⟩

end OMA.Aux_mo_354677

open OMA.S_mo_354677 OMA.Aux_mo_354677

theorem OMA.solution : type_of% @OMA.S_mo_354677.main := by
  refine ⟨vanish, transfer, ?_, ?_, ⟨exampleF⟩⟩
  · intro F h
    have e := transfer F (sphereModule F) h 0 F.sphereRing.one
    change F.sphereRing.mul F.eta F.sphereRing.one = F.sphereRing.zero (1+0) at e
    rw [F.sphereRing.mul_one] at e
    exact F.eta_ne_zero e
  · intro F A d act hu hm ha hb
    let H := sliceModule A d F act hu hm ha hb
    exact ⟨restrictModule F.unitMap H, fun n => (fiber A d n).eqC, H, reflIso _⟩
