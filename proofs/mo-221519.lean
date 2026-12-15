import OMAStatements.S_mo_221519
import Mathlib

-- Problem: mo-221519
-- Upstream: https://mathoverflow.net/questions/221519
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_221519
open OMA.S_mo_221519

variable {A E G : Type*} [CommGroup A] [Group E] [Group G]
  {ι : A →* E} {π : E →* G}

lemma same (h : IsCentralExt ι π) (x y z : E) (p : π x = π y) :
    x * z * x⁻¹ = y * z * y⁻¹ := by
  obtain ⟨a, ha⟩ := (h.2.2.1 (y⁻¹ * x)).mp (by rw [map_mul, map_inv, p, inv_mul_cancel])
  have hx : x = y * ι a := by rw [ha, mul_inv_cancel_left]
  rw [hx, mul_inv_rev, mul_assoc y (ι a) z, h.2.2.2 a z]
  group

lemma lifts (h : IsCentralExt ι π) (x y z w : E) (p : π x = π y) (q : π z = π w) :
    x * z * x⁻¹ * z⁻¹ = y * w * y⁻¹ * w⁻¹ := by
  rw [same h x y z p, mul_assoc (y * z), mul_assoc y z,
    ← mul_assoc z, same h z w y⁻¹ q]
  group

lemma obstruct (h : IsCentralExt ι π) {g t : G} (ht : g * t = t * g)
    (x z : E) (p : π x = g) (q : π z = t) (hne : x * z ≠ z * x) :
    ¬ ∃ s : G →* E, ∀ b, π (s b) = b := by
  rintro ⟨s, hs⟩
  have e := lifts h x (s g) z (s t) (p.trans (hs g).symm) (q.trans (hs t).symm)
  rw [← map_mul, ht, map_mul, mul_inv_cancel_right, mul_inv_cancel] at e
  exact hne (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e))

structure Lift (B : Type*) where
  n : ℤ
  b : B
  a : B

instance : One (Lift A) := ⟨⟨0, 1, 1⟩⟩
instance : Mul (Lift A) := ⟨fun x y => ⟨x.n + y.n, x.b * y.b, x.a * y.a * x.b ^ y.n⟩⟩
instance : Inv (Lift A) := ⟨fun x => ⟨-x.n, x.b⁻¹, x.a⁻¹ * x.b ^ x.n⟩⟩

lemma prod (x y : Lift A) : x * y = ⟨x.n + y.n, x.b * y.b, x.a * y.a * x.b ^ y.n⟩ := rfl
lemma unit : (1 : Lift A) = ⟨0, 1, 1⟩ := rfl
lemma inverse (x : Lift A) : x⁻¹ = ⟨-x.n, x.b⁻¹, x.a⁻¹ * x.b ^ x.n⟩ := rfl

instance : Group (Lift A) where
  one_mul x := by cases x; simp [prod, unit]
  mul_one x := by cases x; simp [prod, unit]
  mul_assoc x y z := by
    simp only [prod, add_assoc, mul_assoc, mul_zpow, zpow_add]
    congr 1
    simp only [mul_assoc, mul_comm, mul_left_comm]
  inv_mul_cancel x := by
    simp only [prod, unit, inverse, neg_add_cancel, inv_mul_cancel, inv_zpow]
    rw [mul_right_comm x.a⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel]

def inc : A →* Lift A where
  toFun a := ⟨0, 1, a⟩
  map_one' := rfl
  map_mul' a b := by simp [prod]

def proj : Lift A →* Multiplicative ℤ × A where
  toFun x := (Multiplicative.ofAdd x.n, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma central : IsCentralExt (inc (A := A)) proj := by
  refine ⟨fun _ _ h => congrArg Lift.a h, fun y => ⟨⟨y.1.toAdd, y.2, 1⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨n,b,a⟩
    constructor
    · intro h
      have hn : n = 0 := congrArg (fun y => y.1.toAdd) h
      have hb : b = 1 := congrArg Prod.snd h
      subst n b
      exact ⟨a, rfl⟩
    · rintro ⟨d, hd⟩
      rw [← hd]
      rfl
  · intro a x
    change (Lift.mk 0 1 a) * x = x * (Lift.mk 0 1 a)
    simp [prod, mul_comm]

end OMA.Aux_mo_221519

open OMA.Aux_mo_221519 in
theorem OMA.solution : type_of% @OMA.S_mo_221519.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A E G _ _ _ i p h g t ht
    exact ⟨fun x y z w a b c d => lifts h x y z w (a.trans b.symm) (c.trans d.symm),
      obstruct h ht⟩
  · intro A E G X _ _ _ i p f F h H x g t z a b ht hx hz ha hb hn
    obtain ⟨_, _, _, act, base, lin, scale⟩ := H
    have calcComm (y : E) (hy : p y = g) :
        y * z * y⁻¹ * z⁻¹ = i (a * b⁻¹) := by
      obtain ⟨d, hd⟩ := (h.2.2.1 (y * z * y⁻¹ * z⁻¹)).mp (by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hy, hz, ht,
          mul_inv_cancel_right, mul_inv_cancel])
      have swap := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp hd.symm)
      rw [mul_assoc (i d)] at swap
      let r := (F y (x, 1)).2
      have ey : F y (x, 1) = (f g x, r) := Prod.ext (by rw [base, hy]) rfl
      have ez : F z (x, 1) = (x, a) := Prod.ext (by rw [base, hz, hx]) ha
      have linear (e : E) (u : X) (v : A) :
          (F e (u, v)).2 = (F e (u, 1)).2 * v := by
        simpa using lin e u 1 v
      have eq := congrArg (fun e => (F e (x, 1)).2) swap
      rw [act, act, act, ez, ey, linear y x a,
        scale d (F z (f g x, r)).1 (F z (f g x, r)).2] at eq
      change r * a = d * (F z (f g x, r)).2 at eq
      rw [linear z, hb, ← mul_assoc, mul_comm r] at eq
      rw [← hd, mul_right_cancel eq, mul_inv_cancel_right]
    constructor
    · intro y w hy hw
      exact (lifts h y y w z rfl (hw.trans hz.symm)).trans (calcComm y hy)
    · obtain ⟨y, hy⟩ := h.2.1 g
      apply obstruct h ht y z hy hz
      intro he
      have e := calcComm y hy
      rw [he, mul_inv_cancel_right, mul_inv_cancel, ← map_one i] at e
      exact hn (mul_inv_eq_one.mp (h.1 e.symm))
  · intro A _ c hc
    let d := c ^ (-2 : ℤ)
    let g : Multiplicative ℤ × A := (Multiplicative.ofAdd 1, 1)
    let t : Multiplicative ℤ × A := (1, d)
    refine ⟨Multiplicative ℤ × A, Lift A, inferInstance, inferInstance, inc, proj,
      fun y n => n + y.1.toAdd, fun y q => (q.1 + y.n, y.a * y.b ^ q.1 * q.2),
      g, t, central, ?_, mul_comm g t, fun _ => rfl, fun n => add_zero n,
      ⟨⟨0, d, 1⟩, rfl, ?_⟩, ?_⟩
    · refine ⟨fun n => add_zero n, ?_, ?_, ?_, fun _ _ _ => rfl, ?_, ?_⟩
      · intro y z n
        change n + (y.1.toAdd + z.1.toAdd) = n + z.1.toAdd + y.1.toAdd
        omega
      · rintro ⟨n,a⟩
        simp [unit]
      · rintro y z ⟨n,a⟩
        simp only [prod, mul_zpow, zpow_add, Prod.mk.injEq]
        constructor
        · omega
        · simp only [mul_assoc, mul_comm, mul_left_comm]
      · intros
        exact (mul_assoc _ _ _).symm
      · intro a n b
        change (n + 0, a * (1 : A) ^ n * b) = _
        simp
    · intro n
      simp [d, zpow_mul]
    · apply obstruct central (mul_comm g t) (Lift.mk 1 1 1) (Lift.mk 0 d 1) rfl rfl
      intro e
      have he := congrArg Lift.a e
      simp [prod, d] at he
      apply hc
      simpa [pow_two] using he
